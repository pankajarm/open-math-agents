import OMAStatements.S_mo_244535_c2
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Coset.Card

open OMA.S_mo_244535_c2

private lemma generates {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (s : Set L)
    (h : ∀ σ : Gal(L/K), (∀ x ∈ s, σ x = x) → σ = 1) :
    IntermediateField.adjoin K s = ⊤ := by
  let U := IntermediateField.adjoin K s
  have hu : U.fixingSubgroup = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro σ hσ
    exact h σ fun x hx => (U.mem_fixingSubgroup_iff σ).mp hσ x
      (IntermediateField.subset_adjoin K s hx)
  change U = ⊤
  rw [← IsGalois.fixedField_fixingSubgroup U, hu, IntermediateField.fixedField_bot]

private def testVec {p g : ℕ} (i : Fin g) : Split p g :=
  fun j b => if j = i ∧ b = true then 1 else 0

private lemma extract {p g : ℕ} (i : Fin g) (x : Split p g) :
    form (testVec i * x) x = x i true * x i false := by
  unfold form
  rw [Finset.sum_eq_single i]
  · simp [testVec]
  · intro j _ h
    simp [testVec, h]
  · simp

set_option maxHeartbeats 950000 in
theorem OMA.solution : type_of% @OMA.S_mo_244535_c2.main := by
  intro K L J _ _ _ _ _ p g _ ρ χ P ζ sep gen equiv cycl cm weil
  have act (σ : Gal(L/K)) (v : Split p g) : ρ σ v = v * ρ σ 1 := by
    simpa using cm σ v 1
  have faithful (σ τ : Gal(L/K)) (h : ρ σ 1 = ρ τ 1) : σ = τ := by
    apply AlgEquiv.ext
    intro x
    have hx : x ∈ IntermediateField.adjoin K (Set.range (fun v : Split p g × J => P v.1 v.2)) := by
      rw [gen]; trivial
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨⟨v, j⟩, rfl⟩ := hx
      change σ (P v j) = τ (P v j)
      rw [← equiv, ← equiv, act, act τ, h]
    | algebraMap r => rw [σ.commutes, τ.commutes]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
    | inv a _ ha => rw [map_inv₀, map_inv₀, ha]
  let coord (i : Fin g) (b : Bool) : Gal(L/K) →* ZMod p := {
    toFun := fun σ => ρ σ 1 i b
    map_one' := by rw [map_one ρ]; rfl
    map_mul' := by
      intro σ τ
      rw [map_mul]
      change ρ σ (ρ τ 1) i b = _
      rw [act]
      exact mul_comm _ _ }
  have rel (σ : Gal(L/K)) (i : Fin g) :
      ρ σ 1 i true * ρ σ 1 i false = (χ σ : ZMod p) := by
    have h := weil σ (testVec i) 1
    rw [act σ (testVec i), extract] at h
    have h1 := extract (p := p) i 1
    simp only [mul_one, Pi.one_apply] at h1
    rw [h1, mul_one] at h
    exact h
  let ψ : Gal(L/K) →* (Fin g → (ZMod p)ˣ) × (ZMod p)ˣ :=
    (MonoidHom.pi (fun i => (coord i true).toHomUnits)).prod χ
  have recover (σ τ : Gal(L/K)) (h : ∀ i, ρ σ 1 i true = ρ τ 1 i true) (hc : χ σ = χ τ) :
      σ = τ := by
    apply faithful
    funext i b
    cases b
    · have hn : ρ τ 1 i true ≠ 0 := ((coord i true).toHomUnits τ).ne_zero
      apply mul_left_cancel₀ hn
      rw [← h, rel σ, hc, h, rel τ]
    · exact h i
  have hi : Function.Injective ψ := by
    intro σ τ h
    exact recover σ τ (fun i => congrArg (fun w => ((w.1 i : (ZMod p)ˣ) : ZMod p)) h)
      (congrArg Prod.snd h)
  refine ⟨{ is_comm := ⟨fun σ τ => hi (by rw [map_mul, map_mul, mul_comm])⟩ }, ?_, ?_, ?_, ?_⟩
  · have h := Subgroup.card_dvd_of_injective ψ hi
    rw [IsGalois.card_aut_eq_finrank, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card,
      ZMod.card_units, Nat.card_fin] at h
    rwa [pow_succ]
  · intro σ
    apply hi
    rw [map_pow, map_one]
    apply Prod.ext
    · funext i
      rw [Prod.pow_fst, Pi.pow_apply]
      exact ZMod.units_pow_card_sub_one_eq_one p _
    · rw [Prod.pow_snd]
      exact ZMod.units_pow_card_sub_one_eq_one p _
  · intro v
    apply generates
    intro σ h
    have hv : ρ σ v = v := by
      apply sep
      funext j
      rw [equiv]
      exact h _ ⟨j, rfl⟩
    rw [act] at hv
    apply faithful
    rw [map_one ρ]
    change ρ σ 1 = 1
    exact v.isUnit.mul_left_cancel (hv.trans (mul_one _).symm)
  · apply generates
    intro σ h
    have hv : ρ σ (half p g) = half p g := by
      apply sep
      funext j
      rw [equiv]
      exact h _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    rw [act] at hv
    apply recover
    · intro i
      rw [map_one ρ]
      have he := congrFun (congrFun hv i) true
      simpa [half] using he
    · rw [map_one]
      exact (cycl σ).mp (h _ (Set.mem_insert _ _))
