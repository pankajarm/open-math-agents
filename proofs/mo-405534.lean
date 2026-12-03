import OMAStatements.S_mo_405534
import Mathlib


namespace OMA.W291

lemma intconst (g : ℝ → ℝ) (hg : Continuous g)
    (hint : ∀ x, ((g x : ℝ) : AddCircle (1:ℝ)) = 0) : ∀ x, g x = g 0 := by
  intro x
  refine isPreconnected_univ.constant_of_mapsTo
    (Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range) hg.continuousOn ?_
    (Set.mem_univ _) (Set.mem_univ _)
  intro y _
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp (hint y)
  exact ⟨n, by simpa using hn⟩

lemma lift (φ : AddCircle (1:ℝ) ≃ₜ+ AddCircle (1:ℝ)) :
    ∃ n : ℤ, ∀ x : ℝ, φ (x : AddCircle (1:ℝ)) = (((n:ℝ) * x : ℝ) : AddCircle (1:ℝ)) := by
  let f : C(ℝ, AddCircle (1:ℝ)) := ⟨fun x => φ (x : AddCircle (1:ℝ)),
    φ.continuous.comp continuous_quotient_mk'⟩
  obtain ⟨F, ⟨hF0, hFl⟩, -⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    f 0 0 (by simp [f])
  have hF : ∀ x, ((F x : ℝ) : AddCircle (1:ℝ)) = φ (x : AddCircle (1:ℝ)) := fun x => congrFun hFl x
  have hadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    have := intconst (fun x => F (x + y) - F x - F y) (by fun_prop) (by
      intro x
      simp only [AddCircle.coe_sub, hF, AddCircle.coe_add, map_add]
      abel) x
    simp only [zero_add, hF0] at this
    linarith
  let A : ℝ →+ ℝ := AddMonoidHom.mk' F hadd
  let G := AddMonoidHom.toRealLinearMap A F.continuous
  have hG : ∀ x, F x = x * F 1 := by
    intro x
    have := map_smul G x 1
    simp only [smul_eq_mul, mul_one] at this; exact this
  have h1 : ((F 1 : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [hF]; simp
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h1
  refine ⟨n, fun x => ?_⟩
  rw [← hF, hG x, ← hn]
  simp [mul_comm]

lemma circ (φ : AddCircle (1:ℝ) ≃ₜ+ AddCircle (1:ℝ)) :
    φ.trans φ = ContinuousAddEquiv.refl _ := by
  obtain ⟨n, hn⟩ := lift φ
  obtain ⟨m, hm⟩ := lift φ.symm
  have hnm : ((n:ℝ) * m) = 1 := by
    have := intconst (fun x => (n:ℝ) * m * x - x) (by fun_prop) (by
      intro x
      rw [AddCircle.coe_sub, mul_assoc, ← hn, ← hm]; simp) 1
    simp at this; linarith
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  have hn1 : n * n = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h <;> simp [h]
  have hn1' : (n:ℝ) * n = 1 := by exact_mod_cast hn1
  ext y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  change φ (φ (x : AddCircle (1:ℝ))) = (x : AddCircle (1:ℝ))
  rw [hn, hn, ← mul_assoc, hn1', one_mul]

lemma centerpart {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H)
    [DiscreteTopology (MonoidHom.ker q)] (hq : Function.Surjective q) (g : G) :
    q g ∈ Subgroup.center H ↔ g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  constructor
  · intro h x
    let c : G → MonoidHom.ker q := fun y => ⟨y * g * y⁻¹ * g⁻¹, by
      rw [MonoidHom.mem_ker]; simp [map_mul, map_inv, h (q y)]⟩
    have hc : Continuous c := by
      apply Continuous.subtype_mk; fun_prop
    have := PreconnectedSpace.constant inferInstance hc (x := x) (y := 1)
    have h2 := congrArg Subtype.val this
    simp only [c, one_mul, inv_one, mul_one, mul_inv_cancel] at h2
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
    exact h2
  · intro h y
    obtain ⟨x, rfl⟩ := hq y
    rw [← map_mul, ← map_mul, h x]

theorem aux.{u, v} :
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
      [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H)
      [DiscreteTopology (MonoidHom.ker q)], Function.Surjective q → Continuous q →
      ∃ e : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H),
        ∀ g, e (QuotientGroup.mk g) = QuotientGroup.mk (q g)) ∧
    (IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) ∧
      ¬ ∃ e : (ℝ ≃ₜ+ ℝ) ≃ (AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)),
        ∀ a b, e (a.trans b) = (e a).trans (e b)) := by
  refine ⟨?_, AddCircle.isCoveringMap_coe (1:ℝ), ?_⟩
  · intro G H _ _ _ _ _ _ q _ hq _
    let φ : G →* H ⧸ Subgroup.center H := (QuotientGroup.mk' (Subgroup.center H)).comp q
    have hφ : Function.Surjective φ :=
      (QuotientGroup.mk'_surjective _).comp hq
    have hker : φ.ker = Subgroup.center G := by
      ext g
      rw [MonoidHom.mem_ker]
      simp only [φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact centerpart q hq g
    refine ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ), fun g => rfl⟩
  · rintro ⟨e, he⟩
    let d : ℝ ≃ₜ+ ℝ :=
      { toFun := fun x => 2 * x
        invFun := fun x => x / 2
        left_inv := fun x => by simp
        right_inv := fun x => by simp; ring
        map_add' := fun x y => by ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h1 : e (ContinuousAddEquiv.refl ℝ) = ContinuousAddEquiv.refl _ := by
      have := he (ContinuousAddEquiv.refl ℝ) (ContinuousAddEquiv.refl ℝ)
      rw [circ] at this
      exact this
    have h2 : e (d.trans d) = e (ContinuousAddEquiv.refl ℝ) := by
      rw [he, circ, h1]
    have h3 := congrArg (fun f : ℝ ≃ₜ+ ℝ => f 1) (e.injective h2)
    simp [d] at h3
    norm_num at h3

end OMA.W291

theorem OMA.solution : type_of% @OMA.S_mo_405534.main := OMA.W291.aux
