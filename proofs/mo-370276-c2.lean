import OMAStatements.S_mo_370276_c2
import Mathlib

namespace ER370276
open OMA.S_mo_370276_c2 ProfiniteGrp.ProfiniteCompletion

/-- no small subgroups -/
lemma nss {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (x : A) (h : ∀ k : ℕ, ‖x ^ k - 1‖ ≤ 1 / 2) :
    x = 1 := by
  have h1 : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖x - 1‖ ≤ ‖x ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set y := x ^ (2 ^ k) - 1 with hy
      have e : x ^ (2 ^ (k + 1)) - 1 = (2 : ℝ) • y + y * y := by
        have : x ^ (2 ^ k) = y + 1 := by simp [hy]
        rw [pow_succ 2 k, pow_mul, this, two_smul]
        noncomm_ring
      have h2 : ‖(2 : ℝ) • y‖ ≤ ‖(2 : ℝ) • y + y * y‖ + ‖y * y‖ := by
        have := norm_sub_le ((2 : ℝ) • y + y * y) (y * y)
        simpa using this
      have h3 := norm_mul_le y y
      have h4 : ‖y‖ ≤ 1 / 2 := h _
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
      rw [e, pow_succ]
      nlinarith [norm_nonneg y]
  by_contra hne
  have hpos : 0 < ‖x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ‖x - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  have h2 := (h1 k).trans (h _)
  rw [div_lt_iff₀ hpos] at hk
  linarith

lemma nbhd (n : ℕ) : ∃ U : Set (GL (Fin n) ℂ), IsOpen U ∧ 1 ∈ U ∧
    ∀ x : GL (Fin n) ℂ, (∀ k : ℕ, x ^ k ∈ U) → x = 1 := by
  let _ : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  refine ⟨{x | ‖x.1 - 1‖ < 1 / 2}, ?_, by simp, fun x hx => ?_⟩
  · have h1 : Continuous fun M : Matrix (Fin n) (Fin n) ℂ => ‖M - 1‖ := by fun_prop
    exact (isOpen_lt h1 continuous_const).preimage Units.continuous_val
  · apply Units.ext
    apply nss
    intro k
    have := hx k
    simp only [Set.mem_ofPred_eq, Units.val_pow_eq_pow_val] at this
    exact this.le

variable {Γ : Type} [Group Γ] {n : ℕ}

lemma fin_range (P : ProfiniteGrp.{0}) (ρ : P →ₜ* GL (Fin n) ℂ) : (Set.range ρ).Finite := by
  obtain ⟨U, hU, h1, h2⟩ := nbhd n
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage ρ.continuous_toFun) (by change ρ 1 ∈ U; rw [map_one]; exact h1)
  have hk : H.toSubgroup ≤ ρ.toMonoidHom.ker := by
    intro x hx
    refine h2 (ρ x) fun k => ?_
    rw [← map_pow]
    exact hH (H.toSubgroup.pow_mem hx k)
  have f1 : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have f2 : ρ.toMonoidHom.ker.FiniteIndex := Subgroup.finiteIndex_of_le hk
  have f3 : Finite (P ⧸ ρ.toMonoidHom.ker) := inferInstance
  have f4 : Finite ρ.toMonoidHom.range :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ.toMonoidHom).toEquiv
  exact Set.toFinite (ρ.toMonoidHom.range : Set (GL (Fin n) ℂ))

lemma dense_eq {ρ ρ' : completion (GrpCat.of Γ) → GL (Fin n) ℂ} (h1 : Continuous ρ)
    (h2 : Continuous ρ') (h : ∀ γ : Γ, ρ (etaFn (GrpCat.of Γ) γ) = ρ' (etaFn (GrpCat.of Γ) γ)) :
    ρ = ρ' :=
  (denseRange (GrpCat.of Γ)).equalizer h1 h2 (funext h)

lemma extend (σ : Γ →* GL (Fin n) ℂ) (h : (Set.range σ).Finite) :
    ∃ ρ : completion (GrpCat.of Γ) →ₜ* GL (Fin n) ℂ, res ρ = σ := by
  have f4 : Finite σ.range := h.to_subtype
  have f3 : Finite (Γ ⧸ σ.ker) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange σ).symm.toEquiv
  have f2 : σ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N : FiniteIndexNormalSubgroup (GrpCat.of Γ) := FiniteIndexNormalSubgroup.ofSubgroup σ.ker
  let p : completion (GrpCat.of Γ) →ₜ* ((diagram (GrpCat.of Γ)).obj N) :=
    { toFun := fun x => x.1 N
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := (continuous_apply N).comp continuous_subtype_val }
  let q : ((diagram (GrpCat.of Γ)).obj N) →* GL (Fin n) ℂ := QuotientGroup.kerLift σ
  have hq : Continuous q := by
    have : DiscreteTopology ((diagram (GrpCat.of Γ)).obj N) := ⟨rfl⟩
    exact continuous_of_discreteTopology
  refine ⟨{ toMonoidHom := q.comp p.toMonoidHom, continuous_toFun := hq.comp p.continuous_toFun }, ?_⟩
  ext1 γ
  rfl

theorem part1 (Γ : Type) [Group Γ] (n : ℕ) :
      Function.Injective (res (Γ := Γ) (n := n)) ∧
      Set.range (res (Γ := Γ) (n := n)) = {σ : Γ →* GL (Fin n) ℂ | (Set.range σ).Finite} ∧
      ∀ ρ ρ' : completion (GrpCat.of Γ) →ₜ* GL (Fin n) ℂ,
        (∃ h, ∀ x, ρ' x = h * ρ x * h⁻¹) ↔ ∃ h, ∀ γ, res ρ' γ = h * res ρ γ * h⁻¹ := by
  refine ⟨fun ρ ρ' h => ?_, ?_, fun ρ ρ' => ⟨?_, ?_⟩⟩
  · exact DFunLike.coe_injective (dense_eq ρ.continuous_toFun ρ'.continuous_toFun
      fun γ => DFunLike.congr_fun h γ)
  · ext σ
    constructor
    · rintro ⟨ρ, rfl⟩
      refine (fin_range _ ρ).subset ?_
      rintro _ ⟨γ, rfl⟩
      exact ⟨_, rfl⟩
    · exact extend σ
  · rintro ⟨h, hh⟩
    exact ⟨h, fun γ => hh _⟩
  · rintro ⟨h, hh⟩
    refine ⟨h, fun x => ?_⟩
    have c : Continuous ρ := ρ.continuous_toFun
    exact congrFun (dense_eq (ρ := ρ') (ρ' := fun x => h * ρ x * h⁻¹) ρ'.continuous_toFun
      (by fun_prop) hh) x

theorem part2 (g n : ℕ) (hg : 0 < g) (hn : 0 < n) :
      ∃ σ : SurfaceGroup g →* GL (Fin n) ℂ, (Set.range σ).Infinite := by
  let u : GL (Fin n) ℂ := Units.map (Matrix.scalar (Fin n)).toMonoidHom (Units.mk0 (2 : ℂ) two_ne_zero)
  let f : Fin g ⊕ Fin g → GL (Fin n) ℂ := Sum.elim (fun _ => u) (fun _ => 1)
  have hf : ∀ r ∈ ({relator g} : Set _), FreeGroup.lift f r = 1 := by
    rintro _ rfl
    rw [relator, map_list_prod]
    apply List.prod_eq_one
    intro x hx
    simp only [List.map_map, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp [f]
  refine ⟨PresentedGroup.toGroup hf, fun hfin => ?_⟩
  have f4 : Finite (PresentedGroup.toGroup hf).range := hfin.to_subtype
  have hu : u ∈ (PresentedGroup.toGroup hf).range :=
    ⟨PresentedGroup.of (Sum.inl ⟨0, hg⟩), by rw [PresentedGroup.toGroup.of]; rfl⟩
  have h1 := isOfFinOrder_of_finite (⟨u, hu⟩ : (PresentedGroup.toGroup hf).range)
  obtain ⟨k, hk, h2⟩ := isOfFinOrder_iff_pow_eq_one.1 h1
  have h3 : u ^ k = 1 := congrArg Subtype.val h2
  have h4 : ((Matrix.scalar (Fin n)) (2 : ℂ)) ^ k = 1 := congrArg Units.val h3
  rw [← map_pow] at h4
  have h5 := congrFun (congrFun h4 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h5
  have h6 : ((2 ^ k : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by push_cast; exact h5
  have h7 := Nat.cast_injective h6
  have := Nat.one_lt_two_pow (n := k) (by omega)
  omega

end ER370276

theorem OMA.solution : type_of% @OMA.S_mo_370276_c2.main := ⟨ER370276.part1, ER370276.part2⟩
