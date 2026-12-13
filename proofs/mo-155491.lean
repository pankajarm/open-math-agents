import OMAStatements.S_mo_155491
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213W2F

open OMA.S_mo_155491

theorem solution' : type_of% @OMA.S_mo_155491.main := by
  intro k G _ _ _ hG C _ _ _ _ d hd_sq hd_eq
  classical
  refine ⟨?_, ?_⟩
  · refine ⟨
      { toFun := fun x => ⟨⟨x.1.1, by
            have := x.2
            rw [LinearMap.mem_ker] at this ⊢
            exact congrArg Subtype.val this⟩, fun g => x.1.2 g⟩
        invFun := fun y => ⟨⟨y.1.1, fun g => y.2 g⟩, by
            rw [LinearMap.mem_ker]
            exact Subtype.ext y.1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩
  intro n
  -- Reynolds operator
  set c : k := (Fintype.card G : k)⁻¹ with hc
  let R : ∀ m, C m → C m := fun m x => c • ∑ g : G, g • x
  have R_inv : ∀ m (x : C m) (h : G), h • R m x = R m x := by
    intro m x h
    simp only [R]
    rw [smul_comm, Finset.smul_sum]
    congr 1
    simp_rw [smul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => g • x)
  have R_d : ∀ m (x : C m), d m (R m x) = R (m + 1) (d m x) := by
    intro m x
    simp only [R, map_smul, map_sum, hd_eq]
  have R_fix : ∀ m (x : C m), (∀ g : G, g • x = x) → R m x = x := by
    intro m x hx
    simp only [R, hx, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, hc, inv_mul_cancel₀ hG, one_smul]
  have R_sub : ∀ m (x : C m), R m x - x = c • ∑ g : G, (g • x - x) := by
    intro m x
    simp only [R]
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, hc, inv_mul_cancel₀ hG, one_smul]
  -- the map
  let ψ : LinearMap.ker (dInv C d hd_eq (n + 1)) →ₗ[k] Cohom C d n :=
    (Submodule.mkQ _) ∘ₗ
      { toFun := fun x => ⟨x.1.1, by
            have := x.2
            rw [LinearMap.mem_ker] at this ⊢
            exact congrArg Subtype.val this⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have ψ_apply : ∀ x, ψ x = Submodule.Quotient.mk ⟨x.1.1, by
      have := x.2
      rw [LinearMap.mem_ker] at this ⊢
      exact congrArg Subtype.val this⟩ := fun _ => rfl
  have ψ_mem : ∀ x, ψ x ∈ cohomInvSub C d hd_eq n := by
    intro x g
    rw [ψ_apply]
    unfold cohomAction
    rw [Submodule.mapQ_apply]
    congr 1
    exact Subtype.ext (x.1.2 g)
  let Φ0 := LinearMap.codRestrict (cohomInvSub C d hd_eq n) ψ ψ_mem
  have hΦ0 : (LinearMap.range (dInv C d hd_eq n)).comap
      (LinearMap.ker (dInv C d hd_eq (n + 1))).subtype ≤ LinearMap.ker Φ0 := by
    intro x hx
    rw [Submodule.mem_comap] at hx
    obtain ⟨y, hy⟩ := hx
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    show ψ x = 0
    rw [ψ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact ⟨y.1, congrArg Subtype.val hy⟩
  let Φ := Submodule.liftQ _ Φ0 hΦ0
  have hbij : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro q hq
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        have h1 : ψ x = 0 := congrArg Subtype.val hq
        rw [ψ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h1
        obtain ⟨y, hy⟩ := h1
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        refine ⟨⟨R n y, fun g => R_inv n y g⟩, ?_⟩
        apply Subtype.ext
        show d n (R n y) = x.1.1
        rw [R_d, hy]
        exact R_fix _ _ x.1.2
    · rintro ⟨q, hq⟩
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        have hz : R (n + 1) x.1 ∈ invSub k G (C (n + 1)) := fun g => R_inv _ _ g
        have hz2 : (⟨R (n + 1) x.1, hz⟩ : invSub k G (C (n + 1))) ∈
            LinearMap.ker (dInv C d hd_eq (n + 1)) := by
          rw [LinearMap.mem_ker]
          apply Subtype.ext
          show d (n + 1) (R (n + 1) x.1) = 0
          rw [R_d, LinearMap.mem_ker.1 x.2]
          simp [R]
        refine ⟨Submodule.Quotient.mk ⟨⟨R (n + 1) x.1, hz⟩, hz2⟩, ?_⟩
        apply Subtype.ext
        show ψ _ = _
        rw [ψ_apply, Submodule.Quotient.eq, Submodule.mem_comap]
        have hg : ∀ g : G, g • x.1 - x.1 ∈ LinearMap.range (d n) := by
          intro g
          have := hq g
          unfold cohomAction at this
          rw [Submodule.mapQ_apply, Submodule.Quotient.eq, Submodule.mem_comap] at this
          exact this
        show R (n + 1) x.1 - x.1 ∈ LinearMap.range (d n)
        rw [R_sub]
        exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => hg g)
  exact ⟨LinearEquiv.ofBijective Φ hbij⟩

end OMA.X213W2F

theorem OMA.solution : type_of% @OMA.S_mo_155491.main := OMA.X213W2F.solution'
