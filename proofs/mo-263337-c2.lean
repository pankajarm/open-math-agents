import OMAStatements.S_mo_263337_c2
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_263337_c2.main := by
  intro X _ _ _ H K _ _ _ _ _ _ _ _ _ _ _ _ T hc
  let _ : PartialOrder ℂ := Complex.partialOrder
  have hTs : ∀ (z : ℂ) (x : H), T (z • x) = z • T x := by
    intro z x
    rw [← one_smul C(X, ℂ) x, ← smul_assoc, map_smul, smul_assoc, one_smul, one_smul]
  let g : H →L[ℂ] T.range :=
    { toFun := fun x => ⟨T x, ⟨x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add T x y)
      map_smul' := fun z x => Subtype.ext (hTs z x)
      cont := T.continuous.subtype_mk _ }
  have hgs : Function.Surjective g := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  have hgo : IsOpenMap g := g.isOpenMap hgs
  let e₀ : (H ⧸ T.ker) ≃ₗ[C(X, ℂ)] T.range := LinearMap.quotKerEquivRange (T : H →ₗ[C(X, ℂ)] K)
  have he₀ : ∀ x : H, e₀ (Submodule.Quotient.mk x) = g x := fun x => rfl
  have hq : IsOpenQuotientMap (Submodule.Quotient.mk : H → H ⧸ T.ker) :=
    Submodule.isOpenQuotientMap_mkQ T.ker
  have hcont : Continuous e₀ := by
    rw [hq.isQuotientMap.continuous_iff]
    exact g.continuous
  have hOm : IsOpenMap e₀ := by
    intro U hU
    have : e₀ '' U = g '' (Submodule.Quotient.mk ⁻¹' U) := by
      ext w
      constructor
      · rintro ⟨q, hqU, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨x, hqU, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, rfl⟩
    rw [this]
    exact hgo _ (hU.preimage hq.continuous)
  let e : (H ⧸ T.ker) ≃L[C(X, ℂ)] T.range :=
    { e₀ with
      continuous_toFun := hcont
      continuous_invFun := (e₀.toEquiv.continuous_symm_iff).2 hOm }
  have hemk : ∀ x : H, (e (Submodule.Quotient.mk x) : K) = T x := fun x => rfl
  have hes : ∀ (z : ℂ) (q : H ⧸ T.ker), e (z • q) = z • e q := by
    intro z q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact Subtype.ext (hTs z x)
  have hess : ∀ (z : ℂ) (w : T.range), e.symm (z • w) = z • e.symm w := by
    intro z w
    apply e.injective
    rw [hes, e.apply_symm_apply, e.apply_symm_apply]
  let F : (H ⧸ T.ker) →L[ℂ] T.range :=
    { toFun := e, map_add' := map_add e, map_smul' := hes, cont := e.continuous }
  let G : T.range →L[ℂ] (H ⧸ T.ker) :=
    { toFun := e.symm, map_add' := map_add e.symm, map_smul' := hess, cont := e.symm.continuous }
  refine ⟨⟨e, hemk⟩, fun q => ‖(e q : K)‖, ?_, (‖G‖ + 1)⁻¹, ‖F‖ + 1, by positivity, by positivity, ?_⟩
  · letI : Norm (H ⧸ T.ker) := ⟨fun q => ‖(e q : K)‖⟩
    exact
      { inner := fun q r => inner C(X, ℂ) (e q : K) (e r : K)
        inner_add_right := by
          intro x y z
          simp [map_add]
        inner_self_nonneg := CStarModule.inner_self_nonneg
        inner_self := by
          intro x
          show inner C(X, ℂ) (e x : K) (e x : K) = 0 ↔ x = 0
          rw [CStarModule.inner_self]
          simp
        inner_op_smul_right := by
          intro a x y
          show inner C(X, ℂ) (e x : K) (e (a • y) : K) = a * inner C(X, ℂ) (e x : K) (e y : K)
          rw [map_smul, Submodule.coe_smul, CStarModule.inner_op_smul_right]
        inner_smul_right_complex := by
          intro z x y
          show inner C(X, ℂ) (e x : K) (e (z • y) : K) = z • inner C(X, ℂ) (e x : K) (e y : K)
          rw [hes, Submodule.coe_smul_of_tower, CStarModule.inner_smul_right_complex]
        star_inner := fun x y => CStarModule.star_inner _ _
        norm_eq_sqrt_norm_inner_self := fun x => CStarModule.norm_eq_sqrt_norm_inner_self (e x : K) }
  · intro q
    have h1 : ‖(e q : K)‖ ≤ ‖F‖ * ‖q‖ := F.le_opNorm q
    have h2 : ‖q‖ ≤ ‖G‖ * ‖(e q : K)‖ := by
      have := G.le_opNorm (e q)
      have h3 : G (e q) = q := e.symm_apply_apply q
      rw [h3] at this
      exact this
    have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
    have he0 : 0 ≤ ‖(e q : K)‖ := norm_nonneg _
    have hG : 0 ≤ ‖G‖ := norm_nonneg G
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith
    · nlinarith
