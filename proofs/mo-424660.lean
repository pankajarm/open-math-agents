import OMAStatements.S_mo_424660
import Mathlib


open BoundedContinuousFunction in
theorem mo424660_norm_comp_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(Y, X)) (he : Function.Surjective e) (f : X →ᵇ ℝ) :
    ‖f.compContinuous e‖ = ‖f‖ := by
  refine le_antisymm (BoundedContinuousFunction.norm_compContinuous_le f e) ?_
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
  obtain ⟨y, rfl⟩ := he x
  exact (f.compContinuous e).norm_coe_le_norm y

open BoundedContinuousFunction in
theorem mo424660_part1 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(Y, X)) (he : Function.Bijective e) (l : StrongDual ℝ (X →ᵇ ℝ)) :
    ∃ L : StrongDual ℝ (Y →ᵇ ℝ),
      (∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f) ∧ ‖L‖ = ‖l‖ := by
  let T : (X →ᵇ ℝ) →ₗ[ℝ] (Y →ᵇ ℝ) :=
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ e).toLinearMap
  have hT : ∀ f, T f = f.compContinuous e := fun f => rfl
  have hTn : ∀ f, ‖T f‖ = ‖f‖ := fun f => by
    rw [hT]; exact mo424660_norm_comp_eq e he.2 f
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have := hTn f
    rw [hf, norm_zero] at this
    exact norm_eq_zero.mp this.symm
  let E := LinearEquiv.ofInjective T hinj
  let g0 : LinearMap.range T →ₗ[ℝ] ℝ := l.toLinearMap.comp E.symm.toLinearMap
  have hg0 : ∀ v, ‖g0 v‖ ≤ ‖l‖ * ‖v‖ := by
    intro v
    have hv : v = E (E.symm v) := (E.apply_symm_apply v).symm
    calc ‖g0 v‖ = ‖l (E.symm v)‖ := rfl
      _ ≤ ‖l‖ * ‖E.symm v‖ := l.le_opNorm _
      _ = ‖l‖ * ‖v‖ := by
        congr 1
        conv_rhs => rw [hv]
        rw [Submodule.coe_norm, LinearEquiv.ofInjective_apply]
        exact (hTn _).symm
  let g : LinearMap.range T →L[ℝ] ℝ := LinearMap.mkContinuous (𝕜 := ℝ) (E := LinearMap.range T) (F := ℝ) g0 ‖l‖ hg0
  obtain ⟨L, hL, hLn⟩ := exists_extension_norm_eq (LinearMap.range T) g
  have key : ∀ f : X →ᵇ ℝ, L (f.compContinuous e) = l f := by
    intro f
    have h1 := hL (E f)
    rw [LinearEquiv.ofInjective_apply] at h1
    rw [← hT, h1]
    show l (E.symm (E f)) = l f
    rw [E.symm_apply_apply]
  refine ⟨L, key, le_antisymm ?_ ?_⟩
  · rw [hLn]; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg l) _
  · refine l.opNorm_le_bound (norm_nonneg L) fun f => ?_
    rw [← key, ← hT, ← hTn f]
    exact L.le_opNorm _

open BoundedContinuousFunction in
theorem mo424660_norm_eval {Z : Type} [TopologicalSpace Z] (z : Z) :
    ‖(BoundedContinuousFunction.evalCLM ℝ z : StrongDual ℝ (Z →ᵇ ℝ))‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [one_mul]
    exact f.norm_coe_le_norm z
  · have h := (BoundedContinuousFunction.evalCLM ℝ z : StrongDual ℝ (Z →ᵇ ℝ)).le_opNorm
      (BoundedContinuousFunction.const Z (1 : ℝ))
    have h1 : ‖BoundedContinuousFunction.const Z (1 : ℝ)‖ ≤ 1 :=
      (BoundedContinuousFunction.norm_le zero_le_one).mpr fun _ => by simp
    simp only [BoundedContinuousFunction.evalCLM_apply, BoundedContinuousFunction.const_apply,
      norm_one] at h
    nlinarith [norm_nonneg (BoundedContinuousFunction.evalCLM ℝ z : StrongDual ℝ (Z →ᵇ ℝ)),
      norm_nonneg (BoundedContinuousFunction.const Z (1 : ℝ))]

open BoundedContinuousFunction in
theorem OMA.solution : type_of% @OMA.S_mo_424660.main := by
  refine ⟨fun X Y _ _ e he l => mo424660_part1 X Y e he l, ?_⟩
  refine ⟨BoundedContinuousFunction.evalCLM ℝ (OMA.S_mo_424660.forgetTopology 0),
    BoundedContinuousFunction.evalCLM ℝ 0, BoundedContinuousFunction.evalCLM ℝ 1, ?_, ?_,
    by rw [mo424660_norm_eval, mo424660_norm_eval],
    by rw [mo424660_norm_eval, mo424660_norm_eval]⟩
  · intro h
    have := congrArg (fun L : StrongDual ℝ (ℝ →ᵇ ℝ) =>
      L (BoundedContinuousFunction.mkOfBound (ContinuousMap.mk (fun x : ℝ => max (min x 1) 0)
        (by fun_prop)) 2 (fun x y => by
          simp only [ContinuousMap.coe_mk, Real.dist_eq]
          rw [abs_le]
          constructor <;>
          · rcases le_total x 1 with h1 | h1 <;> rcases le_total y 1 with h2 | h2 <;>
            rcases le_total x 0 with h3 | h3 <;> rcases le_total y 0 with h4 | h4 <;>
            simp [*] <;> linarith))) h
    norm_num at this
  · intro f
    have hc : f (OMA.S_mo_424660.forgetTopology 1) = f (OMA.S_mo_424660.forgetTopology 0) :=
      ((Inseparable.all _ _).map f.continuous).eq
    exact ⟨rfl, hc⟩
