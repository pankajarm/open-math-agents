import OMAStatements.S_mo_501373
import Mathlib
-- Credit: @pankajarm
open CategoryTheory TensorProduct
open scoped TensorProduct

namespace OMA.X279w2a

theorem part1 (Y : Type) [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [DiscreteTopology Y] [ContinuousSMul ℂ Y] : Subsingleton Y := by
  constructor
  have key : ∀ y : Y, y = 0 := by
    intro y
    have hc : Continuous (fun c : ℂ => c • y) := continuous_id.smul continuous_const
    have := (IsPreconnected.constant (isPreconnected_univ (α := ℂ)) hc.continuousOn
      (Set.mem_univ (1 : ℂ)) (Set.mem_univ (0 : ℂ)))
    simpa using this
  intro a b
  rw [key a, key b]

variable {C : Type} [Category.{0} C] {r : ℕ}

noncomputable def compE (D : OMA.S_mo_501373.Charts C r) (i : C) :
    D.extended.obj i ≃+ D.topological.obj i :=
  (D.e i).symm.trans (((TensorProduct.piScalarRight (D.A i) (D.A i) (D.B i)
    (Fin r)).toAddEquiv).trans (D.t i))

theorem compE_apply (D : OMA.S_mo_501373.Charts C r) (i : C) (b : D.B i)
    (v : Fin r → D.A i) :
    compE D i (D.e i (b ⊗ₜ[D.A i] v)) =
      D.t i (fun l => algebraMap (D.A i) (D.B i) (v l) * b) := by
  simp only [compE, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    LinearEquiv.coe_toAddEquiv]
  congr 1
  funext l
  show TensorProduct.piScalarRightHom (D.A i) (D.A i) (D.B i) (Fin r) (b ⊗ₜ v) l = _
  rw [TensorProduct.piScalarRightHom_tmul]
  exact Algebra.smul_def _ _

noncomputable def theIso (D : OMA.S_mo_501373.Charts C r) :
    D.extended ≅ D.topological :=
  NatIso.ofComponents (fun i => (compE D i).toAddCommGrpIso) (by
    intro i j f
    ext x
    obtain ⟨y, rfl⟩ := (D.e i).surjective x
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b v =>
      change compE D j (D.extended.map f (D.e i (b ⊗ₜ v))) =
        D.topological.map f (compE D i (D.e i (b ⊗ₜ v)))
      rw [compE_apply, D.changeT, D.changeE, compE_apply]
      congr 1
      funext l
      simp only [OMA.S_mo_501373.act, Function.comp_apply, map_mul, D.compat, map_sum,
        Finset.sum_mul, mul_assoc]
    | add a c ha hc =>
      simp only [map_add] at ha hc ⊢
      rw [ha, hc])

end OMA.X279w2a

theorem OMA.solution : type_of% @OMA.S_mo_501373.main := by
  refine ⟨fun Y _ _ _ _ _ => OMA.X279w2a.part1 Y, ?_⟩
  intro C _ r D
  refine ⟨OMA.X279w2a.theIso D, ?_, ?_⟩
  · intro i b v
    exact OMA.X279w2a.compE_apply D i b v
  · intro T _ F
    exact ⟨F.mapIso (OMA.X279w2a.theIso D)⟩
