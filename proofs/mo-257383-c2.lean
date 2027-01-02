import OMAStatements.S_mo_257383_c2
import Mathlib.Data.Fintype.BigOperators

open Matrix OMA.S_mo_257383_c2
open scoped Kronecker

namespace QuadraticTensor

variable {K : Type} [Field K]

private lemma tensorMul (b d : Bool) (A B : Bool → M K) :
    tensor b A * tensor d B = tensor (b ^^ d) (fun i => A i * B (i ^^ b)) := by
  have h : tensor d B = (B (false ^^ b) ⊗ₖ B (true ^^ b)).submatrix (flipPair b)
      (flipPair (b ^^ d)) := by
    apply Matrix.ext
    intro i j
    cases b <;> cases d <;> first | rfl | exact mul_comm _ _
  rw [h]
  unfold tensor
  rw [submatrix_mul_equiv, mul_kronecker_mul]

private lemma traceEven (A : Bool → M K) :
    trace (tensor false A) = trace (A false) * trace (A true) :=
  trace_kronecker _ _

private lemma traceOdd (A : Bool → M K) :
    trace (tensor true A) = trace (A false * A true) := by
  unfold trace
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Matrix.mul_apply.symm

end QuadraticTensor

open QuadraticTensor

theorem OMA.solution : type_of% @OMA.S_mo_257383_c2.main := by
  intro G K _ _ e t R e1 em et R1 Rm
  let a (g : G) (b : Bool) := (rep t b)⁻¹ * g * rep t (b ^^ e g)
  have es (b : Bool) : e (rep t b) = b := by cases b <;> simp [rep,et,e1]
  have ei (b : Bool) : e ((rep t b)⁻¹) = b := by
    have h := em ((rep t b)⁻¹) (rep t b)
    rw [inv_mul_cancel, e1, es] at h
    cases h' : e ((rep t b)⁻¹) <;> rw [h'] at h <;> cases b <;> first | rfl | contradiction
  have ha (g : G) (b : Bool) : e (a g b) = false := by
    unfold a
    rw [em, em, ei, es]
    cases b <;> cases e g <;> rfl
  let A (g : G) (b : Bool) := R (a g b)
  have prod (g h : G) (b : Bool) : A (g*h) b = A g b * A h (b ^^ e g) := by
    unfold A
    rw [← Rm _ _ (ha _ _) (ha _ _)]
    apply congrArg R
    unfold a
    rw [em, Bool.xor_assoc]
    simp [mul_assoc]
  let W : G →* N K := {
    toFun := fun g => tensor (e g) (A g)
    map_one' := by
      have h : A 1 = fun _ => 1 := by
        funext b
        simp [A,a,e1,R1]
      rw [e1, h, tensor, one_kronecker_one]
      rfl
    map_mul' := by
      intro g h
      rw [tensorMul, em]
      exact congrArg (tensor _) (funext (prod g h)) }
  refine ⟨W, fun g => ⟨rfl,?_⟩⟩
  change trace (tensor (e g) (A g)) = _
  cases hg : e g
  · rw [traceEven]
    simp [A,a,rep,hg]
  · rw [traceOdd]
    have h := prod g g false
    rw [hg] at h
    change A (g*g) false = A g false * A g true at h
    rw [← h]
    simp [A,a,rep,em,hg]
