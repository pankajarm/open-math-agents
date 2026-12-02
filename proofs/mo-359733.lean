import OMAStatements.S_mo_359733
import Mathlib

namespace OMA.P359733

open OMA.S_mo_359733

@[simp] lemma m11 : (T.one * T.one : T) = T.one := rfl
@[simp] lemma m1x : (T.one * T.x : T) = T.x := rfl
@[simp] lemma m1y : (T.one * T.y : T) = T.y := rfl
@[simp] lemma mx1 : (T.x * T.one : T) = T.x := rfl
@[simp] lemma mxx : (T.x * T.x : T) = T.x := rfl
@[simp] lemma mxy : (T.x * T.y : T) = T.x := rfl
@[simp] lemma my1 : (T.y * T.one : T) = T.y := rfl
@[simp] lemma myx : (T.y * T.x : T) = T.y := rfl
@[simp] lemma myy : (T.y * T.y : T) = T.y := rfl
lemma one_eq : (1 : T) = T.one := rfl

lemma expand {K : Type} [Field K] (z : MonoidAlgebra K T) :
    z = MonoidAlgebra.single T.one (z.coeff T.one) + MonoidAlgebra.single T.x (z.coeff T.x) +
      MonoidAlgebra.single T.y (z.coeff T.y) := by
  ext t
  cases t <;> simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma part2 {K : Type} [Field K] (a : MonoidAlgebra K T) :
    (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) * a *
      (MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y) = 0 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [mul_add, add_mul, hf, hg, add_zero]
  | single t c =>
    cases t <;>
    simp [MonoidAlgebra.of_apply, sub_mul, mul_sub, MonoidAlgebra.single_mul_single]

lemma part3 {K : Type} [Field K] :
    MonoidAlgebra.of K T T.x - MonoidAlgebra.of K T T.y ≠ 0 := by
  intro h
  have := congrArg (fun z : MonoidAlgebra K T => z.coeff T.x) h
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.single_apply] at this

lemma part1 {K : Type} [Field K] :
    Subalgebra.center K (MonoidAlgebra K T) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro z hz
  rw [Subalgebra.mem_center_iff] at hz
  have hx := congrArg (fun w : MonoidAlgebra K T => w.coeff T.y) (hz (MonoidAlgebra.of K T T.x))
  have hy := congrArg (fun w : MonoidAlgebra K T => w.coeff T.x) (hz (MonoidAlgebra.of K T T.y))
  rw [expand z] at hx hy
  simp [MonoidAlgebra.of_apply, mul_add, add_mul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hx hy
  rw [Algebra.mem_bot]
  refine ⟨z.coeff T.one, ?_⟩
  rw [MonoidAlgebra.coe_algebraMap]
  conv_rhs => rw [expand z]
  simp [one_eq, ← hx, ← hy]

end OMA.P359733

theorem OMA.solution : type_of% @OMA.S_mo_359733.main := by
  intro K _
  refine ⟨OMA.P359733.part1, OMA.P359733.part2, OMA.P359733.part3, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := h (MonoidAlgebra.of K _ OMA.S_mo_359733.T.x -
    MonoidAlgebra.of K _ OMA.S_mo_359733.T.y)
  rw [OMA.P359733.part2 b] at hb
  exact OMA.P359733.part3 hb
