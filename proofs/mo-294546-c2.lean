import OMAStatements.S_mo_294546_c2
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.ExistsUnique
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_294546_c2

theorem OMA.solution : type_of% @OMA.S_mo_294546_c2.main := by
  intro H I R F D d lam _ hl inj onto dist step k
  have factor (m : ℕ) (f : H) (i : I) :
      (1+lam i)^m * F (R^[m] f) i = F f i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_assoc, step, ih]
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply inj
    funext i
    rw [← factor k x i, ← factor k y i, hxy]
  · intro a
    unfold weighted
    rw [onto]
    constructor
    · rintro ⟨f, hf⟩
      have he : F (R^[k] f) = a := by
        funext i
        have hp : 0 < 1+lam i := add_pos_of_pos_of_nonneg one_pos (hl i)
        apply mul_left_cancel₀ (pow_pos hp k).ne'
        rw [factor]
        exact congrFun hf i
      refine ⟨R^[k] f, ⟨⟨f, rfl⟩, he⟩, ?_⟩
      intro y hy
      exact inj (hy.2.trans he.symm)
    · rintro ⟨x, ⟨⟨f, rfl⟩, rfl⟩, _⟩
      exact ⟨f, funext (fun i => (factor k f i).symm)⟩
  intro f g C
  rw [dist]
  have eq (i : I) : d i * (1+lam i)^(2*k) *
      (F (R^[k] f) i - F (R^[k] g) i)^2 = d i * (F f i - F g i)^2 := by
    rw [Nat.mul_comm 2 k, pow_mul, mul_assoc, ← mul_pow, mul_sub, factor, factor]
  simp only [eq]
