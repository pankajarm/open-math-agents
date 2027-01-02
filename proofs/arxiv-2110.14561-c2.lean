import OMAStatements.S_arxiv_2110_14561_c2
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2110_14561_c2 Finset

namespace RelativeSeries

variable {K : Type} [Field K]

private def tail (A : ℕ → K) := fun n => A (n+1)

private theorem step (A B : ℕ → K) (n : ℕ) :
    conv A B (n+1) = conv (tail A) B n + A 0 * B (n+1) := by
  unfold conv
  rw [sum_range_succ']
  simp [tail]

private theorem ass (A B E : ℕ → K) (n : ℕ) :
    conv A (conv B E) n = conv (conv A B) E n := by
  induction n generalizing A with
  | zero => simp [conv,mul_assoc]
  | succ n ih =>
    rw [step, step (conv A B), step B, ih]
    have first : conv A B 0 = A 0 * B 0 := by simp [conv]
    have split : conv (tail (conv A B)) E n =
        conv (conv (tail A) B) E n + A 0 * conv (tail B) E n := by
      unfold conv
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      change conv A B (j+1) * E (n-j) =
        conv (tail A) B j * E (n-j) + A 0 * (B (j+1)*E (n-j))
      rw [step]
      ring
    rw [split,first]
    ring

private theorem slide (s : ℕ) (A E : ℕ → K) (n : ℕ) :
    shift s (conv A E) n = conv (shift s A) E n := by
  induction s generalizing n with
  | zero => simp [show ∀ f : ℕ → K, shift 0 f = f by intro f; funext i; simp [shift]]
  | succ s ih =>
    cases n with
    | zero => simp [conv,shift]
    | succ n =>
      rw [step]
      have t : tail (shift (s+1) A) = shift s A := by funext i; simp [tail,shift]
      rw [t, ← ih]
      simp [shift]

private theorem cancel (A B E : ℕ → K) (unit : E 0 = 1)
    (h : conv A E = conv B E) : A = B := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have q := congrFun h n
    unfold conv at q
    rw [sum_range_succ, sum_range_succ, Nat.sub_self, unit, mul_one, mul_one] at q
    have t : (∑ j ∈ range n, A j * E (n-j)) = ∑ j ∈ range n, B j * E (n-j) := by
      apply sum_congr rfl
      intro j hj
      rw [ih j (mem_range.mp hj)]
    rw [t] at q
    exact add_left_cancel q

end RelativeSeries

open RelativeSeries

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14561_c2.main := by
  intro I K _ _ q η aut s T P B E _ unit wall U
  have compare : glue q η aut s T P = conv (glue q η aut s T B) E := by
    funext n
    unfold glue
    rw [conv]
    simp only [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [wall i, show conv (T i) (conv (B i) E) = conv (conv (T i) (B i)) E
      from funext (ass _ _ _), slide]
    unfold conv
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_assoc]
  rw [compare]
  constructor
  · intro h
    exact RelativeSeries.cancel _ _ _ unit h.symm
  · rintro rfl
    rfl
