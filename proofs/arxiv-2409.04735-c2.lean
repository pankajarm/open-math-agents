import OMAStatements.S_arxiv_2409_04735_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_arxiv_2409_04735_c2

private def extra : ℕ → ℕ
  | 0 => 0
  | m+1 => 2 * extra m + 1

private theorem doubling (m : ℕ) : (extra m : ℚ) = 2^m - 1 := by
  induction m with
  | zero => simp [extra]
  | succ m ih =>
    rw [extra,Nat.cast_add,Nat.cast_mul,ih,pow_succ]
    norm_num
    ring

private def geometric : ℕ → Positive
  | 0 => .nat 0
  | k+1 => .plus (.power k) (geometric k)

private theorem telescopes (k : ℕ) (q : ℚ) :
    (q-1) * eval q (geometric k) = q^k-1 := by
  induction k with
  | zero => simp [geometric,eval]
  | succ k ih =>
    rw [geometric,eval,eval,pow_succ,mul_add,ih]
    ring

private def expand (p t : Positive) : ℕ → Positive
  | 0 => p
  | m+1 => .plus (.times (.plus (.power 1) (.nat 1)) (expand p t m))
      (.times t (.nat (extra m)))

private theorem handles (g m : ℕ) (q : ℚ) :
    (q-1) * eval q (expand (geometric (2*g)) (.power 1) m) =
      q^(2*g)*(q+1)^m + (q-1) - q*2^m := by
  induction m with
  | zero =>
    rw [expand,telescopes]
    ring
  | succ m ih =>
    rw [expand]
    simp only [eval,Nat.cast_one,doubling,pow_succ]
    linear_combination (q+1)*ih

private theorem sphere (m : ℕ) (q : ℚ) :
    q*(q-1) * eval q (expand (.nat 0) (.nat 1) m) =
      (q+1)^m + (q-1) - q*2^m := by
  induction m with
  | zero =>
    simp only [expand,eval,Nat.cast_zero]
    ring
  | succ m ih =>
    rw [expand]
    simp only [eval,Nat.cast_one,doubling,pow_succ]
    linear_combination (q+1)*ih

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_04735_c2.main := by
  constructor
  · intro h m
    refine ⟨.times (.power (4*h+m+1)) (expand (geometric (2*(h+1))) (.power 1) m),?_⟩
    intro q
    rw [eval,eval,mass]
    calc
      _ = q^(3*h+m+1)*q^(h+1) *
          ((q-1)*eval q (expand (geometric (2*(h+1))) (.power 1) m)) := by ring
      _ = _ := by rw [handles]; ring
  · intro m
    refine ⟨.times (.power m) (expand (.nat 0) (.nat 1) (m+2)),?_⟩
    intro q
    rw [eval,eval,mass]
    linear_combination q^m * sphere (m+2) q
