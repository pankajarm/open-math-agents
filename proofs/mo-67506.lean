import OMAStatements.S_mo_67506
import Mathlib
-- Credit: @pankajarm

namespace OMA.X201w4B

lemma summ (y : ℝ) (hy : 0 < y) :
    Summable (fun j : ℕ => (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2)) := by
  have hr : 0 < Real.pi / y ^ 2 := by positivity
  refine (Real.summable_pow_mul_exp_neg_nat_mul 2 hr).of_nonneg_of_le
    (fun _ => by positivity) (fun j => ?_)
  gcongr
  have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h
      nlinarith
  have hp : 0 ≤ Real.pi / y ^ 2 := hr.le
  have : -Real.pi * (j : ℝ) ^ 2 / y ^ 2 = -(Real.pi / y ^ 2) * (j : ℝ) ^ 2 := by ring
  rw [this]
  nlinarith

theorem sol : type_of% @OMA.S_mo_67506.main := by
  intro y hy
  refine ⟨summ y hy, ?_⟩
  apply mul_pos (by positivity)
  exact (summ y hy).tsum_pos (fun _ => by positivity) 1 (by positivity)

end OMA.X201w4B

theorem OMA.solution : type_of% @OMA.S_mo_67506.main := OMA.X201w4B.sol
