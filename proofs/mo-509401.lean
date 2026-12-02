import OMAStatements.S_mo_509401
import Mathlib

theorem OMA.iter_shift_aux (a : ℂ) (k : ℕ) : ∀ g : ℂ → ℂ,
    deriv^[k] (fun z => g (z + a)) = fun z => deriv^[k] g (z + a) := by
  induction k with
  | zero => intro g; rfl
  | succ k ih =>
    intro g
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : deriv (fun z => g (z + a)) = fun z => deriv g (z + a) := by
      funext z; exact deriv_comp_add_const ..
    rw [this, ih]

theorem OMA.solution : type_of% @OMA.S_mo_509401.main := by
  intro s k hsk
  simp only
  have hterm : ∀ n : ℕ, iteratedDeriv k (fun z : ℂ => (z + 1) ^ (-(s : ℤ))) (n : ℂ) =
      (∏ i ∈ Finset.range k, (-(s : ℂ) - i)) * (1 / ((n : ℂ) + 1) ^ (s + k)) := by
    intro n
    rw [iteratedDeriv_eq_iterate, OMA.iter_shift_aux 1 k (fun z : ℂ => z ^ (-(s : ℤ)))]
    simp only
    rw [iter_deriv_zpow]
    push_cast
    congr 1
    have h : -(s : ℤ) - (k : ℤ) = -((s + k : ℕ) : ℤ) := by push_cast; ring
    rw [h, zpow_neg, zpow_natCast, one_div]
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  rw [zeta_nat_eq_tsum_of_gt_one hsk]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (s + k)) := by
    refine Summable.of_norm ?_
    refine (Real.summable_one_div_nat_pow.2 hsk).congr (fun n => ?_)
    simp
  rw [hsum.tsum_eq_zero_add]
  have h0 : (1 : ℂ) / ((0 : ℕ) : ℂ) ^ (s + k) = 0 := by
    rw [Nat.cast_zero, zero_pow (by omega), div_zero]
  rw [h0, zero_add]
  push_cast
  rfl
