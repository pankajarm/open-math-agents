import OMAStatements.S_mo_256854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y hy
  set z : ℚ := 3 * y with hz
  have hz2 : z ^ 2 = ((9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x : ℤ) : ℚ) := by
    rw [hz, mul_pow, hy]
    push_cast
    ring
  have hden : z.den = 1 := by
    have h1 : (z ^ 2).den = 1 := by rw [hz2]; exact (fun n : ℤ => (rfl : ((n : ℚ)).den = 1)) _
    rw [Rat.den_pow] at h1
    simpa [Nat.pow_eq_one] using h1
  have hzn : z = (z.num : ℚ) := (Rat.coe_int_num_of_den_eq_one hden).symm
  have hint : z.num ^ 2 = 9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x := by
    have : ((z.num ^ 2 : ℤ) : ℚ) = ((9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x : ℤ) : ℚ) := by
      rw [← hz2, hzn]; push_cast; rfl
    exact_mod_cast this
  have hmod : ((z.num : ZMod 3)) ^ 2 = 2 * (x : ZMod 3) ^ 2 := by
    have := congrArg (fun t : ℤ => (t : ZMod 3)) hint
    push_cast at this
    rw [this]
    have h9 : (9 : ZMod 3) = 0 := by decide
    have h54 : (54 : ZMod 3) = 0 := by decide
    have h27 : (27 : ZMod 3) = 0 := by decide
    rw [h9, h54, h27]
    ring
  have key : ∀ a b : ZMod 3, a ^ 2 = 2 * b ^ 2 → b = 0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp (key _ _ hmod)
