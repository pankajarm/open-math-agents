import OMAStatements.S_mo_164333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164333.main := by
  intro f hf h3 x
  set a := f 1 with ha
  have hint : ∀ n : ℤ, f (n : ℤ_[2]) = a * n := by
    intro n
    have : f (n : ℤ_[2]) = n • f 1 := by rw [← map_zsmul]; simp
    rw [this, zsmul_eq_mul, mul_comm]
  have hlin : ∀ y, f y = a * y := by
    intro y
    have hc : Continuous (fun y => a * y) := continuous_const.mul continuous_id
    have := (PadicInt.denseRange_intCast (p := 2)).equalizer hf hc (funext hint)
    exact congrFun this y
  have h1 := h3 1
  rw [hlin, hlin, hlin] at h1
  have ha3 : (a - 1) * (a ^ 2 + a + 1) = 0 := by linear_combination h1
  have hne : a ^ 2 + a + 1 ≠ 0 := by
    intro h
    have := congrArg (PadicInt.toZMod (p := 2)) h
    simp only [map_add, map_pow, map_one, map_zero] at this
    generalize PadicInt.toZMod a = b at this
    revert b this; decide
  have : a = 1 := by
    rcases mul_eq_zero.mp ha3 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  rw [hlin, this, one_mul]
