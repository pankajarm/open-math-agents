import OMAStatements.S_mo_394085
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214w4B

lemma cmp (c c' x L a : ℝ) (hc : 0 < c) (hc' : 0 < c') (hx : 0 < x)
    (h1 : c * x ≤ L) (h2 : L ≤ c' * x) : L ^ a ≤ (c ^ a + c' ^ a) * x ^ a := by
  have hL : 0 < L := lt_of_lt_of_le (mul_pos hc hx) h1
  have p1 : 0 ≤ c ^ a * x ^ a := by positivity
  have p2 : 0 ≤ c' ^ a * x ^ a := by positivity
  rcases le_total 0 a with ha | ha
  · have := Real.rpow_le_rpow hL.le h2 ha
    rw [Real.mul_rpow hc'.le hx.le] at this
    nlinarith
  · have := Real.rpow_le_rpow_of_nonpos (mul_pos hc hx) h1 ha
    rw [Real.mul_rpow hc.le hx.le] at this
    nlinarith

lemma summ_iff (p : ℝ) :
    (Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ p) ↔ p < -1 := by
  rw [← Real.summable_nat_rpow (p := p)]
  exact summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1

end OMA.X214w4B

open OMA.X214w4B in
theorem OMA.solution : type_of% @OMA.S_mo_394085.main := by
  intro d c₁ c₂ s lam hd hc1 hc2 hlo hhi
  set a : ℝ := -(1 + s) with ha
  have hx : ∀ k : ℕ, 0 < ((k + 1 : ℕ) : ℝ) ^ (2 / d) := fun k => by positivity
  have hL : ∀ k : ℕ, 0 < lam (k + 1) := fun k =>
    lt_of_lt_of_le (mul_pos hc1 (hx k)) (hlo k)
  have hpow : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) ^ (2 / d)) ^ a = ((k + 1 : ℕ) : ℝ) ^ (2 / d * a) :=
    fun k => by rw [← Real.rpow_mul (by positivity)]
  have up : ∀ k : ℕ, lam (k + 1) ^ a ≤ (c₁ ^ a + c₂ ^ a) * ((k + 1 : ℕ) : ℝ) ^ (2 / d * a) :=
    fun k => by rw [← hpow]; exact cmp c₁ c₂ _ _ a hc1 hc2 (hx k) (hlo k) (hhi k)
  have dn : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (2 / d * a) ≤
      ((1 / c₂) ^ a + (1 / c₁) ^ a) * lam (k + 1) ^ a := by
    intro k
    rw [← hpow]
    apply cmp (1 / c₂) (1 / c₁) _ _ a (by positivity) (by positivity) (hL k)
    · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc2]; linarith [hhi k]
    · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc1]; linarith [hlo k]
  have key : (Summable fun k : ℕ => lam (k + 1) ^ a) ↔
      Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (2 / d * a) := by
    constructor
    · intro h
      exact Summable.of_nonneg_of_le (fun k => by positivity) dn (h.mul_left _)
    · intro h
      exact Summable.of_nonneg_of_le (fun k => (Real.rpow_pos_of_pos (hL k) a).le) up
        (h.mul_left _)
  rw [key, summ_iff, ha]
  constructor
  · intro h
    have : 2 / d * -(1 + s) * d < -1 * d := mul_lt_mul_of_pos_right h hd
    have e : 2 / d * -(1 + s) * d = -(2 * (1 + s)) := by field_simp
    rw [e] at this
    linarith
  · intro h
    rw [show 2 / d * -(1 + s) = -(2 * (1 + s)) / d by ring, div_lt_iff₀ hd]
    linarith
