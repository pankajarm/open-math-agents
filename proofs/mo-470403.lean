import OMAStatements.S_mo_470403
import Mathlib

open Real OMA.S_mo_470403

theorem OMA.solution : type_of% @OMA.S_mo_470403.main := by
  intro u e d hu he hd
  have hu0 : (0:ℝ) < u := by linarith
  have hune : u ≠ 0 := hu0.ne'
  have h1u : (1:ℝ) - u ≠ 0 := by
    intro h; linarith
  have hdu : |d / u| < 1 := by
    have : |d| = 1 := by rcases hd with h | h <;> simp [h]
    rw [abs_div, this, abs_of_pos hu0, div_lt_one hu0]; exact hu
  have h1du : (1:ℝ) - d / u ≠ 0 := by
    intro h
    have : d / u = 1 := by linarith
    rw [this] at hdu; simp at hdu
  have hud : u - d ≠ 0 := by
    rcases hd with h | h <;> subst h <;> intro h' <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hea : |e| = 1 := by rcases he with h | h <;> simp [h]
    have hda : |d| = 1 := by rcases hd with h | h <;> simp [h]
    have h1 : |u * z| < 1 := by
      rw [abs_mul, abs_of_pos hu0]
      have := mul_lt_mul_of_pos_left hz hu0
      rwa [mul_one_div, div_self hune] at this
    have hz1 : |z| < 1 := lt_trans hz (by rw [div_lt_one hu0]; exact hu)
    have h2 : |d / u * z| < 1 := by
      rw [abs_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hdu hz1.le
    have h3 : |e * z| < 1 := by rw [abs_mul, hea, one_mul]; exact hz1
    have h4 : |e * d * z| < 1 := by rw [abs_mul, abs_mul, hea, hda, one_mul, one_mul]; exact hz1
    have S := (((hasSum_pow_div_log_of_abs_lt_one h1).add (hasSum_pow_div_log_of_abs_lt_one h2)).sub
      (hasSum_pow_div_log_of_abs_lt_one h3)).sub (hasSum_pow_div_log_of_abs_lt_one h4)
    have hf : ∀ n : ℕ, fixedCount u e d (n + 1) * z ^ (n + 1) / (n + 1) =
        (u * z) ^ (n+1) / (n+1) + (d / u * z) ^ (n+1) / (n+1) - (e * z) ^ (n+1) / (n+1)
          - (e * d * z) ^ (n+1) / (n+1) := by
      intro n
      have a : u ^ (n+1) * (e * d / u) ^ (n+1) = (e*d) ^ (n+1) := by
        rw [← mul_pow]; congr 1; field_simp
      have b : e ^ (n+1) * (e * d / u) ^ (n+1) = (d/u) ^ (n+1) := by
        rw [← mul_pow]; congr 1
        rcases he with h | h <;> subst h <;> ring
      have c : fixedCount u e d (n+1) = u^(n+1) + (d/u)^(n+1) - e^(n+1) - (e*d)^(n+1) := by
        unfold fixedCount stable
        linear_combination (-1 : ℝ) * a + b
      rw [c, mul_pow u, mul_pow (d/u), mul_pow e, mul_pow (e*d)]
      ring
    unfold zetaSeries
    rw [tsum_congr hf, S.tsum_eq]
    have p1 : 0 < 1 - u * z := by linarith [(abs_lt.mp h1).2]
    have p2 : 0 < 1 - d / u * z := by linarith [(abs_lt.mp h2).2]
    have p3 : 0 < 1 - e * z := by linarith [(abs_lt.mp h3).2]
    have p4 : 0 < 1 - e * d * z := by linarith [(abs_lt.mp h4).2]
    rw [exp_sub, exp_sub, exp_add, exp_neg, exp_neg, exp_neg, exp_neg, exp_log p1, exp_log p2,
      exp_log p3, exp_log p4]
    have key : (1 - e * z) * (1 - e * d * z) =
        (1 - z) ^ orderAtOne e d * (residualFactor e z * residualFactor (e * d) z) := by
      rcases he with h | h <;> rcases hd with h' | h' <;> subst h h' <;>
        norm_num [orderAtOne, residualFactor] <;> ring
    unfold regular
    rw [mul_div_assoc', ← key]
    have q1 := p1.ne'
    have q2 := p2.ne'
    have q3 := p3.ne'
    have q4 := p4.ne'
    field_simp
  · unfold regular
    apply ContinuousAt.div
    · unfold residualFactor
      split_ifs <;> fun_prop
    · fun_prop
    · simp only [mul_one]
      exact mul_ne_zero h1u h1du
  · have hum : u - 1 ≠ 0 := by intro h; linarith
    have hup : u + 1 ≠ 0 := by intro h; linarith
    have hu2 : u ^ 2 - 1 ≠ 0 := by
      have : 0 < u^2 - 1 := by nlinarith
      exact this.ne'
    have hr : regular u e d 1 ≠ 0 := by
      unfold regular
      apply div_ne_zero
      · unfold residualFactor
        split_ifs <;> norm_num
      · simp only [mul_one]
        exact mul_ne_zero h1u h1du
    refine ⟨?_, hr⟩
    have hup' : u - -1 ≠ 0 := by rwa [sub_neg_eq_add]
    rcases he with h | h <;> rcases hd with h' | h' <;> subst h h' <;>
      norm_num [regular, leadingCount, orderAtOne, residualFactor, fixedCount, stable] <;>
      field_simp <;> ring
