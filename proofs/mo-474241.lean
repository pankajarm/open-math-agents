import OMAStatements.S_mo_474241
import Mathlib

namespace OMA.W243

theorem xlog_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * Real.log (x / y) := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp; linarith
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h hy)
    rw [inv_div] at h1
    have h2 : x * (1 - y / x) = x - y := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 h.le]

theorem xlog_split (x y z : ℝ) (hy : 0 < y) (hz : 0 < z) :
    x * Real.log (x / z) = x * Real.log (x / y) + x * Real.log (y / z) := by
  rcases eq_or_ne x 0 with h | h
  · subst h; simp
  · rw [← mul_add, ← Real.log_mul (div_ne_zero h hy.ne') (div_ne_zero hy.ne' hz.ne')]
    congr 2; field_simp

theorem cs_id (a b w r X Y : ℝ) (hab : a ^ 2 / 2 + w = 7/8) (hb2 : b ^ 2 = w)
    (hX2 : X ^ 2 = r) (hY2 : Y ^ 2 = 1 - 2 * r) :
    7/8 - (a * X + b * Y) ^ 2 = (a * Y - 2 * b * X) ^ 2 / 2 := by
  linear_combination (-(a^2+2*b^2))*hX2 - (b^2+a^2/2)*hY2 - hb2 - hab

theorem hell_le (a b w r : ℝ) (hab : a ^ 2 / 2 + w = 7/8) (hb2 : b ^ 2 = w)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1/2) :
    a * Real.sqrt r + b * Real.sqrt (1 - 2 * r) ≤ Real.sqrt (7/8) := by
  have hX2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
  have hY2 : Real.sqrt (1 - 2 * r) ^ 2 = 1 - 2 * r := Real.sq_sqrt (by linarith)
  have h := cs_id a b w r _ _ hab hb2 hX2 hY2
  have hS : (a * Real.sqrt r + b * Real.sqrt (1 - 2 * r)) ^ 2 ≤ 7/8 := by
    nlinarith [sq_nonneg (a * Real.sqrt (1 - 2 * r) - 2 * b * Real.sqrt r)]
  exact (Real.abs_le_sqrt hS).trans' (le_abs_self _)

theorem hell_eq (a b w : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hw0 : 0 ≤ w)
    (hab : a ^ 2 / 2 + w = 7/8) (hb2 : b ^ 2 = w) :
    a * Real.sqrt (2 * a ^ 2 / 7) + b * Real.sqrt (1 - 2 * (2 * a ^ 2 / 7)) = Real.sqrt (7/8) := by
  have hX0 : 0 ≤ Real.sqrt (2 * a ^ 2 / 7) := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Real.sqrt (1 - 2 * (2 * a ^ 2 / 7)) := Real.sqrt_nonneg _
  have hX2 : Real.sqrt (2 * a ^ 2 / 7) ^ 2 = 2 * a ^ 2 / 7 := Real.sq_sqrt (by positivity)
  have hY2 : Real.sqrt (1 - 2 * (2 * a ^ 2 / 7)) ^ 2 = 1 - 2 * (2 * a ^ 2 / 7) :=
    Real.sq_sqrt (by nlinarith)
  have hEq : a * Real.sqrt (1 - 2 * (2 * a ^ 2 / 7)) = 2 * b * Real.sqrt (2 * a ^ 2 / 7) := by
    have h1 : (a * Real.sqrt (1 - 2 * (2 * a ^ 2 / 7))) ^ 2
        = (2 * b * Real.sqrt (2 * a ^ 2 / 7)) ^ 2 := by
      linear_combination a^2 * hY2 - 4 * Real.sqrt (2 * a ^ 2 / 7) ^ 2 * hb2
        - 4 * w * hX2 - (8 * a ^ 2 / 7) * hab
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num)).1 h1
  have h := cs_id a b w _ _ _ hab hb2 hX2 hY2
  rw [hEq, sub_self] at h
  have hS2 : (a * Real.sqrt (2 * a ^ 2 / 7) + b * Real.sqrt (1 - 2 * (2 * a ^ 2 / 7))) ^ 2 = 7/8 := by
    linear_combination -h
  rw [← hS2]; exact (Real.sqrt_sq (by positivity)).symm

end OMA.W243

theorem OMA.solution : type_of% @OMA.S_mo_474241.main := by
  intro L
  set t : ℝ := min (1/10) (Real.exp L / 4) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/10 := min_le_left _ _
  have ht2 : t ≤ Real.exp L / 4 := min_le_right _ _
  set u : ℝ := (t + 1/2) ^ 2 with hu
  set v : ℝ := t ^ 2 with hv
  set w : ℝ := 3/4 - t - 2 * t ^ 2 with hw
  set m : ℝ := 4/3 * t * (t + 1/2) with hm
  have hu0 : 0 < u := by positivity
  have hv0 : 0 < v := by positivity
  have hw0 : 0 < w := by nlinarith
  have hm0 : 0 < m := by positivity
  have hm1 : 0 < 1 - 2 * m := by nlinarith
  refine ⟨u, v, w, m, hu0, hv0, hw0, by ring, ⟨hm0.le, by nlinarith⟩, ?_, ?_, ?_⟩
  · -- KL minimality
    intro r hr
    obtain ⟨hr0, hr1⟩ := hr
    have hstat : Real.log (m / u) + Real.log (m / v) = 2 * Real.log ((1 - 2 * m) / w) := by
      rw [← Real.log_mul (by positivity) (by positivity), show (2:ℝ) * Real.log ((1 - 2 * m) / w) = Real.log (((1 - 2 * m) / w) ^ 2) by rw [Real.log_pow]; norm_num]
      congr 1
      rw [div_mul_div_comm, div_pow, div_eq_div_iff (by positivity) (by positivity)]
      rw [hm, hu, hv, hw]
      ring
    have e1 := OMA.W243.xlog_split r m u hm0 hu0
    have e2 := OMA.W243.xlog_split r m v hm0 hv0
    have e3 := OMA.W243.xlog_split (1 - 2 * r) (1 - 2 * m) w hm1 hw0
    have f1 := OMA.W243.xlog_split m m u hm0 hu0
    have f2 := OMA.W243.xlog_split m m v hm0 hv0
    have f3 := OMA.W243.xlog_split (1 - 2 * m) (1 - 2 * m) w hm1 hw0
    have g1 := OMA.W243.xlog_ge r m hr0 hm0
    have g3 := OMA.W243.xlog_ge (1 - 2 * r) (1 - 2 * m) (by linarith) hm1
    rw [div_self hm0.ne', Real.log_one] at f1 f2
    rw [div_self hm1.ne', Real.log_one] at f3
    unfold OMA.S_mo_474241.kl
    rw [e1, e2, e3, f1, f2, f3]
    have : r * Real.log (m / u) + r * Real.log (m / v) + (1 - 2 * r) * Real.log ((1 - 2 * m) / w)
        = Real.log ((1 - 2 * m) / w) := by
      rw [← mul_add, hstat]; ring
    have : m * Real.log (m / u) + m * Real.log (m / v) + (1 - 2 * m) * Real.log ((1 - 2 * m) / w)
        = Real.log ((1 - 2 * m) / w) := by
      rw [← mul_add, hstat]; ring
    nlinarith
  · -- Hellinger
    have hsu : Real.sqrt u = t + 1/2 := Real.sqrt_sq (by linarith)
    have hsv : Real.sqrt v = t := Real.sqrt_sq ht0.le
    have hb2 : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw0.le
    have hab : (2 * t + 1/2) ^ 2 / 2 + w = 7/8 := by rw [hw]; ring
    have hhell : ∀ r, OMA.S_mo_474241.hell u v w r =
        2 - 2 * ((2 * t + 1/2) * Real.sqrt r + Real.sqrt w * Real.sqrt (1 - 2 * r)) := by
      intro r; unfold OMA.S_mo_474241.hell; rw [hsu, hsv]; ring
    constructor
    · refine ⟨2 * (2 * t + 1/2) ^ 2 / 7, ⟨by positivity, by nlinarith⟩, ?_⟩
      rw [hhell, OMA.W243.hell_eq _ _ w (by positivity) (Real.sqrt_nonneg _) hw0.le hab hb2]
    · rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
      rw [hhell]
      have := OMA.W243.hell_le _ _ w r hab hb2 hr0 hr1
      linarith
  · have hmu : m / u < Real.exp L := by
      rw [div_lt_iff₀ hu0, hm, hu]
      have hE : 4 * t ≤ Real.exp L := by linarith
      nlinarith
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    exact hmu
