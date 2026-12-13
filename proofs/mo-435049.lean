import OMAStatements.S_mo_435049
import Mathlib
-- Credit: @pankajarm

namespace OMA.X199w3D

theorem key (m c v p : ℝ) (hm : 3 ≤ m) (hc : 0 < c) (hv : 0 < v) (hp : 0 < p)
    (h : ∀ L : ℝ, 0 < L → L * v ≤ c * (2 * v + L * p) ^ (m / (m - 1))) :
    v ≤ (c * (2 * m) ^ (m / (m - 1)) / (2 * (m - 1))) ^ ((m - 1) / (m - 2)) *
          p ^ ((m - 1) / (m - 2)) := by
  have hm1 : 0 < m - 1 := by linarith
  have hm2 : 0 < m - 2 := by linarith
  set e := m / (m - 1) with he
  set r := (m - 1) / (m - 2) with hr
  have hr0 : 0 < r := div_pos hm1 hm2
  set s := r⁻¹ with hs
  have hse : s + e = 2 := by
    rw [hs, hr, he, inv_div]
    field_simp
    ring
  have hL : 0 < 2 * (m - 1) * v / p := by positivity
  have h1 := h _ hL
  have h2 : 2 * v + 2 * (m - 1) * v / p * p = 2 * m * v := by
    field_simp
    ring
  rw [h2, Real.mul_rpow (by positivity) hv.le] at h1
  have hv2 : v ^ s * v ^ e = v * v := by
    rw [← Real.rpow_add hv, hse, Real.rpow_two, sq]
  have hve : 0 < v ^ e := Real.rpow_pos_of_pos hv e
  have h3 : 2 * (m - 1) * (v ^ s * v ^ e) ≤ c * (2 * m) ^ e * p * v ^ e := by
    rw [hv2]
    have : 2 * (m - 1) * v / p * v * p ≤ c * ((2 * m) ^ e * v ^ e) * p :=
      mul_le_mul_of_nonneg_right h1 hp.le
    have h4 : 2 * (m - 1) * v / p * v * p = 2 * (m - 1) * (v * v) := by
      field_simp
    rw [h4] at this
    linarith
  have h5 : 2 * (m - 1) * v ^ s ≤ c * (2 * m) ^ e * p := by
    have : (2 * (m - 1) * v ^ s) * v ^ e ≤ (c * (2 * m) ^ e * p) * v ^ e := by
      linarith
    exact le_of_mul_le_mul_right this hve
  have h6 : v ^ s ≤ c * (2 * m) ^ e / (2 * (m - 1)) * p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hK : 0 ≤ c * (2 * m) ^ e / (2 * (m - 1)) := by positivity
  calc v = (v ^ s) ^ r := by rw [hs, Real.rpow_inv_rpow hv.le hr0.ne']
    _ ≤ (c * (2 * m) ^ e / (2 * (m - 1)) * p) ^ r :=
        Real.rpow_le_rpow (by positivity) h6 hr0.le
    _ = _ := Real.mul_rpow hK hp.le

end OMA.X199w3D

theorem OMA.solution : type_of% @OMA.S_mo_435049.main := by
  intro n c v p hn hc hv hp h
  have hm : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact OMA.X199w3D.key (n : ℝ) c v p hm hc hv hp h
