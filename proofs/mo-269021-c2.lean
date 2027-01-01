import OMAStatements.S_mo_269021_c2
import Mathlib

namespace Rot269021

/-- `m² = 2 s²` has no integer solution with `s ≠ 0`. -/
lemma sq_ne_two_sq (m s : ℤ) (hs : s ≠ 0) : m ^ 2 ≠ 2 * s ^ 2 := by
  intro h
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have h2 : (|(m : ℝ)| / |(s : ℝ)|) ^ 2 = 2 := by
    rw [div_pow, sq_abs, sq_abs, div_eq_iff (by positivity)]
    exact_mod_cast h
  have h3 : Real.sqrt 2 = |(m : ℝ)| / |(s : ℝ)| := by
    rw [← h2, Real.sqrt_sq (by positivity)]
  have := irrational_sqrt_two
  apply this
  refine ⟨|(m : ℚ)| / |(s : ℚ)|, ?_⟩
  rw [h3]; push_cast; rfl

end Rot269021

open OMA.S_mo_269021_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_269021_c2.main := by
  intro a b c d hab hn
  have hr2pos : (0 : ℤ) < a ^ 2 + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := by rintro rfl; exact hab (by rw [ha])
      positivity
    · positivity
  set s : ℤ := a ^ 2 + b ^ 2 with hs
  set m : ℤ := a * (c - d) + b * (c + d) with hm
  -- Cauchy-Schwarz and irrationality
  have hcs : m ^ 2 ≤ 2 * s ^ 2 := by
    have : 2 * s ^ 2 - m ^ 2 = (a * (c + d) - b * (c - d)) ^ 2 := by
      rw [hm, hs]; have := hn; nlinarith [hn]
    nlinarith [sq_nonneg (a * (c + d) - b * (c - d))]
  have hlt : m ^ 2 + 1 ≤ 2 * s ^ 2 := by
    have := Rot269021.sq_ne_two_sq m s hr2pos.ne'
    omega
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2 : 0 < Real.sqrt 2 := by positivity
  have hsR : (0 : ℝ) < (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast hr2pos
  have hnR : ((c : ℝ) - d) / Real.sqrt 2 * (((c : ℝ) - d) / Real.sqrt 2) +
      ((c : ℝ) + d) / Real.sqrt 2 * (((c : ℝ) + d) / Real.sqrt 2) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    have : ((c : ℝ) ^ 2 + (d : ℝ) ^ 2) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by exact_mod_cast hn.symm
    field_simp
    rw [h2]; nlinarith [this]
  -- the cosine
  set t : ℝ := (m : ℝ) / (Real.sqrt 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) with ht
  have hcos : ((a : ℝ) * (((c : ℝ) - d) / Real.sqrt 2) + (b : ℝ) * (((c : ℝ) + d) / Real.sqrt 2)) /
      (Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) *
        Real.sqrt ((((c : ℝ) - d) / Real.sqrt 2) ^ 2 + (((c : ℝ) + d) / Real.sqrt 2) ^ 2)) = t := by
    rw [← pow_two, ← pow_two] at hnR
    rw [hnR, Real.mul_self_sqrt hsR.le, ht, hm]
    push_cast
    field_simp
  unfold ang rot45
  simp only
  rw [hcos]
  have hsRR : ((s : ℤ) : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by rw [hs]; push_cast; ring
  have h1t : 1 / (2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ^ 2) ≤ 1 - t ^ 2 := by
    have hlt' : (m : ℝ) ^ 2 + 1 ≤ 2 * ((s : ℤ) : ℝ) ^ 2 := by exact_mod_cast hlt
    rw [hsRR] at hlt'
    rw [ht, div_pow, mul_pow, h2, le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
    linarith
  have htle : t ^ 2 ≤ 1 := by
    have : 0 < 1 / (2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ^ 2) := by positivity
    linarith
  have hsin : Real.sin (Real.arccos t) = Real.sqrt (1 - t ^ 2) := Real.sin_arccos t
  have hsqrt : 1 / (Real.sqrt 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) ≤ Real.sqrt (1 - t ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow, h2, one_pow]
    simpa using h1t
  calc 1 / (Real.sqrt 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) ≤ Real.sqrt (1 - t ^ 2) := hsqrt
    _ = Real.sin (Real.arccos t) := hsin.symm
    _ ≤ Real.arccos t := Real.sin_le (Real.arccos_nonneg t)
