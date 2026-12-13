import OMAStatements.S_mo_343816
import Mathlib
-- Credit: @pankajarm

lemma cone_cs_x214 (x1 y1 x2 y2 : ℝ) :
    x1 * x2 + y1 * y2 ≤ Real.sqrt (x1 ^ 2 + y1 ^ 2) * Real.sqrt (x2 ^ 2 + y2 ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  nlinarith [sq_nonneg (x1 * y2 - x2 * y1)]

lemma cone_tri_x214 (x1 y1 x2 y2 a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt ((a * x1 + b * x2) ^ 2 + (a * y1 + b * y2) ^ 2) ≤
      a * Real.sqrt (x1 ^ 2 + y1 ^ 2) + b * Real.sqrt (x2 ^ 2 + y2 ^ 2) := by
  have h1 := Real.sq_sqrt (show 0 ≤ x1 ^ 2 + y1 ^ 2 by positivity)
  have h2 := Real.sq_sqrt (show 0 ≤ x2 ^ 2 + y2 ^ 2 by positivity)
  have hc := cone_cs_x214 x1 y1 x2 y2
  have s1 := Real.sqrt_nonneg (x1 ^ 2 + y1 ^ 2)
  have s2 := Real.sqrt_nonneg (x2 ^ 2 + y2 ^ 2)
  rw [Real.sqrt_le_left (by positivity)]
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have e : (a * Real.sqrt (x1 ^ 2 + y1 ^ 2) + b * Real.sqrt (x2 ^ 2 + y2 ^ 2)) ^ 2 =
      a ^ 2 * (x1 ^ 2 + y1 ^ 2) + 2 * (a * b) * (Real.sqrt (x1 ^ 2 + y1 ^ 2) *
        Real.sqrt (x2 ^ 2 + y2 ^ 2)) + b ^ 2 * (x2 ^ 2 + y2 ^ 2) := by
    linear_combination a ^ 2 * h1 + b ^ 2 * h2
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hc hab]

theorem OMA.solution : type_of% @OMA.S_mo_343816.main := by
  refine ⟨⟨(0, 0, 0), by simp [OMA.S_mo_343816.solidCone]⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      positivity
    · simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      have := cone_tri_x214 p.1 p.2.1 q.1 q.2.1 a b ha hb
      nlinarith [mul_le_mul_of_nonneg_left hp2 ha, mul_le_mul_of_nonneg_left hq2 hb]
  · apply Metric.isCompact_of_isClosed_isBounded
    · apply IsClosed.inter
      · exact isClosed_le continuous_const (continuous_snd.comp continuous_snd)
      · exact isClosed_le (continuous_snd.comp continuous_snd)
          (continuous_const.sub (Real.continuous_sqrt.comp
            ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))))
    · refine (Metric.isBounded_Icc ((-1 : ℝ), (-1 : ℝ), (0 : ℝ)) (1, 1, 1)).subset ?_
      rintro ⟨x, y, z⟩ ⟨h1, h2⟩
      simp only at h1 h2
      have hx : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg y])
      have hy : |y| ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg x])
      have hx' := abs_le.mp (hx.trans (by linarith : Real.sqrt (x ^ 2 + y ^ 2) ≤ 1))
      have hy' := abs_le.mp (hy.trans (by linarith : Real.sqrt (x ^ 2 + y ^ 2) ≤ 1))
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp <;> linarith [Real.sqrt_nonneg (x ^ 2 + y ^ 2)]
