import OMAStatements.S_mo_211296
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

lemma W5_211296_dist (t s : ℝ) :
    OMA.S_mo_211296.dist3 (OMA.S_mo_211296.F t s) (OMA.S_mo_211296.G t s) =
    Real.sqrt ((Real.sin t * (1 - Real.cos s)) ^ 2 + (Real.sin s * (1 - Real.cos t)) ^ 2) := by
  simp only [OMA.S_mo_211296.dist3, OMA.S_mo_211296.normSq3, OMA.S_mo_211296.F,
    OMA.S_mo_211296.G]
  congr 1
  ring

lemma W5_211296_cos (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x/2) ^ 2 := by
  have h := Real.cos_sq_add_sin_sq (x/2)
  have h2 : Real.cos x = Real.cos (2 * (x/2)) := by ring_nf
  rw [h2, Real.cos_two_mul]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_211296.main := by
  refine ⟨?_, ?_, ?_, W5_211296_dist, ?_, ?_⟩
  · intro t s
    constructor
    · simp only [OMA.S_mo_211296.normSq3, OMA.S_mo_211296.F]
      linear_combination (Real.cos s)^2 * Real.sin_sq_add_cos_sq t + Real.sin_sq_add_cos_sq s
    · simp only [OMA.S_mo_211296.normSq3, OMA.S_mo_211296.G]
      linear_combination (Real.cos t)^2 * Real.sin_sq_add_cos_sq s + Real.sin_sq_add_cos_sq t
  · intro t; simp [OMA.S_mo_211296.F, OMA.S_mo_211296.G]
  · intro s; simp [OMA.S_mo_211296.F, OMA.S_mo_211296.G]
  · intro t s
    rw [W5_211296_dist]
    have hX : |Real.sin t * (1 - Real.cos s)| ≤ |t| * (s^2/2) := by
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1 - Real.cos s by linarith [Real.cos_le_one s])]
      exact mul_le_mul Real.abs_sin_le_abs (by linarith [Real.one_sub_sq_div_two_le_cos (x := s)])
        (by linarith [Real.cos_le_one s]) (abs_nonneg t)
    have hY : |Real.sin s * (1 - Real.cos t)| ≤ |s| * (t^2/2) := by
      rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1 - Real.cos t by linarith [Real.cos_le_one t])]
      exact mul_le_mul Real.abs_sin_le_abs (by linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
        (by linarith [Real.cos_le_one t]) (abs_nonneg s)
    have hXY : ∀ X Y : ℝ, Real.sqrt (X^2 + Y^2) ≤ |X| + |Y| := by
      intro X Y
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [sq_abs X, sq_abs Y, mul_nonneg (abs_nonneg X) (abs_nonneg Y)]
    refine (hXY _ _).trans ?_
    have e : (1 / 2 : ℝ) * |s * t| * (|s| + |t|) = |t| * (s^2/2) + |s| * (t^2/2) := by
      rw [abs_mul, ← sq_abs s, ← sq_abs t]
      ring
    rw [e]
    linarith
  · have hlim : Filter.Tendsto
        (fun ε : ℝ => Real.sqrt 2 * |Real.sinc ε| * Real.sinc (ε/2) ^ 2 / 2)
        (nhds 0) (nhds (1 / Real.sqrt 2)) := by
      have hc : Continuous
          (fun ε : ℝ => Real.sqrt 2 * |Real.sinc ε| * Real.sinc (ε/2) ^ 2 / 2) := by
        have := Real.continuous_sinc
        fun_prop
      have h0 : (fun ε : ℝ => Real.sqrt 2 * |Real.sinc ε| * Real.sinc (ε/2) ^ 2 / 2) 0 =
          1 / Real.sqrt 2 := by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hpos : 0 < Real.sqrt 2 := by positivity
        simp only [zero_div, Real.sinc_zero, abs_one, mul_one, one_pow]
        field_simp
        linarith
      rw [← h0]
      exact hc.tendsto 0
    apply (tendsto_nhdsWithin_of_tendsto_nhds hlim).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have hs1 : Real.sin ε = ε * Real.sinc ε := by
      rw [Real.sinc_of_ne_zero hε'.ne']; field_simp
    have hs2 : Real.sin (ε/2) = (ε/2) * Real.sinc (ε/2) := by
      rw [Real.sinc_of_ne_zero (by positivity)]; field_simp
    have hcos : 1 - Real.cos ε = 2 * Real.sin (ε/2)^2 := W5_211296_cos ε
    rw [W5_211296_dist]
    have e : (Real.sin ε * (1 - Real.cos ε)) ^ 2 + (Real.sin ε * (1 - Real.cos ε)) ^ 2 =
        2 * (Real.sin ε * (1 - Real.cos ε))^2 := by ring
    rw [e, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs, hcos, hs2, hs1, abs_mul, abs_mul,
      abs_of_pos hε']
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ((ε/2) * Real.sinc (ε/2))^2)]
    field_simp
