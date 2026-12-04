import OMAStatements.S_arxiv_2103_11947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  set x : ℝ := 2 * Real.pi * θ with hx
  set w : ℂ := Complex.exp ((x : ℂ) * Complex.I) with hw
  set w' : ℂ := Complex.exp (-(x : ℂ) * Complex.I) with hw'
  have hww : w * w' = 1 := by
    rw [hw, hw', ← Complex.exp_add]; simp
  have hcos : ((Real.cos x : ℝ) : ℂ) * 2 = w + w' := by
    rw [Complex.ofReal_cos, Complex.cos, hw, hw']; ring
  have hn1 : ‖(q : ℂ) * w‖ < 1 := by
    rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, Complex.norm_real]; simpa using hq
  have hn2 : ‖(q : ℂ) * w'‖ < 1 := by
    rw [norm_mul, hw', show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real]; simpa using hq
  have h1 : HasSum (fun n : ℕ => OMA.S_arxiv_2103_11947.spectralTerm q θ n)
      (1 - (q : ℂ) * w)⁻¹ := by
    have e : (fun n : ℕ => OMA.S_arxiv_2103_11947.spectralTerm q θ n) =
        fun n : ℕ => ((q : ℂ) * w) ^ n := by
      funext k
      simp only [OMA.S_arxiv_2103_11947.spectralTerm, Int.natAbs_natCast, mul_pow, hw]
      rw [← Complex.exp_nat_mul, ← hx]
      push_cast
      ring_nf
    rw [e]
    exact hasSum_geometric_of_norm_lt_one hn1
  have h2 : HasSum (fun n : ℕ => OMA.S_arxiv_2103_11947.spectralTerm q θ (-(n + 1)))
      ((q : ℂ) * w' * (1 - (q : ℂ) * w')⁻¹) := by
    have := (hasSum_geometric_of_norm_lt_one hn2).mul_left ((q : ℂ) * w')
    have e : (fun n : ℕ => OMA.S_arxiv_2103_11947.spectralTerm q θ (-(n + 1))) =
        fun n : ℕ => (q : ℂ) * w' * ((q : ℂ) * w') ^ n := by
      funext k
      simp only [OMA.S_arxiv_2103_11947.spectralTerm, hw']
      rw [show (-((k : ℤ) + 1)).natAbs = k + 1 by omega, ← pow_succ', mul_pow,
        ← Complex.exp_nat_mul, ← hx]
      push_cast
      ring_nf
    rw [e]
    exact this
  have hs := (h1.of_nat_of_neg_add_one h2).tsum_eq
  rw [hs]
  have d1 : (1 - (q : ℂ) * w) ≠ 0 := by
    intro h
    have : (q : ℂ) * w = 1 := by linear_combination -h
    rw [this] at hn1; simp at hn1
  have d2 : (1 - (q : ℂ) * w') ≠ 0 := by
    intro h
    have : (q : ℂ) * w' = 1 := by linear_combination -h
    rw [this] at hn2; simp at hn2
  have d3 : (1 - 2 * (q : ℂ) * ((Real.cos x : ℝ) : ℂ) + (q : ℂ) ^ 2) =
      (1 - (q : ℂ) * w) * (1 - (q : ℂ) * w') := by
    linear_combination (-(q : ℂ)) * hcos - (q : ℂ) ^ 2 * hww
  rw [d3]
  field_simp
  linear_combination (-(q : ℂ) ^ 2) * hww
