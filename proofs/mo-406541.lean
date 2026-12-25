import OMAStatements.S_mo_406541

namespace OMA.S_mo_406541.Sol1

theorem p1 (a b c d : ℝ) (z : ℂ) (h : a * d - b * c = 1) (_hz : 0 < z.im) :
    ((a * z + b) / (c * z + d)).im = z.im / Complex.normSq (c * z + d) := by
  rw [Complex.div_im, ← sub_div]
  congr 1
  simp
  linear_combination z.im * h

theorem nsq (c d : ℤ) (z : ℂ) :
    Complex.normSq (c * z + d) = ((c:ℝ) * z.re + d) ^ 2 + ((c:ℝ) * z.im) ^ 2 := by
  rw [Complex.normSq_apply]; simp; ring

theorem p2 (c d : ℤ) (z : ℂ) (hc : c ≠ 0) (hz : 1 < z.im) :
    z.im / Complex.normSq (c * z + d) < 1 := by
  rw [nsq]
  have h1 : (1:ℝ) ≤ |(c:ℝ)| := by
    have := Int.one_le_abs hc
    exact_mod_cast this
  have h2 : (1:ℝ) ≤ (c:ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith
  have hpos : 0 < ((c:ℝ) * z.re + d) ^ 2 + ((c:ℝ) * z.im) ^ 2 := by
    have : ((c:ℝ) * z.im) ^ 2 = (c:ℝ)^2 * z.im ^ 2 := by ring
    nlinarith [sq_nonneg ((c:ℝ) * z.re + d)]
  rw [div_lt_one hpos]
  have : ((c:ℝ) * z.im) ^ 2 = (c:ℝ)^2 * z.im ^ 2 := by ring
  nlinarith [sq_nonneg ((c:ℝ) * z.re + d)]

theorem p3 (a b c d : ℤ) (z : ℂ) (h : a * d - b * c = 1) (hz : 1 < z.im)
    (hg : 1 < ((a * z + b) / (c * z + d)).im) :
    c = 0 ∧ ∃ n : ℤ, (a * z + b) / (c * z + d) = z + n := by
  have e := p1 a b c d z (by exact_mod_cast h) (by linarith)
  simp only [Complex.ofReal_intCast] at e
  have hc : c = 0 := by
    by_contra hc
    have := p2 c d z hc hz
    linarith
  refine ⟨hc, a * b, ?_⟩
  subst hc
  simp only [mul_zero, sub_zero] at h
  have had : (a = 1 ∧ d = 1) ∨ (a = -1 ∧ d = -1) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h with ha | ha
    · left; refine ⟨ha, ?_⟩; subst ha; simpa using h
    · right; refine ⟨ha, ?_⟩; subst ha; linarith
  rcases had with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · push_cast; ring
  · push_cast
    rw [div_eq_iff (by norm_num)]
    ring

end OMA.S_mo_406541.Sol1

open OMA.S_mo_406541.Sol1 in
theorem OMA.solution : type_of% @OMA.S_mo_406541.main :=
  ⟨p1, p2, p3⟩
