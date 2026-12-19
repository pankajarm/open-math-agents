import OMAStatements.S_mo_380973
import Mathlib

namespace OMA.W3004.H380973

open MeasureTheory Filter Topology OMA.S_mo_380973

theorem gauss_C (β : ℝ) (hβ : 0 < β) (c : ℂ) :
    ∫ z : ℂ, Real.exp (-β * ‖z - c‖ ^ 2) = Real.pi / β := by
  rw [integral_sub_right_eq_self (fun z : ℂ => Real.exp (-β * ‖z‖ ^ 2)) c]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hβ]
  simp [Complex.finrank_real_complex]

theorem gauss_int (β : ℝ) (hβ : 0 < β) (c : ℂ) :
    Integrable (fun z : ℂ => Real.exp (-β * ‖z - c‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := (β : ℂ))
    (by simpa using hβ) 0 0
  have h2 : Integrable (fun z : ℂ => Real.exp (-β * ‖z‖ ^ 2)) := by
    refine h.norm.congr (ae_of_all _ fun z => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    simp only [neg_mul, Complex.neg_re]
    norm_cast
  exact h2.comp_sub_right c

theorem scale (f : ℂ → ℂ) (s : ℝ) (c : ℂ) :
    ∫ w : ℂ, f (c + s • w) = |(s ^ 2)⁻¹| • ∫ z : ℂ, f z := by
  rw [Measure.integral_comp_smul (volume : Measure ℂ) (fun y => f (c + y)) s]
  rw [integral_add_left_eq_self]
  simp [Complex.finrank_real_complex]

theorem sumN (a : ℝ) (ha : 0 < a) : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  refine (Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr ha)).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) (fun n => Real.exp_le_exp.mpr ?_)
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  nlinarith

theorem sumZ (a : ℝ) (ha : 0 < a) : Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using sumN a ha
  · simpa using sumN a ha

theorem norm_cexp_neg (t : ℂ) (x : ℝ) :
    ‖Complex.exp (-t * (x : ℂ))‖ = Real.exp (-t.re * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem period_sq (ρ : ℂ) (q : ℤ × ℤ) :
    ‖period ρ q‖ ^ 2 = ((q.1 : ℝ) + q.2 * ρ.re) ^ 2 + ((q.2 : ℝ) * ρ.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [period]
  ring

theorem lattice_lb (ρ : ℂ) (hρ : 0 < ρ.im) : ∃ κ > 0, ∀ q : ℤ × ℤ,
    κ * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ ‖period ρ q‖ ^ 2 := by
  refine ⟨ρ.im ^ 2 / (4 * (1 + ρ.re ^ 2 + ρ.im ^ 2)), by positivity, fun q => ?_⟩
  rw [period_sq]
  set x := ρ.re
  set y := ρ.im
  set m := (q.1 : ℝ)
  set r := (q.2 : ℝ)
  have hD : 0 < 4 * (1 + x ^ 2 + y ^ 2) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  have h1 : m ^ 2 ≤ 2 * (m + r * x) ^ 2 + 2 * (r * x) ^ 2 := by
    nlinarith [sq_nonneg (m + r * x + r * x)]
  have h2 : y ^ 2 * m ^ 2 ≤ y ^ 2 * (2 * (m + r * x) ^ 2 + 2 * (r * x) ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
  nlinarith [h2, sq_nonneg (m + r * x), sq_nonneg (r * y),
    mul_nonneg (sq_nonneg (m + r * x)) (sq_nonneg x),
    mul_nonneg (sq_nonneg (m + r * x)) (sq_nonneg y),
    mul_nonneg (sq_nonneg (r * y)) (sq_nonneg x),
    mul_nonneg (sq_nonneg (r * y)) (sq_nonneg y)]

theorem lattice_one (ρ : ℂ) (κ : ℝ) (hκ : 0 < κ)
    (h : ∀ q : ℤ × ℤ, κ * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ ‖period ρ q‖ ^ 2)
    (q : ℤ × ℤ) (hq : q ≠ 0) : κ ≤ ‖period ρ q‖ ^ 2 := by
  have h1 : (1 : ℝ) ≤ (q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2 := by
    have : q.1 ≠ 0 ∨ q.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hq (Prod.ext hc.1 hc.2)
    rcases this with h1 | h1
    · have : (1 : ℤ) ≤ q.1 ^ 2 := by
        have := sq_pos_of_ne_zero h1
        omega
      have : (1 : ℝ) ≤ (q.1 : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (q.2 : ℝ)]
    · have : (1 : ℤ) ≤ q.2 ^ 2 := by
        have := sq_pos_of_ne_zero h1
        omega
      have : (1 : ℝ) ≤ (q.2 : ℝ) ^ 2 := by exact_mod_cast this
      nlinarith [sq_nonneg (q.1 : ℝ)]
  nlinarith [h q]

theorem quad_lb (δ R : ℝ) (hδ : 0 < δ) : ∃ κ > 0, ∀ (A B z : ℂ), δ ≤ z.im → ‖z‖ ≤ R →
    κ * (‖A‖ ^ 2 + ‖B‖ ^ 2) ≤ ‖A - z * B‖ ^ 2 + ‖A - star z * B‖ ^ 2 := by
  set C : ℝ := (1 + |R| / (2 * δ)) ^ 2 + 1 / (4 * δ ^ 2) with hC
  have hCpos : 0 < C := by positivity
  refine ⟨1 / (2 * C), by positivity, fun A B z hz hzR => ?_⟩
  set u := A - z * B
  set v := A - star z * B
  have hvu : v - u = (2 * z.im * Complex.I) * B := by
    have : z - star z = 2 * z.im * Complex.I := by
      rw [Complex.star_def, Complex.sub_conj]
      push_cast
      ring
    simp only [u, v]
    rw [← this]
    ring
  have hB : 2 * δ * ‖B‖ ≤ ‖u‖ + ‖v‖ := by
    have h1 : ‖v - u‖ = 2 * z.im * ‖B‖ := by
      rw [hvu, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      ring
    have h2 : ‖v - u‖ ≤ ‖u‖ + ‖v‖ := by
      calc ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
        _ = ‖u‖ + ‖v‖ := add_comm _ _
    have h3 : 2 * δ * ‖B‖ ≤ 2 * z.im * ‖B‖ := by
      have := norm_nonneg B
      nlinarith
    linarith
  have hA : ‖A‖ ≤ ‖u‖ + |R| * ‖B‖ := by
    have : A = u + z * B := by simp only [u]; ring
    calc ‖A‖ = ‖u + z * B‖ := by rw [← this]
      _ ≤ ‖u‖ + ‖z * B‖ := norm_add_le _ _
      _ = ‖u‖ + ‖z‖ * ‖B‖ := by rw [norm_mul]
      _ ≤ ‖u‖ + |R| * ‖B‖ := by
        have := norm_nonneg B
        have : ‖z‖ ≤ |R| := hzR.trans (le_abs_self R)
        nlinarith
  set s := ‖u‖ + ‖v‖
  have hs0 : 0 ≤ s := by positivity
  have hB' : ‖B‖ ≤ s / (2 * δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hA' : ‖A‖ ≤ (1 + |R| / (2 * δ)) * s := by
    have : |R| * ‖B‖ ≤ |R| * (s / (2 * δ)) :=
      mul_le_mul_of_nonneg_left hB' (abs_nonneg R)
    have e : (1 + |R| / (2 * δ)) * s = s + |R| * (s / (2 * δ)) := by ring
    rw [e]
    have : ‖u‖ ≤ s := by simp only [s]; linarith [norm_nonneg v]
    linarith
  have hA2 : ‖A‖ ^ 2 ≤ ((1 + |R| / (2 * δ)) * s) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg A) hA' 2
  have hB2 : ‖B‖ ^ 2 ≤ (s / (2 * δ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg B) hB' 2
  have hss : s ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    simp only [s]
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hsum : ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ C * s ^ 2 := by
    have e1 : ((1 + |R| / (2 * δ)) * s) ^ 2 = (1 + |R| / (2 * δ)) ^ 2 * s ^ 2 := by ring
    have e2 : (s / (2 * δ)) ^ 2 = 1 / (4 * δ ^ 2) * s ^ 2 := by
      field_simp
      ring
    rw [hC]
    nlinarith [hA2, hB2, e1, e2]
  have : ‖A‖ ^ 2 + ‖B‖ ^ 2 ≤ 2 * C * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hss hCpos.le]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

theorem sum_lattice (ρ : ℂ) (hρ : 0 < ρ.im) (c : ℝ) (hc : 0 < c) :
    Summable (fun p : Lattice =>
      Real.exp (-c * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2))) := by
  obtain ⟨κ, hκ, hlb⟩ := lattice_lb ρ hρ
  set e : ℤ → ℝ := fun n => Real.exp (-(c * κ) * (n : ℝ) ^ 2)
  have he : Summable e := sumZ (c * κ) (by positivity)
  have he0 : 0 ≤ e := fun n => (Real.exp_pos _).le
  have h2 : Summable (fun q : ℤ × ℤ => e q.1 * e q.2) := he.mul_of_nonneg he he0 he0
  have h20 : 0 ≤ (fun q : ℤ × ℤ => e q.1 * e q.2) := fun q => mul_nonneg (he0 _) (he0 _)
  have h4 : Summable (fun p : Lattice => (e p.1.1 * e p.1.2) * (e p.2.1 * e p.2.2)) :=
    h2.mul_of_nonneg h2 h20 h20
  refine h4.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_)
  simp only [e, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := hlb p.1
  have h2 := hlb p.2
  nlinarith


theorem energy_nonneg (ρ τ z : ℂ) (p : Lattice) (hρ : 0 < ρ.im) (hτ : 0 < τ.im) :
    0 ≤ energy ρ τ z p := by
  unfold energy
  positivity

theorem energy_ge (ρ τ z : ℂ) (p : Lattice) (hρ : 0 < ρ.im) (hτ : 0 < τ.im) (R : ℝ)
    (hτR : τ.im ≤ R) :
    ‖period ρ p.1 - z * period ρ p.2‖ ^ 2 / (4 * R * ρ.im) ≤ energy ρ τ z p := by
  unfold energy
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  have := mul_le_mul_of_nonneg_right hτR hρ.le
  nlinarith

theorem norm_term (ρ t : ℂ) (b : ℝ) (p : Lattice) (z : ℂ) (hz : 0 < z.im) :
    ‖term ρ t b p z‖ = ‖t + (b : ℂ)‖ / (4 * Real.pi * z.im) *
      Real.exp (-t.re * energy ρ z (star z) p - b * energy ρ z z p) := by
  unfold term
  rw [norm_mul, norm_div, Complex.norm_exp]
  have h4 : (4 * (Real.pi : ℂ) * (z.im : ℂ)) = ((4 * Real.pi * z.im : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h4, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  congr 2
  simp

theorem phi_bdd (φ : ℂ → ℂ) (hφ : Continuous φ) (R : ℝ) (hR : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R) :
    ∃ M, 0 ≤ M ∧ ∀ z, ‖φ z‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  by_cases h : φ z = 0
  · rw [h, norm_zero]
    exact le_max_right _ _
  · exact (hC z (mem_closedBall_zero_iff.mpr (hR z h))).trans (le_max_left _ _)

theorem int_bound (f : ℂ → ℂ) (φ : ℂ → ℂ) (R C : ℝ) (hC : 0 ≤ C)
    (hf0 : ∀ z, φ z = 0 → f z = 0) (hR : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R)
    (hb : ∀ z, φ z ≠ 0 → ‖f z‖ ≤ C) :
    ‖∫ z, f z‖ ≤ C * volume.real (Metric.closedBall (0 : ℂ) R) := by
  have hg : Integrable ((Metric.closedBall (0 : ℂ) R).indicator (fun _ => C)) := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const measure_closedBall_lt_top.ne
  have hbd : ∀ z, ‖f z‖ ≤ (Metric.closedBall (0 : ℂ) R).indicator (fun _ => C) z := by
    intro z
    by_cases hz : φ z = 0
    · rw [hf0 z hz, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC) z
    · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr (hR z hz))]
      exact hb z hz
  have h := norm_integral_le_of_norm_le hg (ae_of_all _ hbd)
  rw [integral_indicator_const C measurableSet_closedBall, smul_eq_mul] at h
  linarith

theorem Fb_bound (ρ t : ℂ) (φ : ℂ → ℂ) (δ R M : ℝ) (hρ : 0 < ρ.im) (ht : 0 ≤ t.re)
    (hδ : 0 < δ) (hsupp : ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R) (hM : ∀ z, ‖φ z‖ ≤ M)
    (b : ℝ) (hb : 0 ≤ b) (p : Lattice) (z : ℂ) (hz : φ z ≠ 0) :
    ‖term ρ t b p z * φ z‖ ≤ (‖t‖ + b) / (4 * Real.pi * δ) * M *
      Real.exp (-(t.re * ‖period ρ p.1 - star z * period ρ p.2‖ ^ 2 +
        b * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2) / (4 * R * ρ.im)) := by
  obtain ⟨hzδ, hzR⟩ := hsupp z hz
  have hz0 : 0 < z.im := lt_of_lt_of_le hδ hzδ
  have hzR' : z.im ≤ R := (Complex.im_le_norm z).trans hzR
  have hR0 : 0 < R := lt_of_lt_of_le hz0 hzR'
  rw [norm_mul, norm_term ρ t b p z hz0]
  have e1 : ‖t + (b : ℂ)‖ / (4 * Real.pi * z.im) ≤ (‖t‖ + b) / (4 * Real.pi * δ) := by
    apply div_le_div₀ (by positivity)
    · calc ‖t + (b : ℂ)‖ ≤ ‖t‖ + ‖(b : ℂ)‖ := norm_add_le _ _
        _ = ‖t‖ + b := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    · positivity
    · have := Real.pi_pos
      nlinarith
  have e2 : Real.exp (-t.re * energy ρ z (star z) p - b * energy ρ z z p) ≤
      Real.exp (-(t.re * ‖period ρ p.1 - star z * period ρ p.2‖ ^ 2 +
        b * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2) / (4 * R * ρ.im)) := by
    apply Real.exp_le_exp.mpr
    have g1 := energy_ge ρ z (star z) p hρ hz0 R hzR'
    have g2 := energy_ge ρ z z p hρ hz0 R hzR'
    have g1' := mul_le_mul_of_nonneg_left g1 ht
    have g2' := mul_le_mul_of_nonneg_left g2 hb
    have e : -(t.re * ‖period ρ p.1 - star z * period ρ p.2‖ ^ 2 +
        b * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2) / (4 * R * ρ.im) =
        -(t.re * (‖period ρ p.1 - star z * period ρ p.2‖ ^ 2 / (4 * R * ρ.im)) +
        b * (‖period ρ p.1 - z * period ρ p.2‖ ^ 2 / (4 * R * ρ.im))) := by
      field_simp
    rw [e]
    linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z)
  calc ‖t + (b : ℂ)‖ / (4 * Real.pi * z.im) *
        Real.exp (-t.re * energy ρ z (star z) p - b * energy ρ z z p) * ‖φ z‖
      ≤ (‖t‖ + b) / (4 * Real.pi * δ) *
        Real.exp (-(t.re * ‖period ρ p.1 - star z * period ρ p.2‖ ^ 2 +
        b * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2) / (4 * R * ρ.im)) * M := by
        apply mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) (hM z)
          (norm_nonneg _) (by positivity)
    _ = _ := by ring


theorem det_im (ρ : ℂ) (p : Lattice) :
    (period ρ p.1 * star (period ρ p.2)).im = (determinant p : ℝ) * ρ.im := by
  simp [period, determinant, Complex.mul_im, Complex.mul_re]
  ring

theorem center_mul (ρ : ℂ) (p : Lattice) (hB : period ρ p.2 ≠ 0) :
    period ρ p.1 = center ρ p * period ρ p.2 := by
  unfold center
  field_simp

theorem center_im (ρ : ℂ) (p : Lattice) (hB : period ρ p.2 ≠ 0) :
    (center ρ p).im * ‖period ρ p.2‖ ^ 2 = (determinant p : ℝ) * ρ.im := by
  rw [← det_im]
  have hBB : period ρ p.2 * star (period ρ p.2) = ((‖period ρ p.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']
    push_cast
    ring
  have h : center ρ p * ((‖period ρ p.2‖ ^ 2 : ℝ) : ℂ) =
      period ρ p.1 * star (period ρ p.2) := by
    rw [← hBB, center_mul ρ p hB]
    ring
  have := congrArg Complex.im h
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at this
  exact this

theorem B_ne (ρ : ℂ) (hρ : 0 < ρ.im) (p : Lattice) (hdet : determinant p ≠ 0) :
    period ρ p.2 ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [period] at hre him
  rcases him with h1 | h1
  · rw [h1] at hre
    simp at hre
    apply hdet
    unfold determinant
    rw [h1, hre]
    ring
  · linarith

theorem energy_center (ρ : ℂ) (p : Lattice) (hρ : 0 < ρ.im) (hB : period ρ p.2 ≠ 0)
    (hc : 0 < (center ρ p).im) :
    energy ρ (center ρ p) (star (center ρ p)) p = (determinant p : ℝ) := by
  have h1 : period ρ p.1 - star (center ρ p) * period ρ p.2 =
      (2 * (center ρ p).im * Complex.I) * period ρ p.2 := by
    rw [center_mul ρ p hB, ← sub_mul, Complex.star_def, Complex.sub_conj]
    push_cast
    ring
  have h2 : ‖period ρ p.1 - star (center ρ p) * period ρ p.2‖ ^ 2 =
      4 * (center ρ p).im ^ 2 * ‖period ρ p.2‖ ^ 2 := by
    rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    ring
  unfold energy
  rw [h2]
  have := center_im ρ p hB
  field_simp
  linear_combination this

noncomputable def Hu (ρ t : ℂ) (φ : ℂ → ℂ) (p : Lattice) (u : ℝ) (w : ℂ) : ℂ :=
  (((u ^ 2 : ℝ) : ℂ) * t + 1) / (4 * (Real.pi : ℂ) * ((center ρ p + u • w).im : ℂ)) *
    Complex.exp (-t * (energy ρ (center ρ p + u • w) (star (center ρ p + u • w)) p : ℂ) -
      ((‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * (center ρ p + u • w).im * ρ.im) : ℝ) : ℂ)) *
    φ (center ρ p + u • w)

theorem Hu_eq (ρ t : ℂ) (φ : ℂ → ℂ) (p : Lattice) (hB : period ρ p.2 ≠ 0) (b : ℝ)
    (hb : 0 < b) (w : ℂ) :
    (b⁻¹ : ℝ) • (term ρ t b p (center ρ p + (Real.sqrt b)⁻¹ • w) *
      φ (center ρ p + (Real.sqrt b)⁻¹ • w)) = Hu ρ t φ p (Real.sqrt b)⁻¹ w := by
  set s := (Real.sqrt b)⁻¹ with hs
  have hs2 : s ^ 2 = b⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt hb.le]
  set τ := center ρ p + s • w with hτ
  have hA := center_mul ρ p hB
  have hE : b * energy ρ τ τ p = ‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * τ.im * ρ.im) := by
    unfold energy
    have : period ρ p.1 - τ * period ρ p.2 = -((s : ℂ) * w * period ρ p.2) := by
      rw [hτ, hA, Complex.real_smul]
      ring
    rw [this, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, mul_pow, sq_abs, hs2]
    field_simp
  have hexp : ((b : ℂ) * (energy ρ τ τ p : ℂ)) =
      ((‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * τ.im * ρ.im) : ℝ) : ℂ) := by
    rw [← hE]
    push_cast
    ring
  unfold Hu term
  rw [← hτ, hexp, Complex.real_smul, hs2]
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp

theorem int_eq (f : ℂ → ℂ) (c : ℂ) (b : ℝ) (hb : 0 < b) :
    ∫ z, f z = ∫ w, (b⁻¹ : ℝ) • f (c + (Real.sqrt b)⁻¹ • w) := by
  rw [integral_smul, scale f (Real.sqrt b)⁻¹ c]
  have : (((Real.sqrt b)⁻¹) ^ 2)⁻¹ = b := by rw [inv_pow, Real.sq_sqrt hb.le, inv_inv]
  rw [this, abs_of_pos hb, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]

theorem Hu_cont (ρ t : ℂ) (φ : ℂ → ℂ) (p : Lattice) (hφ : Continuous φ) (hρ : 0 < ρ.im)
    (hc : 0 < (center ρ p).im) (w : ℂ) :
    ContinuousAt (fun u : ℝ => Hu ρ t φ p u w) 0 := by
  have hτ : Continuous (fun u : ℝ => center ρ p + u • w) := by fun_prop
  have hi : Continuous (fun u : ℝ => (center ρ p + u • w).im) :=
    Complex.continuous_im.comp hτ
  have hi0 : (center ρ p + (0 : ℝ) • w).im = (center ρ p).im := by simp
  have hE : ContinuousAt
      (fun u : ℝ => energy ρ (center ρ p + u • w) (star (center ρ p + u • w)) p) 0 := by
    unfold energy
    apply ContinuousAt.div₀
    · fun_prop
    · exact ((continuous_const.mul hi).mul continuous_const).continuousAt
    · rw [hi0]
      positivity
  have hW : ContinuousAt (fun u : ℝ => ‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 /
      (4 * (center ρ p + u • w).im * ρ.im)) 0 := by
    apply ContinuousAt.div₀
    · fun_prop
    · exact ((continuous_const.mul hi).mul continuous_const).continuousAt
    · rw [hi0]
      positivity
  unfold Hu
  apply ContinuousAt.mul
  apply ContinuousAt.mul
  · apply ContinuousAt.div₀
    · fun_prop
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp hi)).continuousAt
    · rw [hi0]
      have := Real.pi_pos
      have h2 : (((center ρ p).im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      have h3 : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      exact mul_ne_zero (mul_ne_zero (by norm_num) h3) h2
  · apply Complex.continuous_exp.continuousAt.comp
    exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hE)).sub
      (Complex.continuous_ofReal.continuousAt.comp hW)
  · exact (hφ.comp hτ).continuousAt


theorem center_pos (ρ : ℂ) (hρ : 0 < ρ.im) (p : Lattice) (hdet : 0 < determinant p) :
    0 < (center ρ p).im := by
  have hB := B_ne ρ hρ p hdet.ne'
  have hci := center_im ρ p hB
  have hBpos : 0 < ‖period ρ p.2‖ ^ 2 := by
    have := norm_pos_iff.mpr hB
    positivity
  have h1 : 0 < (determinant p : ℝ) * ρ.im := mul_pos (by exact_mod_cast hdet) hρ
  rw [← hci] at h1
  exact pos_of_mul_pos_left h1 hBpos.le

theorem Hu_bound (ρ t : ℂ) (φ : ℂ → ℂ) (δ R M : ℝ) (hρ : 0 < ρ.im) (ht : 0 ≤ t.re)
    (hδ : 0 < δ) (hsupp : ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R) (hM : ∀ z, ‖φ z‖ ≤ M)
    (hM0 : 0 ≤ M) (p : Lattice) (u : ℝ) (hu : u ^ 2 ≤ 1) (w : ℂ) :
    ‖Hu ρ t φ p u w‖ ≤ (‖t‖ + 1) / (4 * Real.pi * δ) * M *
      Real.exp (-(‖period ρ p.2‖ ^ 2 / (4 * R * ρ.im)) * ‖w - 0‖ ^ 2) := by
  set τ := center ρ p + u • w with hτ
  by_cases hφτ : φ τ = 0
  · have : Hu ρ t φ p u w = 0 := by
      unfold Hu
      rw [← hτ, hφτ, mul_zero]
    rw [this, norm_zero]
    positivity
  obtain ⟨hδτ, hRτ⟩ := hsupp τ hφτ
  have hτ0 : 0 < τ.im := lt_of_lt_of_le hδ hδτ
  have hτR : τ.im ≤ R := (Complex.im_le_norm τ).trans hRτ
  have hR0 : 0 < R := lt_of_lt_of_le hτ0 hτR
  unfold Hu
  rw [← hτ, norm_mul, norm_mul, norm_div, Complex.norm_exp]
  have h4 : ‖(4 * (Real.pi : ℂ) * (τ.im : ℂ))‖ = 4 * Real.pi * τ.im := by
    rw [show (4 * (Real.pi : ℂ) * (τ.im : ℂ)) = ((4 * Real.pi * τ.im : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h4]
  have e1 : ‖((u ^ 2 : ℝ) : ℂ) * t + 1‖ / (4 * Real.pi * τ.im) ≤
      (‖t‖ + 1) / (4 * Real.pi * δ) := by
    apply div_le_div₀ (by positivity)
    · calc ‖((u ^ 2 : ℝ) : ℂ) * t + 1‖ ≤ ‖((u ^ 2 : ℝ) : ℂ) * t‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = u ^ 2 * ‖t‖ + 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u),
            norm_one]
        _ ≤ ‖t‖ + 1 := by nlinarith [norm_nonneg t]
    · positivity
    · nlinarith [Real.pi_pos]
  have e2 : Real.exp ((-t * (energy ρ τ (star τ) p : ℂ) -
      ((‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * τ.im * ρ.im) : ℝ) : ℂ)).re) ≤
      Real.exp (-(‖period ρ p.2‖ ^ 2 / (4 * R * ρ.im)) * ‖w - 0‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hre : (-t * (energy ρ τ (star τ) p : ℂ) -
        ((‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * τ.im * ρ.im) : ℝ) : ℂ)).re =
        -t.re * energy ρ τ (star τ) p -
          ‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * τ.im * ρ.im) := by
      rw [Complex.sub_re, Complex.ofReal_re]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    rw [hre, sub_zero]
    have hE := energy_nonneg ρ τ (star τ) p hρ hτ0
    have g : ‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * R * ρ.im) ≤
        ‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * τ.im * ρ.im) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hτR hρ.le]
    have e : -(‖period ρ p.2‖ ^ 2 / (4 * R * ρ.im)) * ‖w‖ ^ 2 =
        -(‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * R * ρ.im)) := by ring
    rw [e]
    nlinarith [mul_nonneg ht hE]
  have key := mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) (hM τ)
    (norm_nonneg _) (by positivity)
  calc _ ≤ _ := key
    _ = _ := by ring

theorem Hu_meas (ρ t : ℂ) (φ : ℂ → ℂ) (p : Lattice) (hφ : Continuous φ) (u : ℝ) :
    AEStronglyMeasurable (fun w => Hu ρ t φ p u w) := by
  apply Measurable.aestronglyMeasurable
  have hφm := hφ.measurable
  unfold Hu energy
  fun_prop

theorem Hu0_int (ρ t : ℂ) (φ : ℂ → ℂ) (p : Lattice) (hρ : 0 < ρ.im)
    (hdet : 0 < determinant p) :
    ∫ w, Hu ρ t φ p 0 w = atom ρ t φ p := by
  have hB := B_ne ρ hρ p hdet.ne'
  have hci := center_im ρ p hB
  have hBpos : 0 < ‖period ρ p.2‖ ^ 2 := by
    have := norm_pos_iff.mpr hB
    positivity
  have hc := center_pos ρ hρ p hdet
  set β := ‖period ρ p.2‖ ^ 2 / (4 * (center ρ p).im * ρ.im) with hβ
  have hβ0 : 0 < β := by positivity
  have hfun : (fun w => Hu ρ t φ p 0 w) = fun w =>
      (1 / (4 * (Real.pi : ℂ) * ((center ρ p).im : ℂ)) *
        Complex.exp (-t * ((determinant p : ℝ) : ℂ)) * φ (center ρ p)) *
        ((Real.exp (-β * ‖w - 0‖ ^ 2) : ℝ) : ℂ) := by
    funext w
    unfold Hu
    have h0 : center ρ p + (0 : ℝ) • w = center ρ p := by simp
    rw [h0, energy_center ρ p hρ hB hc]
    rw [show ((0 : ℝ) ^ 2) = 0 by norm_num, Complex.ofReal_zero, zero_mul, zero_add]
    have hx : ‖w‖ ^ 2 * ‖period ρ p.2‖ ^ 2 / (4 * (center ρ p).im * ρ.im) =
        β * ‖w - 0‖ ^ 2 := by
      rw [sub_zero, hβ]
      ring
    rw [hx]
    have hsplit : Complex.exp (-t * ((determinant p : ℝ) : ℂ) - ((β * ‖w - 0‖ ^ 2 : ℝ) : ℂ)) =
        Complex.exp (-t * ((determinant p : ℝ) : ℂ)) *
          ((Real.exp (-β * ‖w - 0‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsplit]
    ring
  rw [hfun, integral_const_mul, integral_complex_ofReal, gauss_C β hβ0 0]
  unfold atom
  rw [if_pos hdet]
  have k1 : 1 / (4 * Real.pi * (center ρ p).im) * (Real.pi / β) =
      ρ.im / ‖period ρ p.2‖ ^ 2 := by
    rw [hβ]
    field_simp
  have k2 : ρ.im / ‖period ρ p.2‖ ^ 2 = (center ρ p).im / (determinant p : ℝ) := by
    have hd : (0 : ℝ) < (determinant p : ℝ) := by exact_mod_cast hdet
    rw [div_eq_div_iff hBpos.ne' hd.ne']
    linarith [hci]
  have key' : (1 / (4 * (Real.pi : ℂ) * ((center ρ p).im : ℂ))) * ((Real.pi / β : ℝ) : ℂ) =
      ((center ρ p).im : ℂ) / (determinant p : ℂ) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) (k1.trans k2)
    push_cast at this ⊢
    exact this
  calc (1 / (4 * (Real.pi : ℂ) * ((center ρ p).im : ℂ)) *
        Complex.exp (-t * ((determinant p : ℝ) : ℂ)) * φ (center ρ p)) *
        ((Real.pi / β : ℝ) : ℂ)
      = ((1 / (4 * (Real.pi : ℂ) * ((center ρ p).im : ℂ))) * ((Real.pi / β : ℝ) : ℂ)) *
        Complex.exp (-t * ((determinant p : ℝ) : ℂ)) * φ (center ρ p) := by ring
    _ = _ := by
      rw [key']
      push_cast
      ring

theorem P_lim (ρ t : ℂ) (φ : ℂ → ℂ) (δ R M : ℝ) (hρ : 0 < ρ.im) (ht : 0 ≤ t.re)
    (hφ : Continuous φ) (hδ : 0 < δ) (hR : 0 < R)
    (hsupp : ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R) (hM : ∀ z, ‖φ z‖ ≤ M) (hM0 : 0 ≤ M)
    (p : Lattice) (hdet : 0 < determinant p) :
    Tendsto (fun b : ℝ => ∫ z, term ρ t b p z * φ z) atTop (𝓝 (atom ρ t φ p)) := by
  have hB := B_ne ρ hρ p hdet.ne'
  have hc := center_pos ρ hρ p hdet
  rw [← Hu0_int ρ t φ p hρ hdet]
  have heq : (fun b : ℝ => ∫ w, Hu ρ t φ p (Real.sqrt b)⁻¹ w) =ᶠ[atTop]
      (fun b : ℝ => ∫ z, term ρ t b p z * φ z) := by
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [int_eq (fun z => term ρ t b p z * φ z) (center ρ p) b hb]
    congr 1
    funext w
    exact (Hu_eq ρ t φ p hB b hb w).symm
  refine Tendsto.congr' heq ?_
  have hβ : 0 < ‖period ρ p.2‖ ^ 2 / (4 * R * ρ.im) := by
    have := norm_pos_iff.mpr hB
    positivity
  apply tendsto_integral_filter_of_dominated_convergence
    (fun w => (‖t‖ + 1) / (4 * Real.pi * δ) * M *
      Real.exp (-(‖period ρ p.2‖ ^ 2 / (4 * R * ρ.im)) * ‖w - 0‖ ^ 2))
  · exact Eventually.of_forall (fun b => Hu_meas ρ t φ p hφ _)
  · filter_upwards [eventually_ge_atTop 1] with b hb
    refine ae_of_all _ (fun w => Hu_bound ρ t φ δ R M hρ ht hδ hsupp hM hM0 p _ ?_ w)
    rw [inv_pow, Real.sq_sqrt (by linarith)]
    exact inv_le_one_of_one_le₀ hb
  · exact (gauss_int _ hβ 0).const_mul _
  · refine ae_of_all _ (fun w => ?_)
    exact (Hu_cont ρ t φ p hφ hρ hc w).tendsto.comp
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)


theorem tend0 (c a : ℝ) (ha : 0 < a) :
    Tendsto (fun b : ℝ => (c + b) * Real.exp (-(a * b))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => Real.exp (-(a * b))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun b : ℝ => (a * b) ^ 1 * Real.exp (-(a * b))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop ha)
  have h3 := (h1.const_mul c).add (h2.const_mul a⁻¹)
  rw [mul_zero, mul_zero, add_zero] at h3
  refine h3.congr (fun b => ?_)
  show c * Real.exp (-(a * b)) + a⁻¹ * ((a * b) ^ 1 * Real.exp (-(a * b))) =
    (c + b) * Real.exp (-(a * b))
  field_simp

theorem lin_exp (c a b : ℝ) (hc : 0 ≤ c) (ha : 0 < a) (hb : 2 ≤ b) :
    (c + b) * Real.exp (-((b - 1) * a)) ≤ c + 2 / a := by
  set e := Real.exp (-((b - 1) * a)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hx : 0 ≤ (b - 1) * a := mul_nonneg (by linarith) ha.le
  have he1 : e ≤ 1 := by
    rw [he, Real.exp_le_one_iff]
    linarith
  have h1 : 1 + (b - 1) * a ≤ Real.exp ((b - 1) * a) := by
    linarith [Real.add_one_le_exp ((b - 1) * a)]
  have h2 : e * Real.exp ((b - 1) * a) = 1 := by
    rw [he, ← Real.exp_add]
    simp
  have h3 : e * (1 + (b - 1) * a) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h1 he0.le
    linarith
  have h4 : b * e ≤ 2 / a := by
    rw [le_div_iff₀ ha]
    nlinarith
  have h5 : c * e ≤ c := by nlinarith
  nlinarith

theorem Y_lb (ρ : ℂ) (hρ : 0 < ρ.im) (δ : ℝ) (hδ : 0 < δ) (κ : ℝ) (hκ : 0 < κ)
    (hlb : ∀ q : ℤ × ℤ, κ * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ ‖period ρ q‖ ^ 2)
    (p : Lattice) (hp : p ≠ 0) (hdet : determinant p ≤ 0) (z : ℂ) (hz : δ ≤ z.im) :
    κ * min 1 (δ ^ 2) ≤ ‖period ρ p.1 - z * period ρ p.2‖ ^ 2 := by
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := by
      intro h1
      exact hp (Prod.ext h1 h2)
    have hB0 : period ρ p.2 = 0 := by
      rw [h2]
      simp [period]
    rw [hB0, mul_zero, sub_zero]
    have := lattice_one ρ κ hκ hlb p.1 h1
    have : κ * min 1 (δ ^ 2) ≤ κ := by
      have := min_le_left 1 (δ ^ 2)
      nlinarith
    linarith
  · have hB2 := lattice_one ρ κ hκ hlb p.2 h2
    have hB : period ρ p.2 ≠ 0 := by
      intro h
      rw [h, norm_zero] at hB2
      nlinarith
    have hci := center_im ρ p hB
    have hBp : 0 < ‖period ρ p.2‖ ^ 2 := by
      have := norm_pos_iff.mpr hB
      positivity
    have hcneg : (center ρ p).im ≤ 0 := by
      have h0 : (determinant p : ℝ) * ρ.im ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hdet) hρ.le
      rw [← hci] at h0
      by_contra hc
      push Not at hc
      nlinarith
    have hA := center_mul ρ p hB
    have e : period ρ p.1 - z * period ρ p.2 = (center ρ p - z) * period ρ p.2 := by
      rw [hA]
      ring
    rw [e, norm_mul, mul_pow]
    have hd : δ ≤ ‖center ρ p - z‖ := by
      have h1 : |(center ρ p - z).im| ≤ ‖center ρ p - z‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im] at h1
      have h2 : δ ≤ |(center ρ p).im - z.im| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      linarith
    have hd2 : δ ^ 2 ≤ ‖center ρ p - z‖ ^ 2 := pow_le_pow_left₀ hδ.le hd 2
    have h3 : κ * min 1 (δ ^ 2) ≤ κ * δ ^ 2 := mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le
    nlinarith [mul_le_mul hd2 hB2 hκ.le (sq_nonneg _)]

theorem Z_lim (ρ t : ℂ) (φ : ℂ → ℂ) (δ R M : ℝ) (hρ : 0 < ρ.im) (ht : 0 ≤ t.re)
    (hδ : 0 < δ) (hR : 0 < R)
    (hsupp : ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R) (hM : ∀ z, ‖φ z‖ ≤ M) (hM0 : 0 ≤ M)
    (κ : ℝ) (hκ : 0 < κ)
    (hlb : ∀ q : ℤ × ℤ, κ * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ ‖period ρ q‖ ^ 2)
    (p : Lattice) (hp : p ≠ 0) (hdet : determinant p ≤ 0) :
    Tendsto (fun b : ℝ => ∫ z, term ρ t b p z * φ z) atTop (𝓝 0) := by
  set γ := κ * min 1 (δ ^ 2) with hγdef
  have hγ : 0 < γ := mul_pos hκ (lt_min one_pos (pow_pos hδ 2))
  set a := γ / (4 * R * ρ.im) with hadef
  have ha : 0 < a := by positivity
  set V := volume.real (Metric.closedBall (0 : ℂ) R) with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  have hlim := (tend0 ‖t‖ a ha).const_mul (M / (4 * Real.pi * δ) * V)
  rw [mul_zero] at hlim
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop 0] with b hb
  have hbd : ∀ z, φ z ≠ 0 → ‖term ρ t b p z * φ z‖ ≤
      (‖t‖ + b) / (4 * Real.pi * δ) * M * Real.exp (-(a * b)) := by
    intro z hz
    refine (Fb_bound ρ t φ δ R M hρ ht hδ hsupp hM b hb p z hz).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hY := Y_lb ρ hρ δ hδ κ hκ hlb p hp hdet z (hsupp z hz).1
    have hX : 0 ≤ t.re * ‖period ρ p.1 - star z * period ρ p.2‖ ^ 2 := by positivity
    have h1 : γ * b ≤ t.re * ‖period ρ p.1 - star z * period ρ p.2‖ ^ 2 +
        b * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hY hb]
    rw [show -(a * b) = -(γ * b) / (4 * R * ρ.im) by rw [hadef]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have key := int_bound (fun z => term ρ t b p z * φ z) φ R
    ((‖t‖ + b) / (4 * Real.pi * δ) * M * Real.exp (-(a * b))) (by positivity)
    (fun z hz => by simp [hz]) (fun z hz => (hsupp z hz).2) hbd
  calc _ ≤ _ := key
    _ = _ := by ring

theorem b_bound (ρ t : ℂ) (φ : ℂ → ℂ) (δ R M : ℝ) (hρ : 0 < ρ.im) (ht : 0 ≤ t.re)
    (hδ : 0 < δ) (hR : 0 < R)
    (hsupp : ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R) (hM : ∀ z, ‖φ z‖ ≤ M) (hM0 : 0 ≤ M)
    (κ₂ : ℝ) (_hκ₂ : 0 < κ₂)
    (hq : ∀ (A B z : ℂ), δ ≤ z.im → ‖z‖ ≤ R →
      κ₂ * (‖A‖ ^ 2 + ‖B‖ ^ 2) ≤ ‖A - z * B‖ ^ 2 + ‖A - star z * B‖ ^ 2)
    (b : ℝ) (hb : 0 ≤ b) (p : Lattice) :
    ‖∫ z, term ρ t b p z * φ z‖ ≤
      (‖t‖ + b) / (4 * Real.pi * δ) * M * volume.real (Metric.closedBall (0 : ℂ) R) *
      Real.exp (-(min t.re b * κ₂ / (4 * R * ρ.im)) *
        (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)) := by
  have hbd : ∀ z, φ z ≠ 0 → ‖term ρ t b p z * φ z‖ ≤
      (‖t‖ + b) / (4 * Real.pi * δ) * M * Real.exp (-(min t.re b * κ₂ / (4 * R * ρ.im)) *
        (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)) := by
    intro z hz
    refine (Fb_bound ρ t φ δ R M hρ ht hδ hsupp hM b hb p z hz).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hQ := hq (period ρ p.1) (period ρ p.2) z (hsupp z hz).1 (hsupp z hz).2
    have hm1 : min t.re b ≤ t.re := min_le_left _ _
    have hm2 : min t.re b ≤ b := min_le_right _ _
    have hm0 : 0 ≤ min t.re b := le_min ht hb
    have hX := sq_nonneg ‖period ρ p.1 - star z * period ρ p.2‖
    have hY := sq_nonneg ‖period ρ p.1 - z * period ρ p.2‖
    have h1 : min t.re b * κ₂ * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2) ≤
        t.re * ‖period ρ p.1 - star z * period ρ p.2‖ ^ 2 +
        b * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hQ hm0, mul_le_mul_of_nonneg_right hm1 hX,
        mul_le_mul_of_nonneg_right hm2 hY]
    rw [show -(min t.re b * κ₂ / (4 * R * ρ.im)) * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)
        = -(min t.re b * κ₂ * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)) / (4 * R * ρ.im) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have key := int_bound (fun z => term ρ t b p z * φ z) φ R _ (by positivity)
    (fun z hz => by simp [hz]) (fun z hz => (hsupp z hz).2) hbd
  calc _ ≤ _ := key
    _ = _ := by ring


theorem conj_sq (ρ : ℂ) (p : Lattice) (hB : period ρ p.2 ≠ 0) (hc : 0 < (center ρ p).im) :
    ‖period ρ p.1 - star (center ρ p) * period ρ p.2‖ ^ 2 =
      4 * (center ρ p).im ^ 2 * ‖period ρ p.2‖ ^ 2 := by
  have h1 : period ρ p.1 - star (center ρ p) * period ρ p.2 =
      (2 * (center ρ p).im * Complex.I) * period ρ p.2 := by
    rw [center_mul ρ p hB, ← sub_mul, Complex.star_def, Complex.sub_conj]
    push_cast
    ring
  rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  ring

theorem atom_bound (ρ t : ℂ) (φ : ℂ → ℂ) (δ R M : ℝ) (hρ : 0 < ρ.im) (ht : 0 ≤ t.re)
    (hR : 0 < R) (hsupp : ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R) (hM : ∀ z, ‖φ z‖ ≤ M)
    (hM0 : 0 ≤ M) (κ : ℝ) (hκ : 0 < κ)
    (hlb : ∀ q : ℤ × ℤ, κ * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ ‖period ρ q‖ ^ 2)
    (κ₂ : ℝ)
    (hq : ∀ (A B z : ℂ), δ ≤ z.im → ‖z‖ ≤ R →
      κ₂ * (‖A‖ ^ 2 + ‖B‖ ^ 2) ≤ ‖A - z * B‖ ^ 2 + ‖A - star z * B‖ ^ 2)
    (p : Lattice) :
    ‖atom ρ t φ p‖ ≤ ρ.im / κ * M * Real.exp (-(t.re * κ₂ / (4 * R * ρ.im)) *
      (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)) := by
  unfold atom
  split_ifs with hdet
  swap
  · rw [norm_zero]
    positivity
  have hB := B_ne ρ hρ p hdet.ne'
  have hc := center_pos ρ hρ p hdet
  have hci := center_im ρ p hB
  by_cases hφc : φ (center ρ p) = 0
  · rw [hφc, mul_zero, norm_zero]
    positivity
  obtain ⟨hcδ, hcR⟩ := hsupp _ hφc
  have hcR' : (center ρ p).im ≤ R := (Complex.im_le_norm _).trans hcR
  have hd : (0 : ℝ) < determinant p := by exact_mod_cast hdet
  have hp2 : p.2 ≠ 0 := by
    intro h
    apply hB
    rw [h]
    simp [period]
  have hB2 := lattice_one ρ κ hκ hlb p.2 hp2
  have hBp : 0 < ‖period ρ p.2‖ ^ 2 := lt_of_lt_of_le hκ hB2
  have e : (determinant p : ℂ) = (((determinant p : ℤ) : ℝ) : ℂ) :=
    (Complex.ofReal_intCast (determinant p)).symm
  rw [e, norm_mul, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_cexp_neg,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos hd]
  have k1 : (center ρ p).im / (determinant p : ℝ) = ρ.im / ‖period ρ p.2‖ ^ 2 := by
    rw [div_eq_div_iff hd.ne' hBp.ne']
    linarith [hci]
  have k2 : ρ.im / ‖period ρ p.2‖ ^ 2 ≤ ρ.im / κ := div_le_div_of_nonneg_left hρ.le hκ hB2
  have hQ := hq (period ρ p.1) (period ρ p.2) (center ρ p) hcδ hcR
  have h0 : period ρ p.1 - center ρ p * period ρ p.2 = 0 := sub_eq_zero.mpr (center_mul ρ p hB)
  rw [h0, norm_zero, conj_sq ρ p hB hc] at hQ
  have hdetS : κ₂ * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2) / (4 * R * ρ.im) ≤
      (determinant p : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have e4 : 4 * (center ρ p).im ^ 2 * ‖period ρ p.2‖ ^ 2 =
        4 * (center ρ p).im * ((determinant p : ℝ) * ρ.im) := by
      rw [← hci]
      ring
    nlinarith [mul_le_mul_of_nonneg_right hcR' (le_of_lt (mul_pos hd hρ))]
  have hexp : Real.exp (-t.re * (determinant p : ℝ)) ≤ Real.exp (-(t.re * κ₂ / (4 * R * ρ.im)) *
      (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hdetS ht
    rw [show -(t.re * κ₂ / (4 * R * ρ.im)) * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2) =
      -(t.re * (κ₂ * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2) / (4 * R * ρ.im))) by ring]
    linarith
  rw [k1]
  have key := mul_le_mul (mul_le_mul k2 hexp (by positivity) (by positivity)) (hM (center ρ p))
    (norm_nonneg _) (by positivity)
  calc _ ≤ _ := key
    _ = _ := by ring

theorem c_bound (ρ t : ℂ) (φ : ℂ → ℂ) (δ R M : ℝ) (hρ : 0 < ρ.im) (ht : 0 < t.re)
    (hδ : 0 < δ) (hR : 0 < R)
    (hsupp : ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R) (hM : ∀ z, ‖φ z‖ ≤ M) (hM0 : 0 ≤ M)
    (κ : ℝ) (hκ : 0 < κ)
    (hlb : ∀ q : ℤ × ℤ, κ * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2) ≤ ‖period ρ q‖ ^ 2)
    (κ₂ : ℝ)
    (hq : ∀ (A B z : ℂ), δ ≤ z.im → ‖z‖ ≤ R →
      κ₂ * (‖A‖ ^ 2 + ‖B‖ ^ 2) ≤ ‖A - z * B‖ ^ 2 + ‖A - star z * B‖ ^ 2)
    (b : ℝ) (hb : 2 ≤ b) (p : Lattice) (hp : p ≠ 0) :
    ‖∫ z, term ρ t b p z * φ z‖ ≤
      ((‖t‖ + 2) * M * R * ρ.im / (δ * κ) +
        (‖t‖ + 2 / (κ / (4 * R * ρ.im))) / (4 * Real.pi * δ) * M *
          volume.real (Metric.closedBall (0 : ℂ) R)) *
      Real.exp (-(min t.re 1 * κ₂ / (4 * R * ρ.im)) *
        (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)) := by
  have hsplit : ∀ z, φ z ≠ 0 → ‖term ρ t b p z * φ z‖ ≤
      (‖t‖ + b) / (4 * Real.pi * δ) * M *
        (Real.exp (-(min t.re 1 * κ₂ / (4 * R * ρ.im)) *
          (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)) *
        Real.exp (-((b - 1) / (4 * R * ρ.im)) * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2)) := by
    intro z hz
    refine (Fb_bound ρ t φ δ R M hρ ht.le hδ hsupp hM b (by linarith) p z hz).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hQ := hq (period ρ p.1) (period ρ p.2) z (hsupp z hz).1 (hsupp z hz).2
    have hm1 : min t.re 1 ≤ t.re := min_le_left _ _
    have hm2 : min t.re 1 ≤ 1 := min_le_right _ _
    have hm0 : 0 ≤ min t.re 1 := le_min ht.le zero_le_one
    have hX := sq_nonneg ‖period ρ p.1 - star z * period ρ p.2‖
    have hY := sq_nonneg ‖period ρ p.1 - z * period ρ p.2‖
    have h1 : min t.re 1 * κ₂ * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2) +
        (b - 1) * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2 ≤
        t.re * ‖period ρ p.1 - star z * period ρ p.2‖ ^ 2 +
        b * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hQ hm0, mul_le_mul_of_nonneg_right hm1 hX,
        mul_le_mul_of_nonneg_right hm2 hY]
    rw [show -(min t.re 1 * κ₂ / (4 * R * ρ.im)) * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2) +
        -((b - 1) / (4 * R * ρ.im)) * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2 =
        -(min t.re 1 * κ₂ * (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2) +
        (b - 1) * ‖period ρ p.1 - z * period ρ p.2‖ ^ 2) / (4 * R * ρ.im) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  set ES := Real.exp (-(min t.re 1 * κ₂ / (4 * R * ρ.im)) *
    (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)) with hES
  set V := volume.real (Metric.closedBall (0 : ℂ) R) with hV
  set a0 := κ / (4 * R * ρ.im) with ha0
  have ha0p : 0 < a0 := by positivity
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hES0 : 0 < ES := Real.exp_pos _
  have hC1 : 0 ≤ (‖t‖ + 2) * M * R * ρ.im / (δ * κ) := by positivity
  have hC2 : 0 ≤ (‖t‖ + 2 / a0) / (4 * Real.pi * δ) * M * V := by positivity
  by_cases h2 : p.2 = 0
  · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
    have hB0 : period ρ p.2 = 0 := by
      rw [h2]
      simp [period]
    have hA2 := lattice_one ρ κ hκ hlb p.1 h1
    have hbd : ∀ z, φ z ≠ 0 → ‖term ρ t b p z * φ z‖ ≤
        (‖t‖ + 2 / a0) / (4 * Real.pi * δ) * M * ES := by
      intro z hz
      refine (hsplit z hz).trans ?_
      rw [hB0, mul_zero, sub_zero]
      have hexp : Real.exp (-((b - 1) / (4 * R * ρ.im)) * ‖period ρ p.1‖ ^ 2) ≤
          Real.exp (-((b - 1) * a0)) := by
        apply Real.exp_le_exp.mpr
        rw [ha0]
        have : (b - 1) * κ ≤ (b - 1) * ‖period ρ p.1‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hA2 (by linarith)
        rw [show -((b - 1) / (4 * R * ρ.im)) * ‖period ρ p.1‖ ^ 2 =
            -((b - 1) * ‖period ρ p.1‖ ^ 2) / (4 * R * ρ.im) by ring,
          show -((b - 1) * (κ / (4 * R * ρ.im))) = -((b - 1) * κ) / (4 * R * ρ.im) by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hle := lin_exp ‖t‖ a0 b (norm_nonneg _) ha0p hb
      calc (‖t‖ + b) / (4 * Real.pi * δ) * M *
            (ES * Real.exp (-((b - 1) / (4 * R * ρ.im)) * ‖period ρ p.1‖ ^ 2))
          ≤ (‖t‖ + b) / (4 * Real.pi * δ) * M * (ES * Real.exp (-((b - 1) * a0))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hES0.le) (by positivity)
        _ = ((‖t‖ + b) * Real.exp (-((b - 1) * a0))) / (4 * Real.pi * δ) * M * ES := by ring
        _ ≤ (‖t‖ + 2 / a0) / (4 * Real.pi * δ) * M * ES :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hle (by positivity)) hM0) hES0.le
    have key := int_bound (fun z => term ρ t b p z * φ z) φ R _ (by positivity)
      (fun z hz => by simp [hz]) (fun z hz => (hsupp z hz).2) hbd
    calc _ ≤ _ := key
      _ = ((‖t‖ + 2 / a0) / (4 * Real.pi * δ) * M * V) * ES := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hES0.le
  · have hB2 := lattice_one ρ κ hκ hlb p.2 h2
    have hB : period ρ p.2 ≠ 0 := by
      intro h
      rw [h, norm_zero] at hB2
      nlinarith
    have hA := center_mul ρ p hB
    have hBp : 0 < ‖period ρ p.2‖ ^ 2 := lt_of_lt_of_le hκ hB2
    set β := (b - 1) * ‖period ρ p.2‖ ^ 2 / (4 * R * ρ.im) with hβ
    have hβ0 : 0 < β := by
      have : 0 < b - 1 := by linarith
      positivity
    set K := (‖t‖ + b) / (4 * Real.pi * δ) * M * ES with hK
    have hbd : ∀ z, ‖term ρ t b p z * φ z‖ ≤ K * Real.exp (-β * ‖z - center ρ p‖ ^ 2) := by
      intro z
      by_cases hz : φ z = 0
      · rw [hz, mul_zero, norm_zero]
        have : 0 ≤ K := by positivity
        positivity
      refine (hsplit z hz).trans (le_of_eq ?_)
      have e : period ρ p.1 - z * period ρ p.2 = -((z - center ρ p) * period ρ p.2) := by
        rw [hA]
        ring
      rw [e, norm_neg, norm_mul, mul_pow, hK, hβ]
      ring_nf
    have hg : Integrable (fun z : ℂ => K * Real.exp (-β * ‖z - center ρ p‖ ^ 2)) :=
      (gauss_int β hβ0 _).const_mul K
    have key := norm_integral_le_of_norm_le hg (ae_of_all _ hbd)
    rw [integral_const_mul, gauss_C β hβ0] at key
    refine key.trans ?_
    have hfrac : (‖t‖ + b) / (b - 1) ≤ ‖t‖ + 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg t]
    have e2 : K * (Real.pi / β) =
        ((‖t‖ + b) / (b - 1)) * (M * R * ρ.im / (δ * ‖period ρ p.2‖ ^ 2)) * ES := by
      rw [hK, hβ]
      have : b - 1 ≠ 0 := by linarith
      field_simp
      try ring
    rw [e2]
    have e3 : M * R * ρ.im / (δ * ‖period ρ p.2‖ ^ 2) ≤ M * R * ρ.im / (δ * κ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hB2 hδ.le
    calc (‖t‖ + b) / (b - 1) * (M * R * ρ.im / (δ * ‖period ρ p.2‖ ^ 2)) * ES
        ≤ (‖t‖ + 2) * (M * R * ρ.im / (δ * κ)) * ES :=
          mul_le_mul_of_nonneg_right (mul_le_mul hfrac e3 (by positivity) (by positivity))
            hES0.le
      _ = ((‖t‖ + 2) * M * R * ρ.im / (δ * κ)) * ES := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hES0.le


theorem part2 (ρ t : ℂ) (hρ : 0 < ρ.im) (ht : 0 < t.re) (φ : ℂ → ℂ) (δ R0 : ℝ)
    (hφ : Continuous φ) (hδ : 0 < δ) (hsupp0 : ∀ z : ℂ, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R0) :
    Summable (atom ρ t φ) ∧
    (∀ b : ℝ, 0 < b → Summable (fun p : Lattice =>
      if p = 0 then 0 else ∫ z : ℂ, term ρ t b p z * φ z)) ∧
    Tendsto (fun b : ℝ => ∑' p : Lattice,
      if p = 0 then 0 else ∫ z : ℂ, term ρ t b p z * φ z)
      atTop (𝓝 (∑' p : Lattice, atom ρ t φ p)) := by
  set R := max R0 δ with hRdef
  have hsupp : ∀ z, φ z ≠ 0 → δ ≤ z.im ∧ ‖z‖ ≤ R := fun z hz =>
    ⟨(hsupp0 z hz).1, (hsupp0 z hz).2.trans (le_max_left _ _)⟩
  have hR : 0 < R := lt_of_lt_of_le hδ (le_max_right _ _)
  obtain ⟨M, hM0, hM⟩ := phi_bdd φ hφ R (fun z hz => (hsupp z hz).2)
  obtain ⟨κ₂, hκ₂, hq⟩ := quad_lb δ R hδ
  obtain ⟨κ, hκ, hlb⟩ := lattice_lb ρ hρ
  refine ⟨?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded ((sum_lattice ρ hρ (t.re * κ₂ / (4 * R * ρ.im))
      (by positivity)).mul_left (ρ.im / κ * M)) (fun p => ?_)
    exact atom_bound ρ t φ δ R M hρ ht.le hR hsupp hM hM0 κ hκ hlb κ₂ hq p
  · intro b hb
    have hmb : 0 < min t.re b := lt_min ht hb
    refine Summable.of_norm_bounded ((sum_lattice ρ hρ (min t.re b * κ₂ / (4 * R * ρ.im))
      (by positivity)).mul_left ((‖t‖ + b) / (4 * Real.pi * δ) * M *
        volume.real (Metric.closedBall (0 : ℂ) R))) (fun p => ?_)
    split_ifs
    · rw [norm_zero]
      have : 0 ≤ volume.real (Metric.closedBall (0 : ℂ) R) := measureReal_nonneg
      positivity
    · exact b_bound ρ t φ δ R M hρ ht.le hδ hR hsupp hM hM0 κ₂ hκ₂ hq b hb.le p
  · have hm1 : 0 < min t.re 1 := lt_min ht one_pos
    have hV : 0 ≤ volume.real (Metric.closedBall (0 : ℂ) R) := measureReal_nonneg
    have hC0 : 0 ≤ (‖t‖ + 2) * M * R * ρ.im / (δ * κ) +
        (‖t‖ + 2 / (κ / (4 * R * ρ.im))) / (4 * Real.pi * δ) * M *
          volume.real (Metric.closedBall (0 : ℂ) R) := by positivity
    apply tendsto_tsum_of_dominated_convergence
      (bound := fun p : Lattice => ((‖t‖ + 2) * M * R * ρ.im / (δ * κ) +
        (‖t‖ + 2 / (κ / (4 * R * ρ.im))) / (4 * Real.pi * δ) * M *
          volume.real (Metric.closedBall (0 : ℂ) R)) *
      Real.exp (-(min t.re 1 * κ₂ / (4 * R * ρ.im)) *
        (‖period ρ p.1‖ ^ 2 + ‖period ρ p.2‖ ^ 2)))
    · exact (sum_lattice ρ hρ _ (by positivity)).mul_left _
    · intro p
      by_cases hp : p = 0
      · subst hp
        have h0 : atom ρ t φ 0 = 0 := by
          unfold atom
          simp [determinant]
        rw [h0]
        refine tendsto_const_nhds.congr (fun b => ?_)
        simp
      · simp only [hp, if_false]
        by_cases hdet : 0 < determinant p
        · exact P_lim ρ t φ δ R M hρ ht.le hφ hδ hR hsupp hM hM0 p hdet
        · have h0 : atom ρ t φ p = 0 := by
            unfold atom
            rw [if_neg hdet]
          rw [h0]
          exact Z_lim ρ t φ δ R M hρ ht.le hδ hR hsupp hM hM0 κ hκ hlb p hp (not_lt.mp hdet)
    · filter_upwards [eventually_ge_atTop 2] with b hb p
      split_ifs with hp
      · rw [norm_zero]
        positivity
      · exact c_bound ρ t φ δ R M hρ ht hδ hR hsupp hM hM0 κ hκ hlb κ₂ hq b hb p hp

theorem result : type_of% @OMA.S_mo_380973.main := by
  refine ⟨fun ρ τ t b _ _ => ?_, fun ρ t hρ ht φ δ R hφ hδ hsupp =>
    part2 ρ t hρ ht φ δ R hφ hδ hsupp⟩
  unfold term energy
  simp [period]

end OMA.W3004.H380973

theorem OMA.solution : type_of% @OMA.S_mo_380973.main := OMA.W3004.H380973.result
