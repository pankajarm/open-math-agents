import OMAStatements.S_mo_433288
import Mathlib

namespace OMA.W259

theorem lim_nonneg (g : ℝ → ℝ) (hg : Continuous g) (h : ∀ t : ℝ, 0 < t → 0 ≤ g t) : 0 ≤ g 0 := by
  have ht : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (g 0)) :=
    (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun t htt => h t htt)

theorem poly_coeffs (A1 A2 A3 A4 : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t * A1 + t ^ 2 * A2 + t ^ 3 * A3 + t ^ 4 * A4) : A1 = 0 ∧ 0 ≤ A2 := by
  have h1 : 0 ≤ A1 := by
    have := lim_nonneg (fun t => A1 + t * A2 + t ^ 2 * A3 + t ^ 3 * A4) (by fun_prop)
      (fun t ht => by
        have h' := h t
        by_contra hc
        push Not at hc
        nlinarith [mul_neg_of_pos_of_neg ht hc])
    simpa using this
  have h2 : A1 ≤ 0 := by
    have := lim_nonneg (fun t => -(A1 - t * A2 + t ^ 2 * A3 - t ^ 3 * A4)) (by fun_prop)
      (fun t ht => by
        have h' := h (-t)
        by_contra hc
        push Not at hc
        nlinarith [mul_neg_of_pos_of_neg ht hc])
    simpa using this
  have hA1 : A1 = 0 := le_antisymm h2 h1
  refine ⟨hA1, ?_⟩
  have := lim_nonneg (fun t => A2 + t * A3 + t ^ 2 * A4) (by fun_prop)
    (fun t ht => by
      have h' := h t
      rw [hA1] at h'
      by_contra hc
      push Not at hc
      nlinarith [mul_neg_of_pos_of_neg (pow_pos ht 2) hc])
  simpa using this

theorem core (p α c : ℂ) (β N : ℝ) (hI : (starRingEnd ℂ p * α).im = 0)
    (h : ∀ t : ℝ, ‖p‖ ^ 2 * (1 + 2 * t * β + t ^ 2 * N) ^ 2
      ≤ ‖p + (t : ℂ) * α + (t : ℂ) ^ 2 * c‖ ^ 2) :
    ‖p‖ ^ 2 * N ≤ (starRingEnd ℂ p * c).re := by
  have hp : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hI
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [hp]
  set m2 := p.re ^ 2 + p.im ^ 2 with hm2
  have hpoly : ∀ t : ℝ, 0 ≤ t * (2 * (p.re * α.re + p.im * α.im) - 4 * m2 * β)
      + t ^ 2 * ((α.re ^ 2 + α.im ^ 2) + 2 * (p.re * c.re + p.im * c.im) - 4 * m2 * β ^ 2
        - 2 * m2 * N)
      + t ^ 3 * (2 * (α.re * c.re + α.im * c.im) - 4 * m2 * β * N)
      + t ^ 4 * ((c.re ^ 2 + c.im ^ 2) - m2 * N ^ 2) := by
    intro t
    have h' := h t
    rw [hp, Complex.sq_norm, Complex.normSq_apply] at h'
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, pow_two] at h'
    nlinarith [h']
  obtain ⟨hA1, hA2⟩ := poly_coeffs _ _ _ _ hpoly
  have hid : m2 * (α.re ^ 2 + α.im ^ 2) = (p.re * α.re + p.im * α.im) ^ 2
      + (p.re * α.im + -p.im * α.re) ^ 2 := by rw [hm2]; ring
  have hm0 : 0 ≤ m2 := by positivity
  rcases hm0.lt_or_eq with hm | hm
  · have e : p.re * α.re + p.im * α.im = 2 * m2 * β := by linarith
    rw [hI, e] at hid
    have : 0 ≤ m2 * (2 * (p.re * c.re + p.im * c.im) - 2 * m2 * N) := by nlinarith
    have := (mul_nonneg_iff_of_pos_left hm).1 this
    nlinarith
  · have hpr : p.re = 0 := by nlinarith
    have hpi : p.im = 0 := by nlinarith
    rw [← hm, hpr, hpi]; simp

end OMA.W259

open OMA.W259 in
theorem OMA.solution : type_of% @OMA.S_mo_433288.main := by
  intro n _ _ _ A
  let L := Matrix.toEuclideanLin A
  let Q := OMA.S_mo_433288.quadraticValue A
  have hQ : ∀ w, Q w = inner ℂ w (L w) := fun w => rfl
  have hQsmul : ∀ (c : ℂ) w, Q (c • w) = (starRingEnd ℂ c * c) * Q w := by
    intro c w
    rw [hQ, hQ, map_smul, inner_smul_left, inner_smul_right]; ring
  have hQadd : ∀ (t : ℝ) x y, Q (x + (t : ℂ) • y)
      = Q x + (t : ℂ) * (inner ℂ x (L y) + inner ℂ y (L x)) + (t : ℂ) ^ 2 * Q y := by
    intro t x y
    rw [hQ, hQ, hQ]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    ring
  have hcont : Continuous (fun y : EuclideanSpace ℂ n => ‖Q y‖ ^ 2) := by
    have hL : Continuous L := LinearMap.continuous_of_finiteDimensional _
    exact ((continuous_id.inner hL).norm).pow 2
  have hK : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ n) 1) := isCompact_sphere 0 1
  obtain ⟨i⟩ := ‹Nonempty n›
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ n) 1).Nonempty :=
    ⟨EuclideanSpace.single i 1, by simp⟩
  obtain ⟨x, hxs, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hx : ‖x‖ = 1 := by simpa using hxs
  have hmin' : ∀ y : EuclideanSpace ℂ n, ‖y‖ = 1 → ‖Q x‖ ^ 2 ≤ ‖Q y‖ ^ 2 := by
    intro y hy
    exact isMinOn_iff.1 hmin y (by simpa using hy)
  refine ⟨x, hx, hmin', ?_⟩
  set p := Q x with hpdef
  set m := ‖p‖ with hmdef
  have hlow : ∀ w, m * ‖w‖ ^ 2 ≤ ‖Q w‖ := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
    set u := ((‖w‖⁻¹ : ℝ) : ℂ) • w with hu
    have hun : ‖u‖ = 1 := by
      rw [hu, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hwpos),
        inv_mul_cancel₀ hwpos.ne']
    have h1 := hmin' u hun
    have hQu : ‖Q u‖ = ‖w‖⁻¹ ^ 2 * ‖Q w‖ := by
      rw [hu, hQsmul, norm_mul, Complex.conj_ofReal, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hwpos)]
      ring
    have h2 : m ≤ ‖Q u‖ := by
      have := norm_nonneg (Q u)
      have := norm_nonneg p
      nlinarith
    rw [hQu] at h2
    have h3 : m * ‖w‖ ^ 2 ≤ ‖w‖⁻¹ ^ 2 * ‖Q w‖ * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : ‖w‖⁻¹ ^ 2 * ‖Q w‖ * ‖w‖ ^ 2 = ‖Q w‖ := by
      field_simp
    linarith
  have hsq : ∀ w, m ^ 2 * (‖w‖ ^ 2) ^ 2 ≤ ‖Q w‖ ^ 2 := by
    intro w
    have := hlow w
    have : 0 ≤ m * ‖w‖ ^ 2 := by positivity
    nlinarith
  -- key inequality
  have hkey : ∀ y, m ^ 2 * ‖y‖ ^ 2 ≤ (starRingEnd ℂ p * Q y).re := by
    intro y
    set a := inner ℂ x (L y) with ha
    set b := inner ℂ y (L x) with hb
    set u := starRingEnd ℂ p * a - p * starRingEnd ℂ b with hu
    set s : ℂ := if u = 0 then 1 else starRingEnd ℂ u with hs
    have hs0 : s ≠ 0 := by
      rw [hs]; split_ifs with h
      · exact one_ne_zero
      · simpa using h
    have hsu : (s * u).im = 0 := by
      rw [hs]; split_ifs with h
      · rw [h]; simp
      · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    set y' := s • y with hy'
    set α := inner ℂ x (L y') + inner ℂ y' (L x) with hα
    have hαe : α = s * a + starRingEnd ℂ s * b := by
      rw [hα, hy', map_smul, inner_smul_right, inner_smul_left]
    have hI : (starRingEnd ℂ p * α).im = 0 := by
      rw [← hsu, hαe, hu]
      simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.add_im, Complex.sub_im, Complex.add_re, Complex.sub_re]
      ring
    have hmain := core p α (Q y') (inner ℂ x y').re (‖y'‖ ^ 2) hI (by
      intro t
      have h := hsq (x + (t : ℂ) • y')
      rw [hQadd] at h
      have hn : ‖x + (t : ℂ) • y'‖ ^ 2 = 1 + 2 * t * (inner ℂ x y').re + t ^ 2 * ‖y'‖ ^ 2 := by
        rw [@norm_add_sq ℂ, hx, inner_smul_right, norm_smul,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, RCLike.re_to_complex,
          Complex.re_ofReal_mul]
        ring
      rw [hn] at h
      exact h)
    have hsn : 0 < ‖s‖ ^ 2 := by positivity
    have hcs : starRingEnd ℂ s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    rw [hy', hQsmul, hcs, mul_left_comm, Complex.re_ofReal_mul, norm_smul, mul_pow] at hmain
    have : ‖s‖ ^ 2 * (m ^ 2 * ‖y‖ ^ 2) ≤ ‖s‖ ^ 2 * (starRingEnd ℂ p * Q y).re := by
      rw [← hmdef] at hmain; nlinarith
    exact le_of_mul_le_mul_left this hsn
  constructor
  · by_cases hm : m = 0
    · refine ⟨0, by simp, fun y => ?_⟩
      show m * ‖y‖ ^ 2 ≤ _
      simp [hm]
    · have hmpos : 0 < m := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hm)
      refine ⟨p / (m : ℂ), ?_, fun y => ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmpos, ← hmdef,
          div_self hm]
      · show m * ‖y‖ ^ 2 ≤ _
        have hk := hkey y
        have e : (star (p / (m : ℂ)) * Q y).re = (starRingEnd ℂ p * Q y).re / m := by
          rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
            Complex.div_ofReal_re]
        rw [e, le_div_iff₀ hmpos]
        nlinarith
  · rintro d ⟨z, hz, hd⟩
    have h := hd x
    rw [hx, one_pow, mul_one] at h
    have h2 : (star z * Q x).re ≤ ‖star z * Q x‖ := Complex.re_le_norm _
    rw [norm_mul, norm_star] at h2
    have : ‖z‖ * ‖Q x‖ ≤ ‖Q x‖ := by
      have := norm_nonneg (Q x)
      nlinarith
    show d ≤ m
    linarith
