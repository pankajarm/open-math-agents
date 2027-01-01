import OMAStatements.S_mo_190581_c2
import Mathlib

open Complex InnerProductSpace Filter Topology OMA.S_mo_190581_c2

namespace KBTorusScal

/-- Second derivative along a line. -/
lemma line_deriv {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z e : ℂ) :
    (∀ s : ℝ, HasDerivAt (fun s : ℝ => f (z + s • e)) (fderiv ℝ f (z + s • e) e) s) ∧
    HasDerivAt (fun s : ℝ => fderiv ℝ f (z + s • e) e) (iteratedFDeriv ℝ 2 f z ![e, e]) 0 := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • e) e s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const e).const_add z
  constructor
  · intro s
    exact ((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s (hl s)
  · have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have h2 := ((h1.differentiable (by norm_num)) (z + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 (hl 0)
    have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) e)
    rw [iteratedFDeriv_two_apply]
    simpa using h3

/-- At a global maximum the second derivative in every direction is nonpositive. -/
lemma second_nonpos {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z e : ℂ) (hz : ∀ w, f w ≤ f z) :
    iteratedFDeriv ℝ 2 f z ![e, e] ≤ 0 := by
  obtain ⟨h1, h2⟩ := line_deriv hf z e
  by_contra hp
  push Not at hp
  let g : ℝ → ℝ := fun s => f (z + s • e)
  have hg : deriv g = fun s => fderiv ℝ f (z + s • e) e := funext fun s => (h1 s).deriv
  have hmax : IsLocalMax g 0 := Eventually.of_forall fun s => by simpa [g] using hz _
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos (by rw [hg, h2.deriv]; exact hp)
    hmax.deriv_eq_zero (h1 0).continuousAt
  have hc : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmax, hmin] with s a b using le_antisymm a b
  have h0 : deriv (deriv g) 0 = 0 := by
    have := hc.deriv.deriv_eq
    simpa using this
  rw [hg, h2.deriv] at h0
  exact hp.ne' h0

lemma lap_nonpos {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) (hz : ∀ w, f w ≤ f z) :
    Laplacian.laplacian f z ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  exact add_nonpos (second_nonpos hf z 1 hz) (second_nonpos hf z I hz)

lemma lap_nonneg {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) (hz : ∀ w, f z ≤ f w) :
    0 ≤ Laplacian.laplacian f z := by
  have h := lap_nonpos hf.neg z fun w => neg_le_neg (hz w)
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at h ⊢
  have e : iteratedFDeriv ℝ 2 (fun x => -f x) z = -iteratedFDeriv ℝ 2 f z :=
    iteratedFDeriv_neg_apply
  simp only [e, ContinuousMultilinearMap.neg_apply] at h
  linarith

lemma per_nat {u : ℂ → ℝ} {ω : ℂ} (h : ∀ z, u (z + ω) = u z) (n : ℤ) (z : ℂ) :
    u (z + n * ω) = u z := by
  have hp : Function.Periodic u ω := h
  have := hp.int_mul n z
  simpa using this

/-- A doubly periodic continuous function attains its extrema. -/
lemma extrema {ω₁ ω₂ : ℂ} (hj : jac ω₁ ω₂ ≠ 0) {u : ℂ → ℝ} (hc : Continuous u)
    (h1 : ∀ z, u (z + ω₁) = u z) (h2 : ∀ z, u (z + ω₂) = u z) :
    (∃ a, ∀ w, u w ≤ u a) ∧ ∃ b, ∀ w, u b ≤ u w := by
  let P : ℝ × ℝ → ℂ := fun p => p.1 * ω₁ + p.2 * ω₂
  have hP : Continuous P := by fun_prop
  let K := P '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hP
  have hne : K.Nonempty := ⟨P (0, 0), (0, 0), by simp, rfl⟩
  have hred : ∀ w, ∃ k ∈ K, u k = u w := by
    intro w
    let s : ℝ := (w.re * ω₂.im - w.im * ω₂.re) / jac ω₁ ω₂
    let t : ℝ := (ω₁.re * w.im - ω₁.im * w.re) / jac ω₁ ω₂
    have hw : w = s * ω₁ + t * ω₂ := by
      apply Complex.ext
      · simp only [s, t, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        field_simp
        unfold jac
        ring
      · simp only [s, t, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        field_simp
        unfold jac
        ring
    refine ⟨P (Int.fract s, Int.fract t), ⟨_, ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩, ?_⟩
    rw [← per_nat h1 ⌊s⌋, ← per_nat h2 ⌊t⌋]
    congr 1
    conv_rhs => rw [hw]
    have es : (s : ℂ) = ⌊s⌋ + (Int.fract s : ℝ) := by exact_mod_cast (Int.floor_add_fract s).symm
    have et : (t : ℂ) = ⌊t⌋ + (Int.fract t : ℝ) := by exact_mod_cast (Int.floor_add_fract t).symm
    rw [es, et]
    simp only [P]
    ring
  obtain ⟨a, -, ha⟩ := hK.exists_isMaxOn hne hc.continuousOn
  obtain ⟨b, -, hb⟩ := hK.exists_isMinOn hne hc.continuousOn
  constructor
  · exact ⟨a, fun w => by obtain ⟨k, hk, e⟩ := hred w; rw [← e]; exact ha hk⟩
  · exact ⟨b, fun w => by obtain ⟨k, hk, e⟩ := hred w; rw [← e]; exact hb hk⟩

lemma rigid {ω₁ ω₂ : ℂ} (hj : jac ω₁ ω₂ ≠ 0) {u : ℂ → ℝ} (h : ConstScal ω₁ ω₂ u) :
    ∃ a, ∀ z, u z = a := by
  obtain ⟨hu, h1, h2, c, hc⟩ := h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := extrema hj hu.continuous h1 h2
  have ca := hc a
  have cb := hc b
  unfold scal at ca cb hc
  have hc0 : c = 0 := by
    apply le_antisymm
    · rw [← cb]
      have := mul_nonneg (Real.exp_pos (-2 * u b)).le (lap_nonneg hu b hb)
      linarith
    · rw [← ca]
      have := mul_nonneg (Real.exp_pos (-2 * u a)).le (neg_nonneg.mpr (lap_nonpos hu a ha))
      linarith
  have hl : ∀ z, Laplacian.laplacian u z = 0 := by
    intro z
    have h := hc z
    rw [hc0] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (Real.exp_pos _).ne')
  have hh : HarmonicOnNhd u Set.univ := fun z _ =>
    ⟨hu.contDiffAt, Eventually.of_forall hl⟩
  have hbd : Bornology.IsBounded (Set.range u) := by
    refine (Metric.isBounded_Icc (u b) (u a)).subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨hb z, ha z⟩
  have hconst := InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant u hh hbd
  exact ⟨u 0, fun z => hconst z 0⟩

end KBTorusScal
open KBTorusScal

theorem OMA.solution : type_of% @OMA.S_mo_190581_c2.main := by
  intro ω₁ ω₂ hj
  refine ⟨fun u => rigid hj, fun u v hu hv harea => ?_⟩
  obtain ⟨a, ha⟩ := rigid hj hu
  obtain ⟨b, hb⟩ := rigid hj hv
  have h1 := mul_left_cancel₀ (abs_ne_zero.mpr hj) harea
  simp only [ha, hb, intervalIntegral.integral_const, sub_zero, one_smul] at h1
  have h2 := Real.exp_injective h1
  funext z
  rw [ha, hb]
  linarith
