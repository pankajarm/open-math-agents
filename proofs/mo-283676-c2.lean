import OMAStatements.S_mo_283676_c2
import Mathlib

namespace P283676
open OMA.S_mo_283676_c2 UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups

lemma det_eq (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.2
  rwa [Matrix.det_fin_two] at this

lemma tri (g : SL(2, ℝ)) (h : g 1 0 = 0) (z : ℍ) :
    (g • z).re = g 0 0 ^ 2 * z.re + g 0 0 * g 0 1 ∧ (g • z).im = g 0 0 ^ 2 * z.im := by
  have hd := det_eq g
  rw [h, mul_zero, sub_zero] at hd
  have h1 : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hd
  have hc : ((g • z : ℍ) : ℂ) = ((g 0 0 ^ 2 : ℝ) : ℂ) * z + ((g 0 0 * g 0 1 : ℝ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, h, Complex.ofReal_zero, zero_mul, zero_add]
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 h1)]
    have hd' : (g 0 0 : ℂ) * g 1 1 = 1 := by exact_mod_cast hd
    push_cast
    linear_combination (-(g 0 0 : ℂ) * z - g 0 1) * hd'
  constructor
  · have := congrArg Complex.re hc
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at this
    exact this
  · have := congrArg Complex.im hc
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero] at this
    exact this

noncomputable def up (a b : ℝ) (ha : a ≠ 0) : SL(2, ℝ) :=
  ⟨!![a, b; 0, a⁻¹], by rw [Matrix.det_fin_two_of, mul_inv_cancel₀ ha]; ring⟩

lemma ext' {z w : ℍ} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w :=
  UpperHalfPlane.ext (Complex.ext h1 h2)

lemma up_smul (a b : ℝ) (ha : a ≠ 0) (z w : ℍ) (h1 : a ^ 2 * z.re + a * b = w.re)
    (h2 : a ^ 2 * z.im = w.im) : up a b ha • z = w := by
  obtain ⟨e1, e2⟩ := tri (up a b ha) rfl z
  exact ext' (e1.trans h1) (e2.trans h2)

lemma scale (z w : ℍ) : ∃ a : ℝ, 0 < a ∧ a ^ 2 * z.im = w.im := by
  refine ⟨Real.sqrt (w.im / z.im), Real.sqrt_pos.2 (div_pos w.im_pos z.im_pos), ?_⟩
  rw [Real.sq_sqrt (div_pos w.im_pos z.im_pos).le, div_mul_cancel₀ _ z.im_pos.ne']

lemma orb_borel (z : ℍ) : MulAction.orbit borel z = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro w
  obtain ⟨a, ha, h⟩ := scale z w
  exact ⟨⟨up a ((w.re - a ^ 2 * z.re) / a) ha.ne', rfl⟩, up_smul _ _ ha.ne' _ _ (by field_simp; ring) h⟩

lemma orb_torus (z : ℍ) : MulAction.orbit torus z = {w : ℍ | w.re * z.im = z.re * w.im} := by
  ext w
  constructor
  · rintro ⟨⟨g, hg, hg'⟩, rfl⟩
    obtain ⟨e1, e2⟩ := tri g hg z
    change (g • z).re * z.im = z.re * (g • z).im
    rw [e1, e2, hg']; ring
  · intro h
    obtain ⟨a, ha, h'⟩ := scale z w
    refine ⟨⟨up a 0 ha.ne', rfl, rfl⟩, up_smul _ _ ha.ne' _ _ ?_ h'⟩
    have h : w.re * z.im = z.re * w.im := h
    rw [← h'] at h
    apply mul_right_cancel₀ z.im_pos.ne'
    linear_combination -h

lemma orb_unip (z : ℍ) : MulAction.orbit unipotent z = {w : ℍ | w.im = z.im} := by
  ext w
  constructor
  · rintro ⟨⟨g, hg, hg', _⟩, rfl⟩
    obtain ⟨e1, e2⟩ := tri g hg z
    change (g • z).im = z.im
    rw [e2, hg']; ring
  · intro h
    have h : w.im = z.im := h
    exact ⟨⟨up 1 (w.re - z.re) one_ne_zero, rfl, rfl, by simp [up]⟩,
      up_smul _ _ one_ne_zero _ _ (by ring) (by rw [h]; ring)⟩

lemma rot_I (g : SL(2, ℝ)) (hg : g ∈ rotations) : g • (I : ℍ) = I := by
  obtain ⟨h1, h2⟩ := hg
  have hd := det_eq g
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hne : (g 1 0 : ℂ) * (I : ℍ) + g 1 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    rw [hr, hi] at hd
    simp at hd
  rw [div_eq_iff hne, h1, h2]
  have : ((I : ℍ) : ℂ) = Complex.I := rfl
  rw [this]
  push_cast
  linear_combination (g 0 1 : ℂ) * Complex.I_mul_I

lemma rot_dist (z : ℍ) : MulAction.orbit rotations z ⊆ {w : ℍ | dist w I = dist z I} := by
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  change dist (g • z) I = dist z I
  conv_lhs => rw [← rot_I g hg]
  exact dist_smul g z I

def J : SL(2, ℝ) := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; ring⟩

lemma J_mem : J ∈ rotations := ⟨by simp [J], by simp [J]⟩

lemma rot_nontriv {z : ℍ} (hz : z ≠ I) : (MulAction.orbit rotations z).Nontrivial := by
  refine ⟨z, MulAction.mem_orbit_self z, J • z, ⟨⟨J, J_mem⟩, rfl⟩, fun h => hz ?_⟩
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [coe_specialLinearGroup_apply] at h1
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply] at h1
  have h2 : (z : ℂ) * z = -1 := by
    rw [eq_div_iff (by simpa using hz0)] at h1
    push_cast at h1
    linear_combination h1
  have hi := congrArg Complex.im h2
  have hr := congrArg Complex.re h2
  have hy := z.im_pos
  have ex : (z : ℂ).re = z.re := rfl
  have ey : (z : ℂ).im = z.im := rfl
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re, Complex.one_im,
    Complex.one_re, ex, ey] at hi hr
  have hx : z.re = 0 := by
    have : z.re * z.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hy.ne'
  rw [hx] at hr
  have hy1 : z.im = 1 := by nlinarith
  exact ext' hx hy1

/-- A set that leaves itself along a half line from each of its points contains no analytic disc. -/
lemma rigid {S : Set ℍ} (hS : ∀ w ∈ S, ∃ d : ℂ, ∀ t : ℝ, 0 < t → ∀ w' ∈ S, (w' : ℂ) ≠ w + t * d)
    {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hc : IsPreconnected U) (hf : AnalyticOnNhd ℂ f U)
    (h : ∀ u ∈ U, ∃ w ∈ S, f u = (w : ℂ)) : ∃ c, ∀ u ∈ U, f u = c := by
  rcases hf.is_constant_or_isOpen hc with h1 | h1
  · exact h1
  by_cases hne : U.Nonempty
  swap
  · exact ⟨0, fun u hu => absurd ⟨u, hu⟩ hne⟩
  obtain ⟨u, hu⟩ := hne
  obtain ⟨w, hw, hfw⟩ := h u hu
  obtain ⟨d, hd⟩ := hS w hw
  have ho := h1 U subset_rfl hU
  have hmem : f '' U ∈ nhds ((w : ℂ) + ((0 : ℝ) : ℂ) * d) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero, ← hfw]
    exact ho.mem_nhds ⟨u, hu, rfl⟩
  have hcont : Continuous fun t : ℝ => (w : ℂ) + (t : ℂ) * d := by fun_prop
  have h2 : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (w : ℂ) + (t : ℂ) * d ∈ f '' U :=
    (hcont.tendsto 0 |>.eventually hmem).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
  obtain ⟨v, hv, hfv⟩ := ht
  obtain ⟨w', hw', he⟩ := h v hv
  exact absurd (he.symm.trans hfv) (hd t ht0 w' hw')

lemma move {w w' : ℍ} {t : ℝ} {x y : ℝ} (h : (w' : ℂ) = w + t * (x + y * Complex.I)) :
    w'.re = w.re + t * x ∧ w'.im = w.im + t * y := by
  constructor
  · have := congrArg Complex.re h
    simpa using this
  · have := congrArg Complex.im h
    simpa using this

lemma circ {w w' z : ℍ} (h1 : dist w I = dist z I) (h2 : dist w' I = dist z I) (h : w'.im = w.im) :
    w'.re ^ 2 = w.re ^ 2 := by
  have h3 : Real.cosh (dist w' I) = Real.cosh (dist w I) := by rw [h1, h2]
  rw [cosh_dist, cosh_dist, h] at h3
  have hy := w.im_pos
  have h4 : dist (w' : ℂ) (I : ℍ) ^ 2 = dist (w : ℂ) (I : ℍ) ^ 2 := by
    have hI : (I : ℍ).im = 1 := rfl
    rw [hI] at h3
    have h5 := add_left_cancel h3
    rwa [div_left_inj' (by positivity)] at h5
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h4
  have e : (w' : ℂ).im = (w : ℂ).im := h
  rw [e] at h4
  have h6 := add_right_cancel h4
  have hr : ((I : ℍ) : ℂ).re = 0 := Complex.I_re
  rw [hr, sub_zero, sub_zero] at h6
  exact h6

end P283676

open P283676 OMA.S_mo_283676_c2 UpperHalfPlane in
theorem OMA.solution : type_of% @OMA.S_mo_283676_c2.main := by
  refine ⟨orb_borel, orb_torus, orb_unip, ⟨?_, fun z hz => ⟨rot_nontriv hz, rot_dist z⟩⟩, ?_⟩
  · refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    exact rot_I g hg
  · rintro H (rfl | rfl | rfl) z U f hU hc hf h
    · refine rigid ?_ hU hc hf h
      rw [orb_torus]
      intro w hw
      refine ⟨((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I, fun t ht w' hw' he => ?_⟩
      obtain ⟨e1, e2⟩ := move he
      have hw : w.re * z.im = z.re * w.im := hw
      have hw' : w'.re * z.im = z.re * w'.im := hw'
      rw [e1, e2] at hw'
      have := mul_pos ht z.im_pos
      nlinarith
    · refine rigid ?_ hU hc hf h
      rw [orb_unip]
      intro w hw
      refine ⟨((0 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * Complex.I, fun t ht w' hw' he => ?_⟩
      obtain ⟨e1, e2⟩ := move he
      have hw : w.im = z.im := hw
      have hw' : w'.im = z.im := hw'
      linarith
    · refine rigid (S := MulAction.orbit rotations z) ?_ hU hc hf h
      intro w hw
      have hw := rot_dist z hw
      rcases le_total 0 w.re with hp | hp
      · refine ⟨((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I, fun t ht w' hw' he => ?_⟩
        obtain ⟨e1, e2⟩ := move he
        have := circ hw (rot_dist z hw') (by rw [e2]; ring)
        rw [e1] at this
        nlinarith [mul_nonneg ht.le hp, mul_pos ht ht]
      · refine ⟨((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I, fun t ht w' hw' he => ?_⟩
        obtain ⟨e1, e2⟩ := move he
        have := circ hw (rot_dist z hw') (by rw [e2]; ring)
        rw [e1] at this
        nlinarith [mul_nonneg ht.le (neg_nonneg.2 hp), mul_pos ht ht]
