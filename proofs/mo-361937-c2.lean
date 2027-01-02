import OMAStatements.S_mo_361937_c2
import Mathlib

namespace OMA.P_mo_361937_c2
open MeasureTheory Filter Topology OMA.S_mo_361937_c2
open scoped ContDiff

/-- main potential -/
noncomputable def L (c m : ℝ) (z : ℂ) : ℝ := Real.log (c + m * ‖z‖ ^ 2)

lemma D_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (z : ℂ) : 0 < c + m * ‖z‖ ^ 2 := by positivity

lemma L_smooth {c m : ℝ} (hc : 0 < c) (hm : 0 < m) : ContDiff ℝ ∞ (L c m) := by
  unfold L
  exact (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).log
    (fun z => (D_pos hc hm z).ne')

lemma second (A B m : ℝ) (h : ∀ t : ℝ, 0 < A + m * (t ^ 2 + 2 * B * t)) :
    iteratedDeriv 2 (fun t : ℝ => Real.log (A + m * (t ^ 2 + 2 * B * t))) 0
      = 2 * m / A - 4 * m ^ 2 * B ^ 2 / A ^ 2 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => A + m * (t ^ 2 + 2 * B * t)) (m * (2 * t + 2 * B)) t := by
    intro t
    have := (((hasDerivAt_pow 2 t).add ((hasDerivAt_id t).const_mul (2 * B))).const_mul m).const_add A
    exact this.congr_deriv (by norm_num)
  have h2 : deriv (fun t : ℝ => Real.log (A + m * (t ^ 2 + 2 * B * t)))
      = fun t => m * (2 * t + 2 * B) / (A + m * (t ^ 2 + 2 * B * t)) := by
    funext t
    exact ((h1 t).log (h t).ne').deriv
  have hA : A ≠ 0 := by have := h 0; norm_num at this; exact this.ne'
  rw [iteratedDeriv_succ, iteratedDeriv_one, h2]
  have h3 : HasDerivAt (fun t : ℝ => m * (2 * t + 2 * B)) (m * 2) 0 := by
    have := (((hasDerivAt_id (0:ℝ)).const_mul 2).add_const (2 * B)).const_mul m
    exact this.congr_deriv (by norm_num)
  have := (h3.div (h1 0) (h 0).ne').deriv
  refine this.trans ?_
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
  field_simp
  ring

lemma ddbar_L {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (z : ℂ) :
    ddbar (L c m) z = m * c / (c + m * ‖z‖ ^ 2) ^ 2 := by
  have n1 : ∀ t : ℝ, ‖z + t‖ ^ 2 = ‖z‖ ^ 2 + (t ^ 2 + 2 * z.re * t) := by
    intro t; rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have n2 : ∀ t : ℝ, ‖z + t * Complex.I‖ ^ 2 = ‖z‖ ^ 2 + (t ^ 2 + 2 * z.im * t) := by
    intro t; rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have e1 : (fun t : ℝ => L c m (z + t)) =
      fun t : ℝ => Real.log ((c + m * ‖z‖ ^ 2) + m * (t ^ 2 + 2 * z.re * t)) := by
    funext t; unfold L; rw [n1]; ring_nf
  have e2 : (fun t : ℝ => L c m (z + t * Complex.I)) =
      fun t : ℝ => Real.log ((c + m * ‖z‖ ^ 2) + m * (t ^ 2 + 2 * z.im * t)) := by
    funext t; unfold L; rw [n2]; ring_nf
  unfold ddbar
  rw [e1, e2, second, second]
  · have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have := (D_pos hc hm z).ne'
    field_simp
    rw [← hz]; ring
  · intro t
    have := D_pos hc hm (z + t * Complex.I); rw [n2] at this; linarith
  · intro t
    have := D_pos hc hm (z + t); rw [n1] at this; linarith

lemma iter_sub {u v : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : ℂ) :
    ddbar (fun z => u z - v z) z = ddbar u z - ddbar v z := by
  have key : ∀ (h : ℝ → ℂ), ContDiff ℝ ∞ h → iteratedDeriv 2 (fun t : ℝ => u (h t) - v (h t)) 0 =
      iteratedDeriv 2 (fun t : ℝ => u (h t)) 0 - iteratedDeriv 2 (fun t : ℝ => v (h t)) 0 := by
    intro h hh
    have a : ContDiff ℝ 2 (fun t : ℝ => u (h t)) := (hu.comp hh).of_le (by norm_cast)
    have b : ContDiff ℝ 2 (fun t : ℝ => v (h t)) := (hv.comp hh).of_le (by norm_cast)
    exact iteratedDeriv_fun_sub a.contDiffAt b.contDiffAt
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => z + (t : ℂ)) := contDiff_const.add Complex.ofRealCLM.contDiff
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => z + (t : ℂ) * Complex.I) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
  unfold ddbar
  rw [key _ h1, key _ h2]; ring

lemma fs_pos (z : ℂ) : 0 < fs z := by unfold fs; positivity

lemma solve {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (z : ℂ) :
    fs z + ddbar (fun z => L c m z - L 1 1 z) z =
      Real.exp (Real.log (m * c) - 2 * L c m z + 2 * L 1 1 z) * fs z := by
  rw [iter_sub (L_smooth hc hm) (L_smooth one_pos one_pos), ddbar_L hc hm, ddbar_L one_pos one_pos]
  have h1 := D_pos hc hm z
  have h2 := D_pos one_pos one_pos z
  rw [Real.exp_add, Real.exp_sub, Real.exp_log (mul_pos hm hc)]
  have e : ∀ x : ℝ, 0 < x → Real.exp (2 * Real.log x) = x ^ 2 := by
    intro x hx; rw [two_mul, Real.exp_add, Real.exp_log hx]; ring
  unfold L fs
  rw [e _ h1, e _ h2]
  simp only [one_mul] at *
  field_simp
  ring

lemma L_inv {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {w : ℂ} (hw : w ≠ 0) :
    L c m w⁻¹ = L m c w - Real.log (‖w‖ ^ 2) := by
  have h : 0 < ‖w‖ ^ 2 := by positivity
  unfold L
  rw [← Real.log_div (D_pos hm hc w).ne' h.ne', norm_inv]
  congr 1
  field_simp
  ring

lemma area_finite : area Set.univ ≠ ⊤ := by
  have h : Integrable (fun z : ℂ => 2 * fs z) := by
    have := (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
      (by rw [Complex.finrank_real_complex]; norm_num)).const_mul 2
    refine this.congr (ae_of_all _ fun z => ?_)
    simp only [fs]
    have : (0:ℝ) ≤ 1 + ‖z‖ ^ 2 := by positivity
    rw [show (-4 / 2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg this, Real.rpow_natCast]
    simp
  unfold area
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact h.lintegral_lt_top.ne

theorem X : type_of% @OMA.S_mo_361937_c2.main := by
  refine ⟨fun z => 2 * (Real.log (‖z‖ ^ 2) - L 1 1 z), fun w => 2 * (0 - L 1 1 w), ?_, ?_, ?_, ?_, ?_⟩
  · refine contDiffOn_const.mul (ContDiffOn.sub ?_ (L_smooth one_pos one_pos).contDiffOn)
    refine (contDiff_norm_sq ℝ).contDiffOn.log ?_
    intro z hz
    have : z ≠ 0 := hz
    positivity
  · have h1 : Tendsto (fun z : ℂ => ‖z‖ ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
        have := this.tendsto 0
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have : z ≠ 0 := hz
        exact Set.mem_Ioi.2 (by positivity)
    have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
    refine Tendsto.const_mul_atBot two_pos (tendsto_atBot_mono (fun z => ?_) h2)
    have : 0 ≤ L 1 1 z := Real.log_nonneg (by nlinarith [sq_nonneg ‖z‖])
    simp only [Function.comp]
    linarith
  · exact contDiff_const.mul (contDiff_const.sub (L_smooth one_pos one_pos))
  · intro w hw
    dsimp only
    rw [L_inv one_pos one_pos hw, norm_inv, inv_pow, Real.log_inv]; ring
  · intro p hp ε hε M
    obtain ⟨K, hK, hK'⟩ : ∃ K : ℝ, 0 < K ∧ area Set.univ ^ p.toReal⁻¹ ≤ ENNReal.ofReal K := by
      have : area Set.univ ^ p.toReal⁻¹ ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by positivity) area_finite
      refine ⟨(area Set.univ ^ p.toReal⁻¹).toReal + 1, by positivity, ?_⟩
      rw [ENNReal.le_ofReal_iff_toReal_le this (by positivity)]
      linarith
    obtain ⟨m, hm, hmK, hmM⟩ : ∃ m : ℝ, 0 < m ∧ K / m ≤ ε ∧ 2 * M ≤ Real.log ((1 + m) / 2) := by
      refine ⟨K / ε + 2 * Real.exp (2 * M), by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hε.ne']
        have := Real.exp_pos (2 * M)
        nlinarith
      · rw [Real.le_log_iff_exp_le (by positivity)]
        have : 0 < K / ε := by positivity
        linarith
    refine ⟨fun z => L 1 m z - L 1 1 z, fun w => L m 1 w - L 1 1 w,
      fun z => Real.log (m * 1) - 2 * L 1 m z + 2 * L 1 1 z,
      fun w => Real.log (1 * m) - 2 * L m 1 w + 2 * L 1 1 w, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (L_smooth one_pos hm).sub (L_smooth one_pos one_pos)
    · exact (L_smooth hm one_pos).sub (L_smooth one_pos one_pos)
    · intro w hw
      dsimp only
      rw [L_inv one_pos hm hw, L_inv one_pos one_pos hw]; ring
    · exact (contDiff_const.sub (contDiff_const.mul (L_smooth one_pos hm))).add
        (contDiff_const.mul (L_smooth one_pos one_pos))
    · exact (contDiff_const.sub (contDiff_const.mul (L_smooth hm one_pos))).add
        (contDiff_const.mul (L_smooth one_pos one_pos))
    · intro w hw
      dsimp only
      rw [L_inv one_pos hm hw, L_inv one_pos one_pos hw]; ring_nf
    · exact solve one_pos hm
    · exact solve hm one_pos
    · have hae : ∀ᵐ z ∂area, z ≠ 0 := by
        have : ∀ᵐ z : ℂ, z ≠ 0 := by
          simp [ae_iff]
        exact (withDensity_absolutelyContinuous _ _).ae_le this
      have hb : ∀ᵐ z ∂area, ‖Real.exp (Real.log (m * 1) - 2 * L 1 m z + 2 * L 1 1 z +
          2 * (Real.log (‖z‖ ^ 2) - L 1 1 z))‖ ≤ 1 / m := by
        filter_upwards [hae] with z hz
        have hr : 0 < ‖z‖ ^ 2 := by positivity
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_one,
          show Real.log m - 2 * L 1 m z + 2 * L 1 1 z + 2 * (Real.log (‖z‖ ^ 2) - L 1 1 z)
            = Real.log m + (Real.log (‖z‖ ^ 2) + Real.log (‖z‖ ^ 2)) - (L 1 m z + L 1 m z) by ring]
        rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hm, Real.exp_log hr]
        unfold L
        rw [Real.exp_log (D_pos one_pos hm z), div_le_div_iff₀ (by positivity) hm]
        nlinarith [mul_pos hm hr]
      refine (eLpNorm_le_of_ae_bound hb).trans ?_
      refine (mul_le_mul_left hK' _).trans ?_
      rw [← ENNReal.ofReal_mul hK.le]
      exact ENNReal.ofReal_le_ofReal (by rw [mul_one_div]; exact hmK)
    · intro c
      have a0 : L 1 m 0 - L 1 1 0 = 0 := by simp [L]
      have a1 : L 1 m 1 - L 1 1 1 = Real.log ((1 + m) / 2) := by
        unfold L
        rw [Real.log_div (by positivity) (by norm_num)]
        norm_num
      by_contra hcon
      push Not at hcon
      have b0 := hcon 0
      have b1 := hcon 1
      simp only [a0, a1] at b0 b1
      rw [abs_lt] at b0 b1
      linarith [b0.1, b1.2]
end OMA.P_mo_361937_c2

theorem OMA.solution : type_of% @OMA.S_mo_361937_c2.main := OMA.P_mo_361937_c2.X
