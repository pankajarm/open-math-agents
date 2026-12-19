import OMAStatements.S_mo_412559
import Mathlib
-- Credit: @pankajarm

namespace OMA.X274w2D
open OMA.S_mo_412559 Set Filter Topology

noncomputable def phi (z : ℂ) : ℂ := (z - 1/2) / (1 - z/2)
noncomputable def ginv (w : ℂ) : ℂ := (w + 1/2) / (1 + w/2)

theorem den_ne {z : ℂ} (hz : ‖z‖ < 2) : (1 - z/2 : ℂ) ≠ 0 := by
  intro h
  have : z = 2 := by linear_combination (-2 : ℂ) * h
  rw [this] at hz; norm_num at hz

theorem key (z : ℂ) : ‖z - 1/2‖ ^ 2 = ‖1 - z/2‖ ^ 2 + 3/4 * (‖z‖ ^ 2 - 1) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem keyg (w : ℂ) : ‖w + 1/2‖ ^ 2 = ‖1 + w/2‖ ^ 2 + 3/4 * (‖w‖ ^ 2 - 1) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem ginv_phi {z : ℂ} (hz : (1 - z/2 : ℂ) ≠ 0) : ginv (phi z) = z := by
  have hz2 : (2 - z : ℂ) ≠ 0 := by
    intro h; apply hz; linear_combination h / 2
  unfold ginv phi
  have h2 : (1 + (z - 1/2) / (1 - z/2) / 2 : ℂ) = (3/4) / (1 - z/2) := by
    field_simp; ring
  rw [h2]
  field_simp
  ring

theorem phi_ginv {w : ℂ} (hw : w ≠ -2) : phi (ginv w) = w := by
  have hw' : (1 + w/2 : ℂ) ≠ 0 := by
    intro h; apply hw; linear_combination (2 : ℂ) * h
  have hw2 : (2 + w : ℂ) ≠ 0 := by
    intro h; apply hw'; linear_combination h / 2
  unfold ginv phi
  have h2 : (1 - (w + 1/2) / (1 + w/2) / 2 : ℂ) = (3/4) / (1 + w/2) := by
    field_simp; ring
  rw [h2]
  field_simp
  ring

theorem phi_ne {z : ℂ} (hz : (1 - z/2 : ℂ) ≠ 0) : phi z ≠ -2 := by
  intro h
  unfold phi at h
  rw [div_eq_iff hz] at h
  have : (0 : ℂ) = 3/2 := by linear_combination -h
  norm_num at this

theorem norm_phi_eq {z : ℂ} (_hz : ‖z‖ < 2) : ‖phi z‖ = ‖z - 1/2‖ / ‖1 - z/2‖ := by
  unfold phi; rw [norm_div]

theorem phi_norm_one {z : ℂ} (hz : ‖z‖ = 1) : ‖phi z‖ = 1 := by
  have hd := den_ne (z := z) (by rw [hz]; norm_num)
  have hp : 0 < ‖1 - z/2‖ := norm_pos_iff.mpr hd
  rw [norm_phi_eq (by rw [hz]; norm_num), div_eq_one_iff_eq hp.ne']
  have := key z
  rw [hz] at this
  have h2 : ‖z - 1/2‖ ^ 2 = ‖1 - z/2‖ ^ 2 := by linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem phi_norm_gt {z : ℂ} (h1 : 1 < ‖z‖) (h2 : ‖z‖ < 2) : 1 < ‖phi z‖ := by
  have hd := den_ne h2
  have hp : 0 < ‖1 - z/2‖ := norm_pos_iff.mpr hd
  rw [norm_phi_eq h2, one_lt_div hp]
  have := key z
  have h3 : ‖1 - z/2‖ ^ 2 < ‖z - 1/2‖ ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3

theorem phi_norm_le {z : ℂ} (h : ‖z‖ ≤ 21/20) : ‖phi z‖ ≤ 7/2 := by
  have h2 : ‖z‖ < 2 := by linarith
  have hlow : 19/40 ≤ ‖1 - z/2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z/2)
    rw [norm_div] at this; norm_num at this ⊢; linarith
  have hup : ‖z - 1/2‖ ≤ 31/20 := by
    have := norm_sub_le z (1/2 : ℂ)
    norm_num at this ⊢; linarith
  rw [norm_phi_eq h2, div_le_iff₀ (by linarith)]
  linarith

theorem ginv_norm_one {w : ℂ} (hw : ‖w‖ = 1) : ‖ginv w‖ = 1 := by
  have hd : (1 + w/2 : ℂ) ≠ 0 := by
    intro h
    have : w = -2 := by linear_combination (2 : ℂ) * h
    rw [this] at hw; norm_num at hw
  have hp : 0 < ‖1 + w/2‖ := norm_pos_iff.mpr hd
  unfold ginv
  rw [norm_div, div_eq_one_iff_eq hp.ne']
  have := keyg w
  rw [hw] at this
  have h2 : ‖w + 1/2‖ ^ 2 = ‖1 + w/2‖ ^ 2 := by linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem phi_analytic {z : ℂ} (hz : (1 - z/2 : ℂ) ≠ 0) : AnalyticAt ℂ phi z := by
  unfold phi
  fun_prop (disch := exact hz)

theorem ginv_analytic {w : ℂ} (hw : w ≠ -2) : AnalyticAt ℂ ginv w := by
  have hw' : (1 + w/2 : ℂ) ≠ 0 := by
    intro h; apply hw; linear_combination (2 : ℂ) * h
  unfold ginv
  fun_prop (disch := exact hw')

theorem inner_collar : IsCollar 4 1 (innerBand (1/20)) phi := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ginv, ?_, ?_⟩
  · intro z hz; exact phi_norm_one hz
  · intro z hz z' hz' h
    have hz2 : ‖z‖ < 2 := by rw [show ‖z‖ = 1 from hz]; norm_num
    have hz2' : ‖z'‖ < 2 := by rw [show ‖z'‖ = 1 from hz']; norm_num
    rw [← ginv_phi (den_ne hz2), h, ginv_phi (den_ne hz2')]
  · intro w hw
    have hw1 : ‖w‖ = 1 := hw
    refine ⟨ginv w, ginv_norm_one hw1, phi_ginv ?_⟩
    intro h; rw [h] at hw1; norm_num at hw1
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    have h1' : 1 < ‖z‖ := lt_of_le_of_ne h1 (fun h => h3 h.symm)
    refine ⟨phi_norm_gt h1' (by linarith), ?_⟩
    have := phi_norm_le (z := z) (by linarith)
    linarith
  · rintro z ⟨-, h2⟩
    exact phi_analytic (den_ne (by linarith))
  · rintro _ ⟨z, ⟨-, h2⟩, rfl⟩
    exact ginv_analytic (phi_ne (den_ne (by linarith)))
  · rintro z ⟨-, h2⟩
    exact ginv_phi (den_ne (by linarith))

theorem outer_collar : IsCollar 4 4 (outerBand (1/20)) (fun z => 4 * z) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, fun w => w / 4, ?_, ?_⟩
  · intro z hz
    show ‖4 * z‖ = 4
    rw [norm_mul, show ‖z‖ = 1 from hz]; norm_num
  · intro z _ z' _ h
    simpa using h
  · intro w hw
    refine ⟨w / 4, ?_, by ring⟩
    show ‖w / 4‖ = 1
    rw [norm_div, show ‖w‖ = 4 from hw]; norm_num
  · rintro z ⟨⟨h1, h2⟩, h3⟩
    have h2' : ‖z‖ < 1 := lt_of_le_of_ne h2 h3
    show 1 < ‖4 * z‖ ∧ ‖4 * z‖ < 4
    rw [norm_mul]; norm_num
    constructor <;> linarith
  · intro z _; fun_prop
  · intro w _; fun_prop
  · intro z _; simp

noncomputable def bad : MarkedAnnulus 4 where
  innerWidth := 1/20
  innerWidth_pos := by norm_num
  outerWidth := 1/20
  outerWidth_pos := by norm_num
  outerWidth_lt_one := by norm_num
  inner := phi
  outer := fun z => 4 * z
  inner_collar := inner_collar
  outer_collar := outer_collar
  disjoint_collars := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨-, hz⟩, rfl⟩ ⟨z', ⟨hz', -⟩, h⟩
    have h1 := phi_norm_le (z := z) (by linarith)
    have h2 : ‖4 * z'‖ = 4 * ‖z'‖ := by rw [norm_mul]; norm_num
    have h' : 4 * z' = phi z := h
    rw [h'] at h2
    linarith

def H : Set ℂ := {w | ‖w + 2‖ < 1 ∧ -2 < w.re}

theorem H_pre : IsPreconnected H := by
  have h1 : Convex ℝ (Metric.ball (-2 : ℂ) 1) := convex_ball _ _
  have h2 : Convex ℝ {c : ℂ | (-2 : ℝ) < c.re} := convex_halfSpace_re_gt _
  have : H = Metric.ball (-2 : ℂ) 1 ∩ {c : ℂ | (-2 : ℝ) < c.re} := by
    ext w; simp [H, Metric.mem_ball, dist_eq_norm]
  rw [this]
  exact (h1.inter h2).isPreconnected

theorem H_sub : H ⊆ openAnnulus 4 := by
  rintro w ⟨h1, -⟩
  have a1 := norm_sub_le (w + 2) w
  have a2 := norm_sub_le (w + 2) 2
  have a3 : ‖w + 2 - w‖ = 2 := by norm_num
  have a4 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have a5 : w + 2 - 2 = w := by ring
  rw [a3] at a1; rw [a4, a5] at a2
  constructor <;> linarith

theorem H_ne {w : ℂ} (hw : w ∈ H) : w ≠ -2 := by
  intro h; rw [h] at hw; norm_num [H] at hw

theorem ginv_real (x : ℝ) (_hx : 1 + x / 2 ≠ 0) :
    ginv (x : ℂ) = (((x + 1/2) / (1 + x/2) : ℝ) : ℂ) := by
  unfold ginv; push_cast; rfl

theorem contra (F : ℂ → ℂ) (c : ℂ) (hc : ‖c‖ = 1) (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
    (hF : AnalyticOnNhd ℂ F (openAnnulus 4))
    (hE : ∀ z ∈ innerBand d, F (phi z) = c * z) : False := by
  -- base point
  set w₀ : ℂ := ((-(1 + d/4) : ℝ) : ℂ) with hw₀
  have hw₀H : w₀ ∈ H := by
    refine ⟨?_, ?_⟩
    · have : w₀ + 2 = (((1 - d/4) : ℝ) : ℂ) := by rw [hw₀]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · rw [hw₀, Complex.ofReal_re]; linarith
  have hg₀ : ginv w₀ = (((-(4 + 2*d)/(4 - d)) : ℝ) : ℂ) := by
    rw [hw₀, ginv_real _ (by linarith)]
    congr 1
    field_simp
    ring
  have hg₀n : ‖ginv w₀‖ = (4 + 2*d)/(4 - d) := by
    rw [hg₀, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_pos (by apply div_pos <;> linarith)]
  have hU : IsOpen {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 1 + d} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hgw : ginv w₀ ∈ {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 1 + d} := by
    show 1 < ‖ginv w₀‖ ∧ ‖ginv w₀‖ < 1 + d
    rw [hg₀n, one_lt_div (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> nlinarith
  have hev : F =ᶠ[𝓝 w₀] fun w => c * ginv w := by
    have h1 := (ginv_analytic (H_ne hw₀H)).continuousAt.preimage_mem_nhds (hU.mem_nhds hgw)
    have h2 : {w : ℂ | w ≠ -2} ∈ 𝓝 w₀ := isOpen_ne.mem_nhds (H_ne hw₀H)
    filter_upwards [h1, h2] with w hw1 hw2
    have := hE (ginv w) ⟨hw1.1.le, hw1.2.le⟩
    rwa [phi_ginv hw2] at this
  have hga : AnalyticOnNhd ℂ (fun w => c * ginv w) H := fun w hw =>
    analyticAt_const.mul (ginv_analytic (H_ne hw))
  have hEq := (hF.mono H_sub).eqOn_of_preconnected_of_eventuallyEq hga H_pre hw₀H hev
  -- blow up near -2
  have hm2 : (-2 : ℂ) ∈ openAnnulus 4 := by
    constructor <;> norm_num
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.mp (hF _ hm2).continuousAt 1 one_pos
  set M := ‖F (-2)‖ + 1 with hM
  have hMpos : 0 < M := by positivity
  set s := min (1/2) (min (δ/2) (1/M)) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1/2 := min_le_left _ _
  have hs2 : s ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs3 : s ≤ 1/M := (min_le_right _ _).trans (min_le_right _ _)
  set w : ℂ := ((-2 + s : ℝ) : ℂ) with hw
  have hwd : dist w (-2) < δ := by
    rw [dist_eq_norm, hw]
    have : (((-2 + s : ℝ) : ℂ) - -2) = ((s : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    linarith
  have hwH : w ∈ H := by
    refine ⟨?_, ?_⟩
    · have : w + 2 = ((s : ℝ) : ℂ) := by rw [hw]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      linarith
    · rw [hw, Complex.ofReal_re]; linarith
  have hFw : ‖F w‖ < M := by
    have := hδF hwd
    rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' (F w) (F (-2))
    linarith
  have hgw' : ginv w = (((2*s - 3)/s : ℝ) : ℂ) := by
    rw [hw, ginv_real _ (by linarith)]
    congr 1
    rw [div_eq_div_iff (by linarith) hs0.ne']
    ring
  have hnorm : ‖F w‖ = (3 - 2*s)/s := by
    rw [hEq hwH, norm_mul, hc, one_mul, hgw', Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by apply div_neg_of_neg_of_pos <;> linarith), ← neg_div]
    congr 1
    ring
  have hbig : M ≤ (3 - 2*s)/s := by
    rw [le_div_iff₀ hs0]
    have : s * M ≤ 1 := by
      rw [le_div_iff₀ hMpos] at hs3; linarith
    nlinarith
  linarith

theorem disproof412559 : ¬ (∀ R : ℝ, 1 < R → ∀ A : MarkedAnnulus R,
    ∃ (S : ℝ) (_ : 1 < S) (B : MarkedAnnulus S), Concentric B ∧ CollarEquivalent A B) := by
  intro h
  obtain ⟨S, -, B, ⟨c, b, hc, -, hBin, -⟩, F, G, -, -, -, -, -, -, -, hF, -, d, hd, hdA, -,
    hdB, -, hFin, -⟩ := h 4 (by norm_num) bad
  have hdA' : d ≤ 1/20 := hdA
  refine contra F c hc d hd (by linarith) hF ?_
  intro z hz
  have h1 := hFin hz
  have h2 := hBin ⟨hz.1, hz.2.trans (by linarith)⟩
  simp only [Function.comp] at h1 h2
  rw [← h2]
  exact h1

end OMA.X274w2D

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412559.main) :=
  OMA.X274w2D.disproof412559
