import OMAStatements.S_mo_383425
import Mathlib

namespace OMA.W218.A
open MeasureTheory OMA.S_mo_383425

noncomputable def phi0 (z : E 1) : EReal := if (z 0).re < 0 then 0 else ⊤
noncomputable def uM (M : ℝ) (z : E 1) : EReal := ((M * max 0 (z 0).re : ℝ) : EReal)
def Om : Set (E 1) := Metric.ball 0 1

lemma norm1 (z : E 1) : ‖z‖ = ‖z 0‖ := by
  rw [EuclideanSpace.norm_eq]; simp

lemma fd (x w : E 1) : fderiv ℝ (fun z : E 1 => ‖z‖^2 - 1) x w = 2 * (inner ℝ x w) := by
  rw [fderiv_sub_const, fderiv_norm_sq_apply]; simp

lemma inn (x w : E 1) : inner ℝ x w = ((starRingEnd ℂ) (x 0) * w 0).re := by
  simp [PiLp.inner_apply, Complex.inner]; ring

lemma spd : IsStrictlyPseudoconvexDomain Om := by
  refine ⟨Metric.isOpen_ball, (convex_ball (0 : E 1) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩,
    Metric.isBounded_ball, fun z => ‖z‖^2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_, ?_⟩
  · ext z
    simp only [Om, mem_ball_zero_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  · intro z hz h
    simp only [Om] at hz
    rw [frontier_ball (0 : E 1) one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have := congrArg (fun L => L z) h
    simp only [fd, ContinuousLinearMap.zero_apply, real_inner_self_eq_norm_sq, hz] at this
    norm_num at this
  · intro z hz w hw h1 h2
    exfalso
    simp only [Om] at hz
    rw [frontier_ball (0 : E 1) one_ne_zero, mem_sphere_zero_iff_norm, norm1] at hz
    rw [fd, inn] at h1 h2
    have hI : (Complex.I • w) 0 = Complex.I * w 0 := by simp
    rw [hI] at h2
    have hn : (z 0).re * (z 0).re + (z 0).im * (z 0).im = 1 := by
      have := Complex.normSq_eq_norm_sq (z 0)
      rw [hz, Complex.normSq_apply] at this; linarith
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.I_re,
      Complex.I_im] at h1 h2
    have hc : (w 0).re = 0 := by linear_combination (z 0).re * h1 / 2 + (z 0).im * h2 / 2 - (w 0).re * hn
    have hd : (w 0).im = 0 := by linear_combination (z 0).im * h1 / 2 - (z 0).re * h2 / 2 - (w 0).im * hn
    have : w 0 = 0 := Complex.ext hc hd
    apply hw
    rw [← norm_eq_zero, norm1, this, norm_zero]

lemma cont0 : Continuous (fun z : E 1 => (z 0).re) :=
  Complex.continuous_re.comp (PiLp.continuous_apply 2 _ 0)

lemma psh (M : ℝ) (hM : 0 ≤ M) : IsPSH Om (uM M) := by
  refine ⟨fun z _ => EReal.coe_ne_top _, ?_, ?_⟩
  · exact (show Continuous (uM M) from continuous_coe_real_ereal.comp (continuous_const.mul
      (continuous_const.max cont0))).upperSemicontinuous.upperSemicontinuousOn _
  · intro z hz w hw
    set A := (z 0).re with hA
    let g : ℝ → ℝ := fun θ => M * max 0 (A + (Real.cos θ * (w 0).re - Real.sin θ * (w 0).im))
    have gnn : ∀ θ, 0 ≤ g θ := fun θ => mul_nonneg hM (le_max_left _ _)
    have gc : Continuous g := continuous_const.mul (continuous_const.max (continuous_const.add
      ((Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const))))
    have hg : ∀ θ : ℝ, uM M (z + Complex.exp (θ * Complex.I) • w) = (g θ : EReal) := by
      intro θ
      simp [uM, g, A, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    unfold circleMean
    simp_rw [hg]
    have h1 : ∀ θ, (max (g θ : EReal) 0).toENNReal = ENNReal.ofReal (g θ) := by
      intro θ; rw [max_eq_left (by exact_mod_cast (gnn θ))]; rfl
    have h2 : ∀ θ, (max (-(g θ : EReal)) 0).toENNReal = 0 := by
      intro θ
      apply EReal.toENNReal_of_nonpos
      apply max_le _ le_rfl
      rw [EReal.neg_le, neg_zero]; exact_mod_cast gnn θ
    simp only [h1, h2, lintegral_const, zero_mul, ENNReal.zero_div, EReal.coe_ennreal_zero, sub_zero]
    by_cases hA0 : A ≤ 0
    · have : uM M z = 0 := by simp [uM, ← hA, max_eq_left hA0]
      rw [this]; exact EReal.coe_ennreal_nonneg _
    push_neg at hA0
    have key : ENNReal.ofReal (M * A) ≤
        (∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (g θ)) / ENNReal.ofReal (2 * Real.pi) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp [Real.pi_pos])) (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (by positivity),
        ← ofReal_integral_eq_lintegral_ofReal]
      · apply ENNReal.ofReal_le_ofReal
        have hi : ∫ θ in Set.Ioc 0 (2 * Real.pi),
            M * (A + (Real.cos θ * (w 0).re - Real.sin θ * (w 0).im)) = M * A * (2 * Real.pi) := by
          rw [← intervalIntegral.integral_of_le (by positivity)]
          simp only [mul_add, mul_sub]
          rw [intervalIntegral.integral_add, intervalIntegral.integral_sub]
          · simp only [intervalIntegral.integral_const, ← mul_assoc, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_mul_const, integral_cos, integral_sin]
            simp; ring
          all_goals first
            | exact intervalIntegrable_const
            | exact (Continuous.intervalIntegrable (by fun_prop) _ _)
        rw [← hi]
        apply setIntegral_mono
        · exact (Continuous.integrableOn_Ioc (by fun_prop))
        · exact gc.integrableOn_Ioc
        · intro θ
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) hM
      · exact gc.integrableOn_Ioc
      · exact Filter.Eventually.of_forall gnn
    have : uM M z = ((ENNReal.ofReal (M * A) : ENNReal) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
      simp [uM, ← hA, max_eq_right hA0.le]
    rw [this]
    exact_mod_cast key


lemma le_phi (M : ℝ) : ∀ y ∈ Om, uM M y ≤ phi0 y := by
  intro y _
  unfold phi0
  split_ifs with h
  · simp [uM, max_eq_left h.le]
  · exact le_top

lemma bdd (M : ℝ) (hM : 0 ≤ M) : ∃ K : ℝ, ∀ y ∈ Om, uM M y ≤ (K : EReal) := by
  refine ⟨M, fun y hy => ?_⟩
  simp only [Om, mem_ball_zero_iff] at hy
  have h1 : (y 0).re ≤ 1 := le_trans (Complex.re_le_norm _) (by rw [← norm1]; exact hy.le)
  have : M * max 0 (y 0).re ≤ M := by
    calc M * max 0 (y 0).re ≤ M * 1 := mul_le_mul_of_nonneg_left (max_le zero_le_one h1) hM
      _ = M := mul_one M
  simp only [uM]; exact_mod_cast this

lemma usc_phi : UpperSemicontinuousOn phi0 Om := by
  intro x _ y hy
  unfold phi0 at hy
  split_ifs at hy with hxr
  · have hop : IsOpen {z : E 1 | (z 0).re < 0} := isOpen_lt cont0 continuous_const
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hop.mem_nhds hxr] with z hz
    simp only [phi0] at hz ⊢
    rw [if_pos hz]; exact hy
  · exact absurd hy not_top_lt

lemma V0 : V Om phi0 0 ≤ 0 := by
  apply sSup_le
  rintro x ⟨u, ⟨hne, husc, hsmv⟩, hle, _, rfl⟩
  by_contra hpos
  push_neg at hpos
  have h0 : (0 : E 1) ∈ Om := Metric.mem_ball_self one_pos
  set a := (u 0).toReal with ha_def
  have hu0 : u 0 = (a : EReal) := (EReal.coe_toReal (hne 0 h0) (ne_bot_of_gt hpos)).symm
  have ha : 0 < a := by rw [hu0] at hpos; exact_mod_cast hpos
  have hlt : u 0 < ((3 * a / 2 : ℝ) : EReal) := by rw [hu0]; exact_mod_cast (by linarith)
  have hev := husc 0 h0 _ hlt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set r := min ε 1 / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by have := min_le_left ε 1; linarith
  have hr1 : r < 1 := by have := min_le_right ε 1; linarith
  set w : E 1 := EuclideanSpace.single 0 (r : ℂ) with hw
  have hwn : ‖w‖ = r := by simp [hw, abs_of_pos hr0]
  have hdisc : ∀ t : ℂ, ‖t‖ ≤ 1 → (0 : E 1) + t • w ∈ Om := by
    intro t ht
    simp only [Om, zero_add, mem_ball_zero_iff, norm_smul, hwn]
    nlinarith [norm_nonneg t]
  have hs := hsmv 0 h0 w hdisc
  set p : ℝ → E 1 := fun θ => (0 : E 1) + Complex.exp (θ * Complex.I) • w with hp
  have hpn : ∀ θ : ℝ, ‖p θ‖ = r := by
    intro θ; simp [hp, norm_smul, hwn, Complex.norm_exp_ofReal_mul_I]
  have hpre : ∀ θ : ℝ, (p θ 0).re = r * Real.cos θ := by
    intro θ; simp [hp, hw, Complex.mul_re, Complex.exp_ofReal_mul_I_re]; ring
  have hpOm : ∀ θ : ℝ, p θ ∈ Om := by
    intro θ; simp only [Om, mem_ball_zero_iff, hpn]; exact hr1
  set S : Set ℝ := Set.Ioo (Real.pi / 2) (3 * Real.pi / 2) with hS
  have hbound : ∀ θ : ℝ, (max (u (p θ)) 0).toENNReal ≤
      Sᶜ.indicator (fun _ => ENNReal.ofReal (3 * a / 2)) θ := by
    intro θ
    by_cases hθ : θ ∈ S
    · have hc : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2])
      have hre : (p θ 0).re < 0 := by rw [hpre]; exact mul_neg_of_pos_of_neg hr0 hc
      have : u (p θ) ≤ 0 := by
        have := hle (p θ) (hpOm θ); simp only [phi0, if_pos hre] at this; exact this
      rw [EReal.toENNReal_of_nonpos (max_le this le_rfl)]; exact bot_le
    · rw [Set.indicator_of_mem (show θ ∈ Sᶜ from hθ)]
      have hin : p θ ∈ Metric.ball (0 : E 1) ε ∩ Om := ⟨by rw [mem_ball_zero_iff, hpn]; exact hrε, hpOm θ⟩
      have hlt2 : u (p θ) < ((3 * a / 2 : ℝ) : EReal) := hball hin
      have : max (u (p θ)) 0 ≤ ((3 * a / 2 : ℝ) : EReal) :=
        max_le hlt2.le (by exact_mod_cast (by linarith : (0:ℝ) ≤ 3 * a / 2))
      exact (EReal.toENNReal_le_toENNReal this).trans_eq rfl
  have hmeas : MeasurableSet Sᶜ := measurableSet_Ioo.compl
  have hI : (∫⁻ θ in Set.Ioc 0 (2 * Real.pi), (max (u (p θ)) 0).toENNReal) ≤
      ENNReal.ofReal (3 * a / 4) * ENNReal.ofReal (2 * Real.pi) := by
    calc (∫⁻ θ in Set.Ioc 0 (2 * Real.pi), (max (u (p θ)) 0).toENNReal)
        ≤ ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), Sᶜ.indicator (fun _ => ENNReal.ofReal (3 * a / 2)) θ :=
          lintegral_mono hbound
      _ = ENNReal.ofReal (3 * a / 2) * volume (Sᶜ ∩ Set.Ioc 0 (2 * Real.pi)) := by
          rw [lintegral_indicator_const hmeas, Measure.restrict_apply hmeas]
      _ ≤ ENNReal.ofReal (3 * a / 2) * ENNReal.ofReal Real.pi := by
          gcongr
          calc volume (Sᶜ ∩ Set.Ioc 0 (2 * Real.pi))
              ≤ volume (Set.Ioc 0 (Real.pi / 2) ∪ Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) := by
                apply measure_mono
                intro θ ⟨h1, h2⟩
                simp only [hS, Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at h1
                rcases h1 with h1 | h1
                · left; exact ⟨h2.1, h1⟩
                · right; exact ⟨h1, h2.2⟩
            _ ≤ volume (Set.Ioc 0 (Real.pi / 2)) + volume (Set.Icc (3 * Real.pi / 2) (2 * Real.pi)) :=
                measure_union_le _ _
            _ = ENNReal.ofReal Real.pi := by
                rw [Real.volume_Ioc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith [Real.pi_pos])
                  (by linarith [Real.pi_pos])]
                congr 1; ring
      _ = ENNReal.ofReal (3 * a / 4) * ENNReal.ofReal (2 * Real.pi) := by
          rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
          congr 1; ring
  have hdiv : (∫⁻ θ in Set.Ioc 0 (2 * Real.pi), (max (u (p θ)) 0).toENNReal) /
      ENNReal.ofReal (2 * Real.pi) ≤ ENNReal.ofReal (3 * a / 4) :=
    ENNReal.div_le_of_le_mul hI
  have hcm : circleMean (fun θ : ℝ => u (p θ)) ≤ ((3 * a / 4 : ℝ) : EReal) := by
    unfold circleMean
    have e1 : (((ENNReal.ofReal (3 * a / 4)) : ENNReal) : EReal) = ((3 * a / 4 : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith)]
    calc _ ≤ ((((∫⁻ θ in Set.Ioc 0 (2 * Real.pi), (max (u (p θ)) 0).toENNReal) /
          ENNReal.ofReal (2 * Real.pi) : ENNReal)) : EReal) := by
            rw [sub_eq_add_neg]
            nth_rewrite 2 [← add_zero (((((∫⁻ θ in Set.Ioc 0 (2 * Real.pi), (max (u (p θ)) 0).toENNReal) /
              ENNReal.ofReal (2 * Real.pi) : ENNReal)) : EReal))]
            gcongr
            rw [EReal.neg_le, neg_zero]
            exact EReal.coe_ennreal_nonneg _
      _ ≤ (((ENNReal.ofReal (3 * a / 4)) : ENNReal) : EReal) := by exact_mod_cast hdiv
      _ = _ := e1
  have := hu0 ▸ hs.trans hcm
  have : a ≤ 3 * a / 4 := by exact_mod_cast this
  linarith

theorem dispA : ¬ (∀ (n : ℕ) (Ω : Set (E n)) (φ : E n → EReal),
    IsStrictlyPseudoconvexDomain Ω → UpperSemicontinuousOn φ Ω →
      UpperSemicontinuousOn (V Ω φ) Ω) := by
  intro h
  have hV := h 1 Om phi0 spd usc_phi
  have h0 : (0 : E 1) ∈ Om := Metric.mem_ball_self one_pos
  have hev := hV 0 h0 1 (lt_of_le_of_lt V0 (by exact_mod_cast zero_lt_one))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t := min ε 1 / 2 with ht
  have ht0 : 0 < t := by positivity
  have htε : t < ε := by have := min_le_left ε 1; linarith
  have ht1 : t < 1 := by have := min_le_right ε 1; linarith
  set ζ : E 1 := EuclideanSpace.single 0 (t : ℂ) with hζ
  have hζn : ‖ζ‖ = t := by simp [hζ, abs_of_pos ht0]
  have hζOm : ζ ∈ Om := by simp only [Om, mem_ball_zero_iff, hζn]; exact ht1
  have hlt : V Om phi0 ζ < 1 := hball ⟨by rw [mem_ball_zero_iff, hζn]; exact htε, hζOm⟩
  have hM : (0 : ℝ) ≤ 2 / t := by positivity
  have hge : uM (2 / t) ζ ≤ V Om phi0 ζ :=
    le_sSup ⟨uM (2 / t), psh _ hM, le_phi _, bdd _ hM, rfl⟩
  have hval : uM (2 / t) ζ = ((2 : ℝ) : EReal) := by
    simp only [uM, hζ]
    congr 1
    simp [max_eq_right ht0.le]
    field_simp
  rw [hval] at hge
  have : ((2 : ℝ) : EReal) < 1 := hge.trans_lt hlt
  have : (2 : ℝ) < 1 := by exact_mod_cast this
  linarith

end OMA.W218.A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383425.main) := OMA.W218.A.dispA
