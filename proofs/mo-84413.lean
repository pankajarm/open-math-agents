import OMAStatements.S_mo_84413
import Mathlib

open Filter Topology Set
open OMA.S_mo_84413

namespace OMA_H_S

lemma nexp (r : ℝ) (z : ℂ) (a : ℂ) : ‖Complex.exp (r * z) * a‖ = Real.exp (r * z.re) * ‖a‖ := by
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]

lemma PL (r C B : ℝ) (f : ℂ → ℂ) (hc : ContinuousOn f strip) (hd : DifferentiableOn ℂ f interiorStrip)
    (hC : 0 ≤ C) (hg : ∀ z ∈ strip, ‖f z‖ ≤ C * (1 + ‖z‖))
    (he : ∀ z, edge z → Real.exp (r * z.re) * ‖f z‖ ≤ B) :
    ∀ z ∈ strip, Real.exp (r * z.re) * ‖f z‖ ≤ B := by
  intro z hz
  have hcl : closure (Complex.re ⁻¹' Ioo (0:ℝ) 1) ⊆ strip :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage Complex.continuous_re)
  have hE : Differentiable ℂ (fun w : ℂ => Complex.exp (r * w)) := by fun_prop
  have := PhragmenLindelof.vertical_strip (a := 0) (b := 1) (C := B) (z := z)
    (f := fun w => Complex.exp (r * w) * f w)
    ⟨hE.differentiableOn.mul hd, hE.continuous.continuousOn.mul (hc.mono hcl)⟩
    ⟨1, by simpa using (by linarith [Real.pi_gt_three] : (1:ℝ) < Real.pi), 1, by
      apply Asymptotics.IsBigO.of_bound (Real.exp |r| * C * 2)
      refine eventually_inf_principal.2 (Eventually.of_forall fun w hw => ?_)
      have hw' : w.re ∈ Ioo (0:ℝ) 1 := hw
      rw [nexp, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul, one_mul]
      have h1 : Real.exp (r * w.re) ≤ Real.exp |r| := by
        apply Real.exp_le_exp.2
        calc r * w.re ≤ |r| * w.re := mul_le_mul_of_nonneg_right (le_abs_self _) hw'.1.le
          _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left hw'.2.le (abs_nonneg _)
          _ = |r| := mul_one _
      have h2 : 1 + ‖w‖ ≤ 2 * Real.exp (Real.exp |w.im|) := by
        have := Complex.norm_le_abs_re_add_abs_im w
        rw [abs_of_pos hw'.1] at this
        have a1 := Real.add_one_le_exp |w.im|
        have a2 := Real.add_one_le_exp (Real.exp |w.im|)
        linarith [hw'.2, abs_nonneg w.im]
      have h3 := hg w (show w.re ∈ Icc (0:ℝ) 1 from Ioo_subset_Icc_self hw')
      calc Real.exp (r * w.re) * ‖f w‖ ≤ Real.exp |r| * (C * (2 * Real.exp (Real.exp |w.im|))) :=
            mul_le_mul h1 (h3.trans (mul_le_mul_of_nonneg_left h2 hC)) (norm_nonneg _) (Real.exp_nonneg _)
        _ = _ := by ring⟩
    (fun w hw => by rw [nexp]; exact he w (Or.inl hw))
    (fun w hw => by rw [nexp]; exact he w (Or.inr hw))
    hz.1 hz.2
  rwa [nexp] at this

lemma slide_mem {z : ℂ} {h : ℝ} (hz : z ∈ strip) : slide z h ∈ strip := by
  simpa [strip, slide] using hz

lemma slide_int {z : ℂ} {h : ℝ} (hz : z ∈ interiorStrip) : slide z h ∈ interiorStrip := by
  simpa [interiorStrip, slide] using hz

lemma cdiff {f : ℂ → ℂ} (hc : ContinuousOn f strip) (hd : DifferentiableOn ℂ f interiorStrip)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ z ∈ strip, ‖f z‖ ≤ C * (1 + ‖z‖)) (h : ℝ) :
    ContinuousOn (fun z => f (slide z h) - f z) strip ∧
    DifferentiableOn ℂ (fun z => f (slide z h) - f z) interiorStrip ∧
    0 ≤ C * (2 + |h|) ∧ ∀ z ∈ strip, ‖f (slide z h) - f z‖ ≤ C * (2 + |h|) * (1 + ‖z‖) := by
  have hs : Differentiable ℂ (fun z => slide z h) := by unfold slide; fun_prop
  refine ⟨(hc.comp hs.continuous.continuousOn (fun z hz => slide_mem hz)).sub hc,
    (hd.comp hs.differentiableOn (fun z hz => slide_int hz)).sub hd,
    mul_nonneg hC (by positivity), fun z hz => ?_⟩
  have h1 := hg _ (slide_mem (h := h) hz)
  have h2 := hg z hz
  have h3 : ‖slide z h‖ ≤ ‖z‖ + |h| := by
    unfold slide
    refine (norm_add_le _ _).trans ?_
    simp
  refine (norm_sub_le _ _).trans ?_
  have h4 : C * (1 + ‖slide z h‖) ≤ C * (1 + ‖z‖ + |h|) := mul_le_mul_of_nonneg_left (by linarith) hC
  have h5 : 0 ≤ C * |h| * ‖z‖ := by positivity
  nlinarith

lemma coord {G : ℂ → SeqSpace} (hG : Regular G) (n : ℕ) :
    ContinuousOn (fun z => G z n) strip ∧ DifferentiableOn ℂ (fun z => G z n) interiorStrip ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip, ‖G z n‖ ≤ C * (1 + ‖z‖) := by
  obtain ⟨C, hC, h⟩ := hG.growth
  refine ⟨((BoundedContinuousFunction.evalCLM ℂ n : SeqSpace →L[ℂ] ℂ)).continuous.comp_continuousOn hG.cont,
    ((BoundedContinuousFunction.evalCLM ℂ n : SeqSpace →L[ℂ] ℂ)).differentiable.comp_differentiableOn hG.diff,
    C, hC, fun z hz => ((G z).norm_coe_le_norm n).trans (h z hz)⟩

lemma dbound {g : ℂ → ℂ} {d z : ℂ} {c M : ℝ} (hc : 0 ≤ c) (hd : HasDerivAt g d z)
    (h : ∀ k : ℝ, c * ‖g (slide z k) - g z‖ ≤ M * |k|) : c * ‖d‖ ≤ M := by
  have h1 : HasDerivAt (fun k : ℝ => g (slide z k)) (d * Complex.I) 0 := by
    have a : HasDerivAt (fun w : ℂ => g (z + Complex.I * w)) (d * Complex.I) ((0:ℝ):ℂ) := by
      have b : HasDerivAt (fun w : ℂ => z + Complex.I * w) Complex.I ((0:ℝ):ℂ) := by
        simpa using ((hasDerivAt_id ((0:ℝ):ℂ)).const_mul Complex.I).const_add z
      have hd' : HasDerivAt g d (z + Complex.I * ((0:ℝ):ℂ)) := by simpa using hd
      exact HasDerivAt.comp (h := fun w : ℂ => z + Complex.I * w) ((0:ℝ):ℂ) hd' b
    exact a.comp_ofReal
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).norm.const_mul c
  have h3 : ‖d * Complex.I‖ = ‖d‖ := by simp
  rw [h3] at h2
  refine le_of_tendsto h2 (eventually_nhdsWithin_of_forall fun k hk => ?_)
  have hk' : 0 < |k| := abs_pos.2 hk
  have e : slide z 0 = z := by simp [slide]
  rw [slope_def_module, e, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs,
    show c * (|k|⁻¹ * ‖g (slide z k) - g z‖) = (c * ‖g (slide z k) - g z‖) / |k| by ring,
    div_le_iff₀ hk']
  exact h k

lemma lip {φ : ℂ → ℂ} {θ B : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hd : DifferentiableOn ℂ φ interiorStrip)
    (hb : ∀ z ∈ interiorStrip, ‖φ z‖ ≤ B) (h : ℝ) (hh : |h| < min θ (1-θ) / 2) :
    ‖φ (slide θ h) - φ θ‖ ≤ B / (min θ (1-θ) / 2) * |h| := by
  set δ := min θ (1-θ) / 2 with hδ
  have hδ0 : 0 < δ := by
    have := lt_min hθ.1 (sub_pos.2 hθ.2)
    positivity
  have h1 : 2 * δ ≤ θ := by have := min_le_left θ (1-θ); linarith
  have h2 : 2 * δ ≤ 1 - θ := by have := min_le_right θ (1-θ); linarith
  have hopen : IsOpen interiorStrip := isOpen_Ioo.preimage Complex.continuous_re
  have key : ∀ w ∈ Metric.ball (θ:ℂ) δ, ∀ v ∈ Metric.closedBall w δ, v ∈ interiorStrip := by
    intro w hw v hv
    have a : ‖v - θ‖ < 2 * δ := by
      rw [← dist_eq_norm]
      have := dist_triangle v w θ
      rw [Metric.mem_ball] at hw
      rw [Metric.mem_closedBall] at hv
      linarith
    have b := (Complex.abs_re_le_norm (v - θ)).trans_lt a
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at b
    exact ⟨by linarith, by linarith⟩
  have hdiff : ∀ w ∈ Metric.ball (θ:ℂ) δ, DifferentiableAt ℂ φ w := fun w hw =>
    hd.differentiableAt (hopen.mem_nhds (key w hw w (Metric.mem_closedBall_self hδ0.le)))
  have hder : ∀ w ∈ Metric.ball (θ:ℂ) δ, ‖deriv φ w‖ ≤ B / δ := by
    intro w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ0
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball w hδ0.ne']
      exact hd.mono (key w hw)
    · exact fun v hv => hb v (key w hw v (Metric.sphere_subset_closedBall hv))
  have e : slide θ h - (θ:ℂ) = Complex.I * h := by simp [slide]
  have := (convex_ball (θ:ℂ) δ).norm_image_sub_le_of_norm_deriv_le hdiff hder
    (Metric.mem_ball_self hδ0) (show slide θ h ∈ Metric.ball (θ:ℂ) δ by
      rw [Metric.mem_ball, dist_eq_norm, e]; simpa using hh)
  rw [e] at this
  simpa using this

lemma osc {g : ℂ → ℂ} {θ B r : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hr : 0 < r)
    (hd : DifferentiableOn ℂ g interiorStrip)
    (hb : ∀ z ∈ interiorStrip, Real.exp (r * z.re) * ‖g z‖ ≤ B) (hh : Real.pi / r < min θ (1-θ) / 2) :
    2 * (Real.exp (r * θ) * ‖g θ‖) ≤
      Real.exp (r * θ) * ‖g (slide θ (Real.pi / r)) - g θ‖ + B / (min θ (1-θ) / 2) * (Real.pi / r) := by
  have hh0 : 0 ≤ Real.pi / r := div_nonneg Real.pi_nonneg hr.le
  have hE : Differentiable ℂ (fun w : ℂ => Complex.exp (r * w)) := by fun_prop
  have l := lip (φ := fun w => Complex.exp (r * w) * g w) (B := B) hθ (hE.differentiableOn.mul hd)
    (fun z hz => by rw [nexp]; exact hb z hz) (Real.pi / r) (by rwa [abs_of_nonneg hh0])
  rw [abs_of_nonneg hh0] at l
  have e : Complex.exp (r * slide θ (Real.pi / r)) = - Complex.exp (r * θ) := by
    have : (r:ℂ) * slide θ (Real.pi / r) = r * θ + Real.pi * Complex.I := by
      have : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      unfold slide
      push_cast
      field_simp
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have n1 : ∀ a : ℂ, ‖Complex.exp (r * θ) * a‖ = Real.exp (r * θ) * ‖a‖ := fun a => by
    rw [nexp, Complex.ofReal_re]
  set a := g (slide θ (Real.pi / r))
  set b := g θ
  set E := Complex.exp (r * θ) with hE'
  have l' : ‖E * (a + b)‖ ≤ B / (min θ (1-θ) / 2) * (Real.pi / r) := by
    have : ‖E * (a + b)‖ = ‖Complex.exp (r * slide θ (Real.pi / r)) * a - E * b‖ := by
      rw [e, ← norm_neg]; congr 1; ring
    rw [this]; exact l
  have t : ‖E * ((2:ℂ) * b)‖ ≤ ‖E * (a + b)‖ + ‖E * (a - b)‖ := by
    have : E * ((2:ℂ) * b) = E * (a + b) - E * (a - b) := by ring
    rw [this]; exact norm_sub_le _ _
  rw [n1, n1 (a - b), norm_mul (2:ℂ), Complex.norm_two] at t
  linarith

end OMA_H_S

open OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_84413.main := by
  intro r hr hrt θ hθ
  have hr0 : ∀ n, 0 < r n := fun n => lt_of_lt_of_le one_pos (hr n)
  have hθs : (θ:ℂ) ∈ strip := by simpa [strip] using Ioo_subset_Icc_self hθ
  have hθi : (θ:ℂ) ∈ interiorStrip := by simpa [interiorStrip] using hθ
  have hopen : IsOpen interiorStrip := isOpen_Ioo.preimage Complex.continuous_re
  set δ := min θ (1-θ) / 2 with hδ
  have hδ0 : 0 < δ := by
    have := lt_min hθ.1 (sub_pos.2 hθ.2)
    positivity
  have hsmall : Tendsto (fun n => Real.pi / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hrt
  have herr : ∀ B : ℝ, Tendsto (fun n => B / δ * (Real.pi / r n)) atTop (𝓝 0) := fun B => by
    simpa using hsmall.const_mul (B / δ)
  have equiv : ∀ (x : SeqSpace) (M A : ℝ), 0 ≤ M → 0 ≤ A →
      ((∃ G : ℂ → SeqSpace, Regular G ∧ LipBound r G M ∧ ShiftBound r G A ∧
          HasDerivAt G x (θ : ℂ)) ↔
       ((∀ n : ℕ, wt r θ n * ‖x n‖ ≤ M) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 2 * (wt r θ n * ‖x n‖) ≤ A + ε)) := by
    intro x M A hM hA
    have wθ : ∀ n, wt r θ n = Real.exp (r n * θ) := fun n => by simp [wt]
    constructor
    · rintro ⟨G, hG, hL, hS, hD⟩
      have hDn : ∀ n, HasDerivAt (fun z => G z n) (x n) θ := fun n =>
        ((BoundedContinuousFunction.evalCLM ℂ n : SeqSpace →L[ℂ] ℂ)).hasFDerivAt.comp_hasDerivAt (θ:ℂ) hD
      have inner : ∀ n, ∀ z ∈ strip, ∀ k : ℝ,
          Real.exp (r n * z.re) * ‖G (slide z k) n - G z n‖ ≤ M * |k| := by
        intro n z hz k
        obtain ⟨hc, hd, C, hC, hg⟩ := coord hG n
        obtain ⟨a, b, c, d⟩ := cdiff hc hd hC hg k
        exact PL (r n) _ _ _ a b c d (fun w hw => hL k w hw n) z hz
      have first : ∀ n, ∀ z ∈ interiorStrip, ∀ d, HasDerivAt (fun z => G z n) d z →
          Real.exp (r n * z.re) * ‖d‖ ≤ M := fun n z hz d hd =>
        dbound (Real.exp_nonneg _) hd (inner n z (show z.re ∈ Icc (0:ℝ) 1 from Ioo_subset_Icc_self hz))
      refine ⟨fun n => by simpa [wθ] using first n θ hθi _ (hDn n), fun ε hε => ?_⟩
      have hS' := hS (ε/2) (by positivity)
      have hh := hsmall.eventually hS'
      have h1 := hsmall.eventually (gt_mem_nhds hδ0)
      have h2 := (herr M).eventually (gt_mem_nhds (half_pos hε))
      have h3 := (herr M).eventually (gt_mem_nhds (half_pos hε))
      filter_upwards [hh, h1, h2] with n hn hn1 hn2
      obtain ⟨hc, hd, C, hC, hg⟩ := coord hG n
      set h := Real.pi / r n with hhdef
      obtain ⟨a, b, c, d⟩ := cdiff hc hd hC hg h
      have hdiffz : ∀ z ∈ interiorStrip, DifferentiableAt ℂ (fun z => G z n) z := fun z hz =>
        hd.differentiableAt (hopen.mem_nhds hz)
      have dd : HasDerivAt (fun z => G (slide z h) n - G z n)
          (deriv (fun z => G z n) (slide θ h) - x n) θ := by
        have s : HasDerivAt (fun z => slide z h) 1 (θ:ℂ) := by
          unfold slide; exact (hasDerivAt_id (θ:ℂ)).add_const _
        have p := (hdiffz _ (slide_int (h := h) hθi)).hasDerivAt.comp (θ:ℂ) s
        rw [mul_one] at p
        exact p.sub (hDn n)
      have second : Real.exp (r n * θ) * ‖deriv (fun z => G z n) (slide θ h) - x n‖ ≤ A + ε/2 := by
        refine dbound (Real.exp_nonneg _) dd (fun k => ?_)
        have := PL (r n) _ ((A + ε/2) * |k|) _ (cdiff a b c d k).1 (cdiff a b c d k).2.1
          (cdiff a b c d k).2.2.1 (cdiff a b c d k).2.2.2 (fun w hw => hn k w hw n) θ hθs
        simpa using this
      have e2 : Real.exp (r n * θ) * ‖G (slide θ h) n - G θ n‖ ≤ M * |h| := by
        simpa using inner n θ hθs h
      have hsl : (slide (θ:ℂ) h).re = θ := by simp [slide]
      have third := lip (φ := fun w => Complex.exp (r n * w) * deriv (fun z => G z n) w) (B := M) hθ
        ((by fun_prop : Differentiable ℂ (fun w : ℂ => Complex.exp (r n * w))).differentiableOn.mul
          (hd.deriv hopen))
        (fun z hz => by rw [nexp]; exact first n z hz _ (hdiffz z hz).hasDerivAt) h
        (by rw [abs_of_nonneg (div_nonneg Real.pi_nonneg (hr0 n).le)]; exact hn1)
      rw [abs_of_nonneg (div_nonneg Real.pi_nonneg (hr0 n).le), ← hδ] at third
      have e : Complex.exp (r n * slide θ h) = - Complex.exp (r n * θ) := by
        have : (r n:ℂ) * slide θ h = r n * θ + Real.pi * Complex.I := by
          have : (r n:ℂ) ≠ 0 := by exact_mod_cast (hr0 n).ne'
          rw [hhdef]
          unfold slide
          push_cast
          field_simp
        rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
      have dx : deriv (fun z => G z n) θ = x n := (hDn n).deriv
      rw [e, dx] at third
      set y := deriv (fun z => G z n) (slide θ h)
      set E := Complex.exp (r n * θ) with hE
      have n1 : ∀ a : ℂ, ‖E * a‖ = Real.exp (r n * θ) * ‖a‖ := fun a => by
        rw [hE, nexp, Complex.ofReal_re]
      have t : ‖E * ((2:ℂ) * x n)‖ ≤ ‖-E * y - E * x n‖ + ‖E * (y - x n)‖ := by
        have : E * ((2:ℂ) * x n) = -(-E * y - E * x n) - E * (y - x n) := by ring
        rw [this]
        exact (norm_sub_le _ _).trans (by rw [norm_neg])
      rw [n1, n1 (y - x n), norm_mul (2:ℂ), Complex.norm_two] at t
      rw [wθ]
      linarith
    · rintro ⟨h1, h2⟩
      let c : ℕ → ℂ → ℂ := fun n z => -(x n) * Complex.exp (-(r n) * (z - θ)) / (r n)
      have nD : ∀ n (z : ℂ), ‖x n * Complex.exp (-(r n) * (z - θ))‖
          = (Real.exp (r n * θ) * ‖x n‖) * Real.exp (-(r n * z.re)) := fun n z => by
        rw [norm_mul, Complex.norm_exp]
        have : (-(r n:ℂ) * (z - θ)).re = r n * θ + -(r n * z.re) := by
          simp [Complex.mul_re]; ring
        rw [this, Real.exp_add]; ring
      have nc : ∀ n (z : ℂ), ‖c n z‖ = (Real.exp (r n * θ) * ‖x n‖) * Real.exp (-(r n * z.re)) / r n := by
        intro n z
        simp only [c]
        rw [norm_div, neg_mul, norm_neg, nD, Complex.norm_real, Real.norm_of_nonneg (hr0 n).le]
      have h1' : ∀ n, Real.exp (r n * θ) * ‖x n‖ ≤ M := fun n => by simpa [wθ] using h1 n
      have le1 : ∀ n (z : ℂ), 0 ≤ z.re → Real.exp (-(r n * z.re)) ≤ 1 := fun n z hz => by
        rw [Real.exp_le_one_iff]; have := mul_nonneg (hr0 n).le hz; linarith
      have cb : ∀ n (z : ℂ), z ∈ strip → ‖c n z‖ ≤ M := by
        intro n z hz
        rw [nc, div_le_iff₀ (hr0 n)]
        exact mul_le_mul (h1' n) ((le1 n z hz.1).trans (hr n)) (Real.exp_nonneg _) hM
      classical
      let G : ℂ → SeqSpace := fun z =>
        if hz : 0 ≤ z.re then BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => c n z) M
          (fun n => by
            rw [nc, div_le_iff₀ (hr0 n)]
            exact mul_le_mul (h1' n) ((le1 n z hz).trans (hr n)) (Real.exp_nonneg _) hM)
        else 0
      have Gv : ∀ z : ℂ, 0 ≤ z.re → ∀ n, G z n = c n z := fun z hz n => by
        simp only [G, dif_pos hz]; rfl
      have cd : ∀ n (z : ℂ), HasDerivAt (c n) (x n * Complex.exp (-(r n) * (z - θ))) z := by
        intro n z
        have : (r n:ℂ) ≠ 0 := by exact_mod_cast (hr0 n).ne'
        have := ((((hasDerivAt_id z).sub_const (θ:ℂ)).const_mul (-(r n:ℂ))).cexp.const_mul (-(x n))).div_const (r n:ℂ)
        refine this.congr_deriv ?_
        simp only [id]
        field_simp
      have dle : ∀ n (z : ℂ), 0 ≤ z.re → ‖x n * Complex.exp (-(r n) * (z - θ))‖ ≤ M := fun n z hz => by
        rw [nD]
        exact (mul_le_mul (h1' n) (le1 n z hz) (Real.exp_nonneg _) hM).trans_eq (mul_one _)
      have GD : ∀ z : ℂ, 0 < z.re → ∀ D : SeqSpace, (∀ n, D n = x n * Complex.exp (-(r n) * (z - θ))) →
          HasDerivAt G D z := by
        intro z hz D hD
        rw [hasDerivAt_iff_isLittleO]
        have hρ : 0 < z.re / 2 := by positivity
        refine Asymptotics.IsBigO.trans_isLittleO (g := fun w => ‖w - z‖^2) ?_
          (Asymptotics.isLittleO_pow_sub_sub z one_lt_two)
        apply Asymptotics.IsBigO.of_bound (M * (2 / z.re))
        filter_upwards [Metric.ball_mem_nhds z hρ] with w hw
        have re_pos : ∀ v ∈ Metric.ball z (z.re/2), z.re/2 ≤ v.re := by
          intro v hv
          rw [Metric.mem_ball, dist_eq_norm] at hv
          have := (Complex.abs_re_le_norm (v - z)).trans_lt hv
          rw [Complex.sub_re, abs_lt] at this
          linarith
        rw [norm_pow, norm_norm]
        rw [BoundedContinuousFunction.norm_le (by positivity)]
        intro n
        have hwre : 0 ≤ w.re := hρ.le.trans (re_pos w hw)
        simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul, Pi.sub_apply,
          Gv w hwre, Gv z hz.le, hD, smul_eq_mul]
        set K := M * (2 / z.re) with hK
        have hK0 : 0 ≤ K := by positivity
        have d2 : ∀ v ∈ Metric.ball z (z.re/2),
            ‖x n * Complex.exp (-(r n) * (v - θ)) - x n * Complex.exp (-(r n) * (z - θ))‖ ≤ K * ‖v - z‖ := by
          intro v hv
          refine (convex_ball z (z.re/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun v => x n * Complex.exp (-(r n) * (v - θ)))
            (f' := fun v => x n * Complex.exp (-(r n) * (v - θ)) * (-(r n))) (C := K)
            (fun u _ => ?_) (fun u hu => ?_) (Metric.mem_ball_self hρ) hv
          · have := (((hasDerivAt_id u).sub_const (θ:ℂ)).const_mul (-(r n:ℂ))).cexp.const_mul (x n)
            refine (this.congr_deriv ?_).hasDerivWithinAt
            simp only [id]; ring
          · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hr0 n).le, nD, mul_assoc]
            refine mul_le_mul (h1' n) ?_ (mul_nonneg (Real.exp_nonneg _) (hr0 n).le) hM
            have a := re_pos u hu
            rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
            have b := Real.add_one_le_exp (r n * u.re)
            have c' : r n * (z.re/2) ≤ r n * u.re := mul_le_mul_of_nonneg_left a (hr0 n).le
            rw [div_mul_eq_mul_div, le_div_iff₀ hz]
            linarith
        have := (convex_segment z w).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun v => c n v - v * (x n * Complex.exp (-(r n) * (z - θ))))
          (f' := fun v => x n * Complex.exp (-(r n) * (v - θ)) - x n * Complex.exp (-(r n) * (z - θ)))
          (C := K * ‖w - z‖)
          (fun u _ => by
            have := (cd n u).sub ((hasDerivAt_id u).mul_const (x n * Complex.exp (-(r n) * (z - θ))))
            rw [one_mul] at this
            exact this.hasDerivWithinAt)
          (fun u hu => by
            have hu' : u ∈ Metric.ball z (z.re/2) :=
              (convex_ball z (z.re/2)).segment_subset (Metric.mem_ball_self hρ) hw hu
            refine (d2 u hu').trans (mul_le_mul_of_nonneg_left ?_ hK0)
            exact norm_sub_le_of_mem_segment hu)
          (left_mem_segment ℝ z w) (right_mem_segment ℝ z w)
        refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
        congr 1; ring
      have Dmk : ∀ z : ℂ, 0 ≤ z.re → ∃ D : SeqSpace, ∀ n, D n = x n * Complex.exp (-(r n) * (z - θ)) :=
        fun z hz => ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
          (fun n => x n * Complex.exp (-(r n) * (z - θ))) M (fun n => dle n z hz), fun n => rfl⟩
      have Gsub : ∀ z w : ℂ, z ∈ strip → w ∈ strip → ‖G w - G z‖ ≤ M * ‖w - z‖ := by
        intro z w hz hw
        rw [BoundedContinuousFunction.norm_le (mul_nonneg hM (norm_nonneg _))]
        intro n
        rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, Gv w hw.1, Gv z hz.1]
        have cv : Convex ℝ strip := (convex_Icc (0:ℝ) 1).linear_preimage Complex.reLm
        exact cv.norm_image_sub_le_of_norm_hasDerivWithin_le (fun u _ => (cd n u).hasDerivWithinAt)
          (fun u hu => dle n u hu.1) hz hw
      refine ⟨G, ⟨?_, ?_, M, hM, ?_⟩, ?_, ?_, ?_⟩
      · refine (LipschitzOnWith.of_dist_le_mul (K := ⟨M, hM⟩) fun a ha b hb => ?_).continuousOn
        rw [dist_eq_norm, dist_eq_norm]
        exact Gsub b a hb ha
      · intro z hz
        obtain ⟨D, hD⟩ := Dmk z hz.1.le
        exact (GD z hz.1 D hD).differentiableAt.differentiableWithinAt
      · intro z hz
        have : ‖G z‖ ≤ M := by
          rw [BoundedContinuousFunction.norm_le hM]
          intro n
          rw [Gv z hz.1]; exact cb n z hz
        exact this.trans (le_mul_of_one_le_right hM (by linarith [norm_nonneg z]))
      · intro h z hz n
        have z0 : 0 ≤ z.re := by rcases hz with h' | h' <;> simp [h']
        have s0 : (slide z h).re = z.re := by simp [slide]
        unfold delta wt
        rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, Gv _ (s0 ▸ z0), Gv z z0]
        have k : ‖c n (slide z h) - c n z‖ ≤ (Real.exp (r n * θ) * ‖x n‖) * Real.exp (-(r n * z.re)) * |h| := by
          have e : c n (slide z h) - c n z = c n z * (Complex.exp (Complex.I * (-(r n * h) : ℝ)) - 1) := by
            have : Complex.exp (-(r n) * (slide z h - θ)) =
                Complex.exp (-(r n) * (z - θ)) * Complex.exp (Complex.I * (-(r n * h) : ℝ)) := by
              rw [← Complex.exp_add]; congr 1; unfold slide; push_cast; ring
            simp only [c]; rw [this]; ring
          rw [e, norm_mul, nc]
          have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(r n * h))
          rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (hr0 n)] at this
          refine (mul_le_mul_of_nonneg_left this (div_nonneg (by positivity) (hr0 n).le)).trans_eq ?_
          have := (hr0 n).ne'
          field_simp
        refine (mul_le_mul_of_nonneg_left k (Real.exp_nonneg _)).trans ?_
        have : Real.exp (r n * z.re) * Real.exp (-(r n * z.re)) = 1 := by
          rw [← Real.exp_add]; simp
        calc _ = (Real.exp (r n * z.re) * Real.exp (-(r n * z.re))) * ((Real.exp (r n * θ) * ‖x n‖) * |h|) := by ring
          _ ≤ M * |h| := by
            rw [this, one_mul]; exact mul_le_mul_of_nonneg_right (h1' n) (abs_nonneg _)
      · intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.1 (h2 ε hε)
        have fin : ∀ᶠ h : ℝ in 𝓝 0, ∀ n ∈ Finset.range N, M * (r n * |h|) ≤ A + ε := by
          rw [eventually_all_finset]
          intro n _
          have : Tendsto (fun h : ℝ => M * (r n * |h|)) (𝓝 0) (𝓝 (M * (r n * |(0:ℝ)|))) :=
            (Continuous.tendsto (by fun_prop) 0)
          rw [abs_zero, mul_zero, mul_zero] at this
          exact this.eventually (ge_mem_nhds (by linarith))
        filter_upwards [fin] with h hh
        intro k z hz n
        have z0 : 0 ≤ z.re := by rcases hz with h' | h' <;> simp [h']
        have s0 : ∀ (w : ℂ) (t : ℝ), (slide w t).re = w.re := fun w t => by simp [slide]
        unfold delta wt
        simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
        rw [Gv _ (by rw [s0, s0]; exact z0), Gv _ (by rw [s0]; exact z0), Gv _ (by rw [s0]; exact z0), Gv z z0]
        set u := Complex.exp (Complex.I * (-(r n * h) : ℝ)) - 1 with hu
        set v := Complex.exp (Complex.I * (-(r n * k) : ℝ)) - 1 with hv
        have sh : ∀ (w : ℂ) (t : ℝ), c n (slide w t) = c n w * Complex.exp (Complex.I * (-(r n * t) : ℝ)) := by
          intro w t
          have : Complex.exp (-(r n) * (slide w t - θ)) =
              Complex.exp (-(r n) * (w - θ)) * Complex.exp (Complex.I * (-(r n * t) : ℝ)) := by
            rw [← Complex.exp_add]; congr 1; unfold slide; push_cast; ring
          simp only [c]; rw [this]; ring
        have e : c n (slide (slide z k) h) - c n (slide z k) - (c n (slide z h) - c n z) = c n z * u * v := by
          rw [sh, sh, sh, hu, hv]; ring
        rw [e, norm_mul, norm_mul, nc]
        have bnd : ∀ t : ℝ, ‖Complex.exp (Complex.I * (-(r n * t) : ℝ)) - 1‖ ≤ r n * |t| := by
          intro t
          have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(r n * t))
          rwa [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (hr0 n)] at this
        have bv : ‖v‖ ≤ r n * |k| := bnd k
        have bu : (Real.exp (r n * θ) * ‖x n‖) * ‖u‖ ≤ A + ε := by
          by_cases hn : n < N
          · exact (mul_le_mul (h1' n) (bnd h) (norm_nonneg _) hM).trans (hh n (Finset.mem_range.2 hn))
          · have a := hN n (not_lt.1 hn)
            rw [wθ] at a
            have b : ‖u‖ ≤ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num
            refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
            linarith
        have : Real.exp (r n * z.re) * Real.exp (-(r n * z.re)) = 1 := by
          rw [← Real.exp_add]; simp
        have hrn := (hr0 n).ne'
        calc _ = (Real.exp (r n * z.re) * Real.exp (-(r n * z.re))) * ((Real.exp (r n * θ) * ‖x n‖) * ‖u‖) * (‖v‖ / r n) := by ring
          _ ≤ 1 * (A + ε) * |k| := by
            rw [this]
            refine mul_le_mul (by rw [one_mul, one_mul]; exact bu) ?_ (div_nonneg (norm_nonneg _) (hr0 n).le)
              (by linarith)
            rw [div_le_iff₀ (hr0 n), mul_comm]; exact bv
          _ = (A + ε) * |k| := by ring
      · obtain ⟨D, hD⟩ := Dmk θ hθi.1.le
        have : D = x := by
          ext n
          rw [hD]; simp
        exact this ▸ GD θ hθi.1 D hD
  refine ⟨equiv, ?_⟩
  have xn : ∀ n, ‖((Real.exp (-(r n * θ)) : ℝ) : ℂ)‖ = Real.exp (-(r n * θ)) := fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  let x : SeqSpace := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => ((Real.exp (-(r n * θ)) : ℝ) : ℂ)) 1 (fun n => by
      rw [xn, Real.exp_le_one_iff]; have := mul_nonneg (hr0 n).le hθ.1.le; linarith)
  have hx : ∀ n, wt r θ n * ‖x n‖ = 1 := fun n => by
    show Real.exp (r n * (θ:ℂ).re) * ‖((Real.exp (-(r n * θ)) : ℝ) : ℂ)‖ = 1
    rw [xn, Complex.ofReal_re, ← Real.exp_add]; simp
  refine ⟨x, hx, ?_, ?_⟩
  · exact (equiv x 1 2 zero_le_one zero_le_two).2 ⟨fun n => (hx n).le, fun ε hε =>
      Eventually.of_forall fun n => by rw [hx]; linarith⟩
  · rintro ⟨F, ⟨hF, ⟨M, hM, hV⟩, hU⟩, hFx⟩
    have hh := hsmall.eventually (hU (1/2) (by norm_num))
    have h1 := hsmall.eventually (gt_mem_nhds hδ0)
    have h2 := (herr M).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
    obtain ⟨n, ⟨hn, hn1⟩, hn2⟩ := ((hh.and h1).and h2).exists
    obtain ⟨hc, hd, C, hC, hg⟩ := coord hF n
    obtain ⟨a, b, c, d⟩ := cdiff hc hd hC hg (Real.pi / r n)
    have o := osc (g := fun z => F z n) (B := M) (r := r n) hθ (hr0 n) hd
      (fun z hz => PL (r n) C M _ hc hd hC hg (fun w hw => hV w hw n) z
        (show z.re ∈ Icc (0:ℝ) 1 from Ioo_subset_Icc_self hz)) hn1
    have s := PL (r n) _ (1/2) _ a b c d (fun w hw => hn w hw n) θ hθs
    rw [Complex.ofReal_re] at s
    have q : Real.exp (r n * θ) * ‖F θ n‖ = 1 := by
      rw [hFx]; simpa [wt] using hx n
    rw [← hδ, q] at o
    linarith
