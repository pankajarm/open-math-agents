import OMAStatements.S_mo_31480_c2
import Mathlib

namespace P31480
open OMA.S_mo_31480_c2 Filter Topology

/-- `log|z|` -/
noncomputable def L (z : ℂ) : ℝ := Real.log ‖z‖

lemma cn {z : ℂ} (hz : z ≠ 0) : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz

/-- the point with direction `z/|z|` and `log| | = y` -/
noncomputable def pt (z : ℂ) (y : ℝ) : ℂ := z / ‖z‖ * (Real.exp y : ℝ)

lemma nu {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

lemma npt {z : ℂ} (hz : z ≠ 0) (y : ℝ) : ‖pt z y‖ = Real.exp y := by
  rw [pt, norm_mul, nu hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma pt_ne {z : ℂ} (hz : z ≠ 0) (y : ℝ) : pt z y ≠ 0 := by
  rw [← norm_ne_zero_iff, npt hz]; exact (Real.exp_pos _).ne'

lemma L_pt {z : ℂ} (hz : z ≠ 0) (y : ℝ) : L (pt z y) = y := by rw [L, npt hz, Real.log_exp]

lemma dir_pt {z : ℂ} (hz : z ≠ 0) (y : ℝ) : pt z y / ‖pt z y‖ = z / ‖z‖ := by
  rw [npt hz, pt, mul_div_assoc, div_self, mul_one]
  exact_mod_cast (Real.exp_pos _).ne'

lemma pt_L {z : ℂ} (hz : z ≠ 0) : pt z (L z) = z := by
  rw [pt, L, Real.exp_log (norm_pos_iff.2 hz), div_mul_cancel₀ _ (cn hz)]

lemma pt_pt {z : ℂ} (hz : z ≠ 0) (y y' : ℝ) : pt (pt z y) y' = pt z y' := by
  rw [pt, dir_pt hz]; rfl

lemma nflow (β t : ℝ) {z : ℂ} (hz : z ≠ 0) : ‖flow β t z‖ = Real.exp (L z * Real.exp (β * t)) := by
  rw [flow, norm_mul, norm_mul, nu hz, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]; rfl

lemma flow_ne (β t : ℝ) {z : ℂ} (hz : z ≠ 0) : flow β t z ≠ 0 := by
  rw [← norm_ne_zero_iff, nflow β t hz]; exact (Real.exp_pos _).ne'

lemma L_flow (β t : ℝ) {z : ℂ} (hz : z ≠ 0) : L (flow β t z) = L z * Real.exp (β * t) := by
  rw [L, nflow β t hz, Real.log_exp]

lemma dir_flow (β t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    flow β t z / ‖flow β t z‖ = z / ‖z‖ * Complex.exp (t * Complex.I) := by
  rw [nflow β t hz]
  have h : ((Real.exp (L z * Real.exp (β * t)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [flow, ← L, mul_div_assoc, div_self h, mul_one]

lemma eq_of {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h1 : z / ‖z‖ = w / ‖w‖) (h2 : L z = L w) : z = w := by
  rw [← pt_L hz, ← pt_L hw, pt, pt, h1, h2]

lemma cont_dir : ContinuousOn (fun z : ℂ => z / (‖z‖ : ℂ)) {0}ᶜ :=
  continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn (fun _ hz => cn hz)

lemma cont_L : ContinuousOn L {0}ᶜ :=
  continuous_norm.continuousOn.log (fun _ hz => norm_ne_zero_iff.2 hz)

lemma cont_pt {φ : ℝ → ℝ} (h : Continuous φ) : ContinuousOn (fun z => pt z (φ (L z))) {0}ᶜ := by
  unfold pt
  exact cont_dir.mul ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp h)).comp_continuousOn cont_L)

noncomputable def sq (y : ℝ) : ℝ := y * |y|
noncomputable def rt (y : ℝ) : ℝ := √y - √(-y)

lemma rt_sq (y : ℝ) : rt (sq y) = y := by
  unfold rt sq
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, Real.sqrt_mul_self h, Real.sqrt_eq_zero_of_nonpos (by nlinarith)]; ring
  · rw [abs_of_nonpos h, Real.sqrt_eq_zero_of_nonpos (by nlinarith), show -(y * -y) = -y * -y by ring,
      Real.sqrt_mul_self (by linarith)]; ring

lemma sq_rt (y : ℝ) : sq (rt y) = y := by
  unfold rt sq
  rcases le_total 0 y with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith : -y ≤ 0), sub_zero, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.mul_self_sqrt h]
  · rw [Real.sqrt_eq_zero_of_nonpos h, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul,
      Real.mul_self_sqrt (by linarith)]; ring

lemma homeo : ∃ H K : ℂ → ℂ, Takes 1 2 H K ∧ ContinuousOn H {0}ᶜ ∧ ContinuousOn K {0}ᶜ := by
  have hH : ∀ z ≠ 0, pt (pt z (sq (L z))) (rt (L (pt z (sq (L z))))) = z := by
    intro z hz; rw [L_pt hz, pt_pt hz, rt_sq, pt_L hz]
  have hK : ∀ z ≠ 0, pt (pt z (rt (L z))) (sq (L (pt z (rt (L z))))) = z := by
    intro z hz; rw [L_pt hz, pt_pt hz, sq_rt, pt_L hz]
  have key : ∀ z ≠ 0, ∀ t : ℝ, pt (flow 1 t z) (sq (L (flow 1 t z))) = flow 2 t (pt z (sq (L z))) := by
    intro z hz t
    refine eq_of (pt_ne (flow_ne 1 t hz) _) (flow_ne 2 t (pt_ne hz _)) ?_ ?_
    · rw [dir_pt (flow_ne 1 t hz), dir_flow 1 t hz, dir_flow 2 t (pt_ne hz _), dir_pt hz]
    · rw [L_pt (flow_ne 1 t hz), L_flow 1 t hz, L_flow 2 t (pt_ne hz _), L_pt hz]
      unfold sq
      rw [abs_mul, abs_of_pos (Real.exp_pos _), show (2 : ℝ) * t = 1 * t + 1 * t by ring, Real.exp_add]; ring
  refine ⟨fun z => pt z (sq (L z)), fun z => pt z (rt (L z)), ⟨fun z hz => ⟨pt_ne hz _, hH z hz⟩,
    fun z hz => ⟨pt_ne hz _, hK z hz⟩, fun z hz w hw => ⟨?_, ?_⟩⟩, cont_pt (by unfold sq; fun_prop),
    cont_pt (by unfold rt; fun_prop)⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, key z hz t⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    simp only at ht
    rw [← key z hz t] at ht
    rw [← hH w hw, ht, hH _ (flow_ne 1 t hz)]

/-- the points `exp(s)` of the positive real axis -/
noncomputable def e (s : ℝ) : ℂ := (Real.exp s : ℝ)

lemma e_ne (s : ℝ) : e s ≠ 0 := by unfold e; exact_mod_cast (Real.exp_pos s).ne'
lemma L_e (s : ℝ) : L (e s) = s := by
  rw [L, e, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
lemma dir_e (s : ℝ) : e s / ‖e s‖ = 1 := by
  rw [show ‖e s‖ = Real.exp s by rw [e, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]]
  exact div_self (e_ne s)

/-- the sequence `y_k = exp(-2πk)` -/
noncomputable def y (k : ℕ) : ℝ := Real.exp (-(2 * Real.pi * k))

lemma y_tendsto : Tendsto y atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)

lemma e_y (j k : ℕ) : e (y (j + k)) = flow 1 (-(2 * Real.pi * k)) (e (y j)) := by
  refine eq_of (e_ne _) (flow_ne _ _ (e_ne _)) ?_ ?_
  · rw [dir_flow _ _ (e_ne _), dir_e, dir_e, one_mul]
    rw [eq_comm, Complex.exp_eq_one_iff]
    exact ⟨-k, by push_cast; ring⟩
  · rw [L_flow _ _ (e_ne _), L_e, L_e, y, y, ← Real.exp_add]; congr 1; push_cast; ring

lemma no_diffeo : ¬ ∃ H K : ℂ → ℂ, Takes 1 2 H K ∧ DifferentiableOn ℝ H {0}ᶜ ∧ DifferentiableOn ℝ K {0}ᶜ := by
  rintro ⟨H, K, ⟨hH, hK, hL⟩, dH, dK⟩
  have op : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have e0 : e 0 = 1 := by simp [e]
  have H1 : H 1 ≠ 0 := (hH 1 one_ne_zero).1
  have He : ∀ s, H (e s) ≠ 0 := fun s => (hH _ (e_ne s)).1
  have dH1 : DifferentiableAt ℝ H 1 := dH.differentiableAt (op.mem_nhds one_ne_zero)
  have dLat : ∀ z ≠ 0, DifferentiableAt ℝ L z := fun z hz =>
    ((differentiableAt_id (𝕜 := ℝ)).norm ℝ hz).log (norm_ne_zero_iff.2 hz)
  have dg : DifferentiableAt ℝ (fun z => L (H z)) 1 := (dLat _ H1).comp (1 : ℂ) dH1
  have de : HasDerivAt e 1 0 := by
    have := (Real.hasDerivAt_exp 0).ofReal_comp
    rw [Real.exp_zero, Complex.ofReal_one] at this
    exact this
  have ce : Tendsto (fun k => e (y k)) atTop (𝓝 1) := by
    have := de.continuousAt.tendsto
    rw [e0] at this
    exact this.comp y_tendsto
  have cHe : Tendsto (fun k => H (e (y k))) atTop (𝓝 (H 1)) := dH1.continuousAt.tendsto.comp ce
  have cgk : Tendsto (fun k => L (H (e (y k)))) atTop (𝓝 (L (H 1))) := dg.continuousAt.tendsto.comp ce
  -- the circle is mapped into the circle
  have g1 : L (H 1) = 0 := by
    by_contra hne
    have h : ∀ k : ℕ, ∃ t : ℝ, H (e (y k)) = flow 2 t (H (e (y 0))) := fun k =>
      (hL _ (e_ne _) _ (e_ne _)).1 ⟨_, by have := e_y 0 k; rwa [zero_add] at this⟩
    choose T hT using h
    have hg : ∀ k, L (H (e (y k))) = L (H (e (y 0))) * Real.exp (2 * T k) := fun k => by
      rw [hT k, L_flow _ _ (He _)]
    have g0 : L (H (e (y 0))) ≠ 0 := by
      intro h0
      have h := cgk.congr hg
      simp only [h0, zero_mul] at h
      exact hne (tendsto_nhds_unique h tendsto_const_nhds)
    have h1 : Tendsto (fun k => Real.exp (2 * T k)) atTop (𝓝 (L (H 1) / L (H (e (y 0))))) := by
      refine (cgk.div_const _).congr fun k => ?_
      rw [hg k, mul_div_cancel_left₀ _ g0]
    have h2 : Tendsto T atTop (𝓝 (Real.log (L (H 1) / L (H (e (y 0)))) / 2)) := by
      refine ((h1.log (div_ne_zero hne g0)).div_const 2).congr fun k => ?_
      rw [Real.log_exp]; ring
    have cf : Continuous fun t : ℝ => flow 2 t (H (e (y 0))) := by unfold flow; fun_prop
    have h3 : Tendsto (fun k => H (e (y k))) atTop
        (𝓝 (flow 2 (Real.log (L (H 1) / L (H (e (y 0)))) / 2) (H (e (y 0))))) :=
      ((cf.tendsto _).comp h2).congr fun k => (hT k).symm
    obtain ⟨t, ht⟩ := (hL (e (y 0)) (e_ne _) 1 one_ne_zero).2 ⟨_, tendsto_nhds_unique cHe h3⟩
    have := congrArg L ht
    rw [L_flow _ _ (e_ne _), L_e, show L 1 = 0 by simp [L]] at this
    exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne this
  have gc : ∀ t : ℝ, L (H (Complex.exp (t * Complex.I))) = 0 := by
    intro t
    obtain ⟨t', ht'⟩ := (hL 1 one_ne_zero _ (Complex.exp_ne_zero (t * Complex.I))).1
      ⟨t, by simp [flow]⟩
    rw [ht', L_flow _ _ H1, g1, zero_mul]
  -- the derivative of `L ∘ H` at `1`
  obtain ⟨D, hD⟩ := dg
  have DI : D Complex.I = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
      simpa using this
    have h2 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ => Complex.exp (t * Complex.I))
      (l := fun z => L (H z)) (l' := D) (by simpa using hD) h1
    have h3 : ((fun z => L (H z)) ∘ fun t : ℝ => Complex.exp (t * Complex.I)) = fun _ => 0 := by
      funext t; exact gc t
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const _ _)
  have hc : D 1 ≠ 0 := by
    intro h0
    have D0 : D = 0 := by
      ext v
      have : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        apply Complex.ext <;> simp
      rw [this, map_add, map_smul, map_smul, h0, DI]; simp
    have hK1 : K (H 1) = 1 := (hH 1 one_ne_zero).2
    have dK1 : DifferentiableAt ℝ K (H 1) := dK.differentiableAt (op.mem_nhds H1)
    have hm : HasDerivAt (fun s : ℝ => H 1 * e s) (H 1) 0 := by simpa using de.const_mul (H 1)
    have h1 : HasDerivAt (fun s : ℝ => K (H 1 * e s)) (fderiv ℝ K (H 1) (H 1)) 0 :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun s : ℝ => H 1 * e s) (l := K)
        (by simpa [e0] using dK1.hasFDerivAt) hm
    have h2 := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun s : ℝ => K (H 1 * e s))
      (l := fun z => L (H z)) (l' := D) (by simpa [e0, hK1] using hD) h1
    have h3 : ((fun z => L (H z)) ∘ fun s : ℝ => K (H 1 * e s)) = fun s => s := by
      funext s
      have hn : H 1 * e s ≠ 0 := mul_ne_zero H1 (e_ne s)
      simp only [Function.comp]
      rw [(hK _ hn).2, L, norm_mul, Real.log_mul (norm_ne_zero_iff.2 H1) (norm_ne_zero_iff.2 (e_ne s))]
      change L (H 1) + L (e s) = s
      rw [g1, L_e, zero_add]
    rw [h3, D0] at h2
    have := h2.unique (hasDerivAt_id (0 : ℝ))
    simp at this
  have hs : HasDerivAt (fun s => L (H (e s))) (D 1) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := e) (l := fun z => L (H z)) (by simpa [e0] using hD) de
  have q : Tendsto (fun k => L (H (e (y k))) / y k) atTop (𝓝 (D 1)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 hs
    have h2 : Tendsto y atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨y_tendsto, Eventually.of_forall fun k => (Real.exp_pos _).ne'⟩
    refine (h1.comp h2).congr fun k => ?_
    simp [slope_def_field, e0, g1]
  have h : ∀ k : ℕ, ∃ t : ℝ, H (e (y (k + 1))) = flow 2 t (H (e (y k))) := fun k =>
    (hL _ (e_ne _) _ (e_ne _)).1 ⟨_, e_y k 1⟩
  choose τ hτ using h
  have hr : Tendsto (fun k => Real.exp (2 * τ k + 2 * Real.pi)) atTop (𝓝 1) := by
    have h1 := ((tendsto_add_atTop_iff_nat 1).2 q).div q hc
    rw [div_self hc] at h1
    refine h1.congr' ?_
    filter_upwards [q.eventually_ne hc] with k hk
    have hk' : L (H (e (y k))) ≠ 0 := fun h0 => hk (by rw [h0, zero_div])
    have yk : y k ≠ 0 := (Real.exp_pos _).ne'
    have yy : y (k + 1) = y k * Real.exp (-(2 * Real.pi)) := by
      rw [y, y, ← Real.exp_add]; congr 1; push_cast; ring
    simp only [Pi.div_apply]
    rw [hτ k, L_flow _ _ (He _), yy, Real.exp_add, Real.exp_neg]
    have := (Real.exp_pos (2 * Real.pi)).ne'
    field_simp
  have hτl : Tendsto τ atTop (𝓝 (-Real.pi)) := by
    have h1 := ((hr.log one_ne_zero).sub_const (2 * Real.pi)).div_const 2
    rw [Real.log_one, show (0 - 2 * Real.pi) / 2 = -Real.pi by ring] at h1
    refine h1.congr fun k => ?_
    rw [Real.log_exp]; ring
  have cd : Tendsto (fun k => H (e (y k)) / (‖H (e (y k))‖ : ℂ)) atTop (𝓝 (H 1 / (‖H 1‖ : ℂ))) :=
    ((cont_dir.continuousAt (op.mem_nhds H1)).tendsto).comp cHe
  have cd' := (tendsto_add_atTop_iff_nat 1).2 cd
  have cE : Continuous fun t : ℝ => Complex.exp (t * Complex.I) := by fun_prop
  have h4 := cd.mul ((cE.tendsto _).comp hτl)
  have h5 := tendsto_nhds_unique cd' (h4.congr fun k => by
    simp only [Function.comp]
    rw [hτ k, dir_flow _ _ (He _)])
  have h6 : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [h6, mul_neg_one] at h5
  have h7 : H 1 / (‖H 1‖ : ℂ) = 0 := self_eq_neg.1 h5
  exact div_ne_zero H1 (cn H1) h7

end P31480

open P31480 OMA.S_mo_31480_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_31480_c2.main := by
  refine ⟨fun β => ⟨fun n => ?_, fun z hz => ⟨?_, ?_, fun t => ?_⟩, ?_⟩, homeo, no_diffeo⟩
  · have h1 : ContDiffOn ℝ n (fun z : ℂ => Real.log ‖z‖) {0}ᶜ := fun z hz =>
      (((contDiffAt_norm ℝ hz)).log (norm_ne_zero_iff.2 hz)).contDiffWithinAt
    unfold X
    exact (contDiffOn_const.add (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul h1))).mul
      contDiffOn_id
  · refine mul_ne_zero (fun h => ?_) hz
    have := congrArg Complex.im h
    simp at this
  · have := pt_L hz
    simpa [flow, pt, L] using this
  · have h1 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) (Complex.exp (t * Complex.I) * Complex.I) t := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (Real.log ‖z‖ * Real.exp (β * t)))
        (Real.exp (Real.log ‖z‖ * Real.exp (β * t)) * (Real.log ‖z‖ * (Real.exp (β * t) * β))) t := by
      have := (((hasDerivAt_id t).const_mul β).exp.const_mul (Real.log ‖z‖)).exp
      simpa using this
    have h3 := (h1.const_mul (z / (‖z‖ : ℂ))).mul h2.ofReal_comp
    refine h3.congr_deriv ?_
    have h4 : Real.log ‖flow β t z‖ = Real.log ‖z‖ * Real.exp (β * t) := L_flow β t hz
    rw [X, h4, flow]
    push_cast
    ring
  · ext w
    simp only [Set.mem_ofPred_eq, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨t, rfl⟩
      rw [nflow β t one_ne_zero]; simp [L]
    · intro hw
      refine ⟨Complex.arg w, ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I w
      rw [hw] at this
      simpa [flow] using this.symm
