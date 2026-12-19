import OMAStatements.S_mo_357298
import Mathlib
-- Credit: @pankajarm

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace X357
open OMA.S_mo_357298

theorem sob_real (n : ℕ) (hn : 3 ≤ n) : ((sobExp n : ℝ≥0) : ℝ) = 2 * n / (n - 2) := by
  have h2 : (2:ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (by omega : 2 ≤ n)
  have hpos : (0:ℝ) < (n:ℝ) - 2 := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold sobExp
  rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_sub h2]
  push_cast
  field_simp
  ring

theorem sob_pos (n : ℕ) : 0 < sobExp n := by
  unfold sobExp; positivity

theorem sob_inv (n : ℕ) (hn : 3 ≤ n) :
    ((sobExp n : ℝ≥0) : ℝ)⁻¹ = (2:ℝ≥0)⁻¹ - (Module.finrank ℝ (Rn n) : ℝ)⁻¹ := by
  rw [finrank_euclideanSpace, Fintype.card_fin, sob_real n hn]
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  have hpos : (n:ℝ) - 2 ≠ 0 := by intro h; linarith
  push_cast
  field_simp

/-- Sobolev constant -/
noncomputable def sobC (n : ℕ) : ℝ :=
  (SNormLESNormFDerivOfEqConst ℝ (volume : Measure (Rn n)) (2 : ℝ≥0) : ℝ)

theorem sob_test (n : ℕ) (hn : 3 ≤ n) (w : Amb n) (hw : w ∈ testGraphs n) :
    ‖w.1‖ ≤ sobC n * ‖w.2‖ := by
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := hw
  have key := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure (Rn n))) (F := ℝ)
    (hφ.of_le (by simp)) hφc (p := (2 : ℝ≥0)) (p' := sobExp n) (by norm_num)
    (by rw [finrank_euclideanSpace, Fintype.card_fin]; omega) (sob_inv n hn)
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h1, eLpNorm_congr_ae h2]
  have hfin : eLpNorm (fderiv ℝ φ) (2 : ℝ≥0) volume ≠ ⊤ := by
    rw [← eLpNorm_congr_ae h2]
    exact (Lp.eLpNorm_lt_top w.2).ne
  unfold sobC
  rw [← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (by simpa using hfin))
  simpa using key

theorem sob_hom (n : ℕ) (hn : 3 ≤ n) (w : Amb n) (hw : w ∈ homSobolev n) :
    ‖w.1‖ ≤ sobC n * ‖w.2‖ := by
  have hcl : IsClosed {w : Amb n | ‖w.1‖ ≤ sobC n * ‖w.2‖} :=
    isClosed_le (continuous_norm.comp continuous_fst)
      (continuous_const.mul (continuous_norm.comp continuous_snd))
  exact closure_minimal (fun w hw => sob_test n hn w hw) hcl hw

theorem snd_ne_zero (n : ℕ) (hn : 3 ≤ n) (w : Amb n) (hw : w ∈ homSobolev n) (hne : w ≠ 0) :
    w.2 ≠ 0 := by
  intro h2
  apply hne
  have := sob_hom n hn w hw
  rw [h2, norm_zero, mul_zero] at this
  exact Prod.ext (norm_le_zero_iff.mp this) h2


theorem tg_zero (n : ℕ) : (0 : Amb n) ∈ testGraphs n := by
  refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
  · exact Lp.coeFn_zero _ _ _
  · have : fderiv ℝ (0 : Rn n → ℝ) = 0 := by
      funext x; exact fderiv_const_apply (0:ℝ)
    rw [this]; exact Lp.coeFn_zero _ _ _

theorem tg_add (n : ℕ) {w w' : Amb n} (hw : w ∈ testGraphs n) (hw' : w' ∈ testGraphs n) :
    w + w' ∈ testGraphs n := by
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := hw
  obtain ⟨ψ, hψ, hψc, h1', h2'⟩ := hw'
  refine ⟨φ + ψ, hφ.add hψ, hφc.add hψc, ?_, ?_⟩
  · simp only [Prod.fst_add]
    filter_upwards [Lp.coeFn_add w.1 w'.1, h1, h1'] with x hx a b
    rw [hx, Pi.add_apply, a, b, Pi.add_apply]
  · simp only [Prod.snd_add]
    have hd : fderiv ℝ (φ + ψ) = fderiv ℝ φ + fderiv ℝ ψ := by
      funext x
      exact fderiv_add (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)
    rw [hd]
    filter_upwards [Lp.coeFn_add w.2 w'.2, h2, h2'] with x hx a b
    rw [hx, Pi.add_apply, a, b, Pi.add_apply]

theorem tg_smul (n : ℕ) (c : ℝ) {w : Amb n} (hw : w ∈ testGraphs n) :
    c • w ∈ testGraphs n := by
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := hw
  refine ⟨c • φ, hφ.const_smul c, hφc.smul_left, ?_, ?_⟩
  · simp only [Prod.smul_fst]
    filter_upwards [Lp.coeFn_smul c w.1, h1] with x hx a
    rw [hx, Pi.smul_apply, a, Pi.smul_apply]
  · simp only [Prod.smul_snd]
    have hd : fderiv ℝ (c • φ) = c • fderiv ℝ φ := by
      funext x
      exact fderiv_const_smul (hφ.differentiable (by simp) x) c
    rw [hd]
    filter_upwards [Lp.coeFn_smul c w.2, h2] with x hx a
    rw [hx, Pi.smul_apply, a, Pi.smul_apply]

theorem tg_sum (n : ℕ) {k : ℕ} (t : Fin k → Amb n) (ht : ∀ i, t i ∈ testGraphs n)
    (c : Fin k → ℝ) : ∑ i, c i • t i ∈ testGraphs n := by
  apply Finset.sum_induction _ (fun w => w ∈ testGraphs n)
  · intro a b ha hb; exact tg_add n ha hb
  · exact tg_zero n
  · intro i _; exact tg_smul n (c i) (ht i)

theorem tg_memL2 (n : ℕ) {w : Amb n} (hw : w ∈ testGraphs n) :
    MemLp (w.1 : Rn n → ℝ) 2 := by
  obtain ⟨φ, hφ, hφc, h1, h2⟩ := hw
  exact (hφ.continuous.memLp_of_hasCompactSupport hφc).ae_eq h1.symm

theorem holder_inst (n : ℕ) (hn : 3 ≤ n) :
    ENNReal.HolderTriple (n : ℝ≥0∞) ((sobExp n : ℝ≥0) : ℝ≥0∞) 2 := by
  constructor
  have hn0 : (n : ℝ≥0) ≠ 0 := by
    have : (0:ℝ≥0) < n := by exact_mod_cast (by omega : 0 < n)
    exact this.ne'
  rw [show (n:ℝ≥0∞) = ((n:ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_inv hn0,
    ← ENNReal.coe_inv (sob_pos n).ne', ← ENNReal.coe_add,
    show (2:ℝ≥0∞) = ((2:ℝ≥0):ℝ≥0∞) by simp, ← ENNReal.coe_inv (by norm_num)]
  congr 1
  apply NNReal.eq
  push_cast
  rw [sob_real n hn]
  have : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn0' : (n:ℝ) ≠ 0 := by positivity
  have hpos : (n:ℝ) - 2 ≠ 0 := by intro h; linarith
  field_simp
  ring

theorem fact_n (n : ℕ) (hn : 3 ≤ n) : Fact (1 ≤ (n : ℝ≥0∞)) :=
  ⟨by exact_mod_cast (by omega : 1 ≤ n)⟩

noncomputable def negP {n : ℕ} (V : Rn n → ℝ) (x : Rn n) : ℝ := max (-V x) 0

theorem negP_nonneg {n : ℕ} (V : Rn n → ℝ) (x : Rn n) : 0 ≤ negP V x := le_max_right _ _

theorem memLp_sq (n : ℕ) (hn : 3 ≤ n) (V : Rn n → ℝ) (hV : Measurable V)
    (hint : Integrable (fun x => (max (-V x) 0) ^ ((n : ℝ) / 2))) :
    MemLp (fun x => Real.sqrt (negP V x)) (n : ℝ≥0∞) volume := by
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (negP V x)) volume := by
    unfold negP; fun_prop
  rw [← integrable_norm_rpow_iff hmeas (by simp; omega) (by simp)]
  refine hint.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp only [negP, ENNReal.toReal_natCast, Real.norm_eq_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (le_max_right _ _)]
  congr 1
  ring

noncomputable def Mop (n : ℕ) (hn : 3 ≤ n) (V : Rn n → ℝ) (hV : Measurable V)
    (hint : Integrable (fun x => (max (-V x) 0) ^ ((n : ℝ) / 2))) :
    Lp ℝ (sobExp n : ℝ≥0∞) (volume : Measure (Rn n)) →L[ℝ] Lp ℝ 2 (volume : Measure (Rn n)) :=
  haveI := holder_inst n hn
  haveI := fact_n n hn
  (ContinuousLinearMap.mul ℝ ℝ).holderL volume (n : ℝ≥0∞) ((sobExp n : ℝ≥0) : ℝ≥0∞) 2
    ((memLp_sq n hn V hV hint).toLp _)

theorem Mop_ae (n : ℕ) (hn : 3 ≤ n) (V : Rn n → ℝ) (hV : Measurable V)
    (hint : Integrable (fun x => (max (-V x) 0) ^ ((n : ℝ) / 2)))
    (g : Lp ℝ (sobExp n : ℝ≥0∞) (volume : Measure (Rn n))) :
    (Mop n hn V hV hint g : Rn n → ℝ) =ᵐ[volume] fun x => Real.sqrt (negP V x) * g x := by
  have := holder_inst n hn
  have := fact_n n hn
  unfold Mop
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.mul ℝ ℝ)
    (r := 2) ((memLp_sq n hn V hV hint).toLp _) g, (memLp_sq n hn V hV hint).coeFn_toLp]
    with x hx hx2
  rw [hx]
  simp [hx2]

theorem Mop_sq (n : ℕ) (hn : 3 ≤ n) (V : Rn n → ℝ) (hV : Measurable V)
    (hint : Integrable (fun x => (max (-V x) 0) ^ ((n : ℝ) / 2)))
    (g : Lp ℝ (sobExp n : ℝ≥0∞) (volume : Measure (Rn n))) :
    Integrable (fun x => negP V x * (g x) ^ 2) ∧
    ‖Mop n hn V hV hint g‖ ^ 2 = ∫ x, negP V x * (g x) ^ 2 := by
  have hae := Mop_ae n hn V hV hint g
  have hpt : (fun x => (Mop n hn V hV hint g x) ^ 2) =ᵐ[volume] fun x => negP V x * (g x) ^ 2 := by
    filter_upwards [hae] with x hx
    rw [hx, mul_pow, Real.sq_sqrt (negP_nonneg V x)]
  constructor
  · exact ((Lp.memLp (Mop n hn V hV hint g)).integrable_sq).congr hpt
  · rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, ← integral_congr_ae hpt]
    apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

section KeyPart
variable (n : ℕ) (hn : 3 ≤ n) (V : Rn n → ℝ) (hV : Measurable V)
    (hint : Integrable (fun x => (max (-V x) 0) ^ ((n : ℝ) / 2)))

noncomputable def qe (ε : ℝ) (w : Amb n) : ℝ :=
  ‖w.2‖ ^ 2 - (1 + ε) * ‖Mop n hn V hV hint w.1‖ ^ 2

include hn hV hint in
theorem qe_cont (ε : ℝ) : Continuous (qe n hn V hV hint ε) := by
  unfold qe
  have h1 : Continuous fun w : Amb n => Mop n hn V hV hint w.1 :=
    (Mop n hn V hV hint).continuous.comp continuous_fst
  exact ((continuous_norm.comp continuous_snd).pow 2).sub
    (continuous_const.mul ((continuous_norm.comp h1).pow 2))

theorem qe_smul (ε a : ℝ) (w : Amb n) :
    qe n hn V hV hint ε (a • w) = a ^ 2 * qe n hn V hV hint ε w := by
  unfold qe
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem qe_zero (ε : ℝ) : qe n hn V hV hint ε 0 = 0 := by
  unfold qe; simp

theorem min_eq_negP (x : Rn n) : min (V x) 0 = - negP V x := by
  unfold negP
  rcases le_total (V x) 0 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem qForm_U (ε : ℝ) (w : Amb n) :
    Integrable (fun x => (fun x => (1 + ε) * min (V x) 0) x * (w.1 x) ^ 2) ∧
    qForm n (fun x => (1 + ε) * min (V x) 0) w = qe n hn V hV hint ε w := by
  obtain ⟨hI, hN⟩ := Mop_sq n hn V hV hint w.1
  have hpt : (fun x => (fun x => (1 + ε) * min (V x) 0) x * (w.1 x) ^ 2) =
      fun x => (-(1 + ε)) * (negP V x * (w.1 x) ^ 2) := by
    funext x; simp only; rw [min_eq_negP]; ring
  rw [hpt]
  refine ⟨hI.const_mul _, ?_⟩
  unfold qForm qe
  rw [show (fun x => (fun x => (1 + ε) * min (V x) 0) x * (w.1 x) ^ 2) =
      fun x => (-(1 + ε)) * (negP V x * (w.1 x) ^ 2) from hpt]
  rw [integral_const_mul, ← hN]
  ring

theorem orig_bound (w : Amb n) (hwI : Integrable (fun x => V x * (w.1 x) ^ 2))
    (hwq : qForm n V w ≤ 0) : ‖w.2‖ ^ 2 ≤ ‖Mop n hn V hV hint w.1‖ ^ 2 := by
  obtain ⟨hI, hN⟩ := Mop_sq n hn V hV hint w.1
  unfold qForm at hwq
  have : -(∫ x, negP V x * (w.1 x) ^ 2) ≤ ∫ x, V x * (w.1 x) ^ 2 := by
    rw [← integral_neg]
    apply integral_mono hI.neg hwI
    intro x
    simp only [Pi.neg_apply]
    have h1 : -negP V x ≤ V x := by
      have := min_eq_negP n V x
      rw [← this]; exact min_le_left _ _
    have h2 : 0 ≤ (w.1 x) ^ 2 := sq_nonneg _
    nlinarith
  rw [hN]
  linarith

include hn hV hint in
set_option maxHeartbeats 1000000 in
theorem key (W : Submodule ℝ (Amb n)) [FiniteDimensional ℝ W]
    (hW : (W : Set (Amb n)) ⊆ homSobolev n)
    (hWq : ∀ w ∈ W, Integrable (fun x => V x * (w.1 x) ^ 2) ∧ qForm n V w ≤ 0)
    (ε : ℝ) (hε : 0 < ε) :
    (Module.finrank ℝ W : ℕ∞) ≤ countEig n (fun x => (1 + ε) * min (V x) 0) := by
  set k := Module.finrank ℝ W
  let b := Module.finBasis ℝ W
  let B : Fin k → Amb n := fun i => (b i : Amb n)
  let Φ : (Fin k → Amb n) × (Fin k → ℝ) → ℝ := fun p => qe n hn V hV hint ε (∑ i, p.2 i • p.1 i)
  have hΦ : Continuous Φ := by
    apply (qe_cont n hn V hV hint ε).comp
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)
  set S := Metric.sphere (0 : Fin k → ℝ) 1
  have hneg : ∀ c ∈ S, Φ (B, c) < 0 := by
    intro c hc
    have hcn : c ≠ 0 := by
      intro h; rw [h] at hc; simp [S] at hc
    set v : W := ∑ i, c i • b i
    have hv : (v : Amb n) = ∑ i, c i • B i := by simp [v, B]
    have hv0 : v ≠ 0 := by
      intro h
      apply hcn
      funext i
      exact Fintype.linearIndependent_iff.mp b.linearIndependent c h i
    have hvS : (v : Amb n) ∈ homSobolev n := hW v.2
    have h2 := snd_ne_zero n hn (v : Amb n) hvS (by simpa using hv0)
    obtain ⟨hI, hq⟩ := hWq v v.2
    have hb := orig_bound n hn V hV hint (v : Amb n) hI hq
    have hpos : 0 < ‖(v : Amb n).2‖ ^ 2 := by positivity
    show qe n hn V hV hint ε (∑ i, c i • B i) < 0
    rw [← hv]
    unfold qe
    nlinarith
  have hev : ∀ᶠ t in nhds B, ∀ c ∈ S, Φ (t, c) < 0 := by
    apply (isCompact_sphere (0 : Fin k → ℝ) 1).eventually_forall_of_forall_eventually
    intro c hc
    exact (hΦ.tendsto (B, c)).eventually (gt_mem_nhds (hneg c hc))
  have hB : B ∈ closure (Set.pi Set.univ (fun _ : Fin k => testGraphs n)) := by
    rw [closure_pi_set]
    intro i _
    exact hW (b i).2
  obtain ⟨t, ht1, ht2⟩ := mem_closure_iff_nhds.mp hB _ hev
  have ht2' : ∀ i, t i ∈ testGraphs n := fun i => ht2 i (Set.mem_univ i)
  have hli : LinearIndependent ℝ t := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    have hg0 : g ≠ 0 := by
      obtain ⟨i, hi⟩ := hne
      intro h; apply hi; rw [h]; rfl
    have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hcS : ‖g‖⁻¹ • g ∈ S := by
      simp only [S, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
      field_simp
    have := ht1 _ hcS
    simp only [Φ, Pi.smul_apply, smul_eq_mul] at this
    have hsum : ∑ i, (‖g‖⁻¹ * g i) • t i = ‖g‖⁻¹ • ∑ i, g i • t i := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul]
    rw [hsum, hg, smul_zero, qe_zero] at this
    exact lt_irrefl _ this
  set W' := Submodule.span ℝ (Set.range t)
  have hfin : Module.finrank ℝ W' = k := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hmem : ∀ w ∈ W', w ∈ testGraphs n := by
    intro w hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    exact tg_sum n t ht2' c
  have hq : ∀ w ∈ W', qe n hn V hV hint ε w ≤ 0 := by
    intro w hw
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    by_cases hc : c = 0
    · subst hc; simp [qe_zero]
    · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hcS : ‖c‖⁻¹ • c ∈ S := by
        simp only [S, mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm]
        field_simp
      have h1 : qe n hn V hV hint ε (∑ i, (‖c‖⁻¹ • c) i • t i) < 0 := ht1 _ hcS
      have hsum : ∑ i, c i • t i = ‖c‖ • ∑ i, (‖c‖⁻¹ • c) i • t i := by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have e1 : (‖c‖⁻¹ • c) i = ‖c‖⁻¹ * c i := rfl
        rw [e1, smul_smul]
        congr 1
        field_simp
      rw [hsum, qe_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1.le
  have hfd : FiniteDimensional ℝ W' := FiniteDimensional.span_of_finite ℝ (Set.finite_range t)
  unfold countEig
  rw [← hfin]
  refine le_iSup_of_le W' (le_iSup_of_le hfd (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl)))
  · intro w hw
    exact subset_closure (hmem w hw)
  · intro w hw
    obtain ⟨hI, hQ⟩ := qForm_U n hn V hV hint ε w
    exact ⟨tg_memL2 n (hmem w hw), hI, hQ ▸ hq w hw⟩

end KeyPart

theorem eig_le_res (n : ℕ) (V : Rn n → ℝ) : countEig n V ≤ countEigRes n V := by
  unfold countEig countEigRes
  refine iSup_mono fun W => iSup_mono fun _ => iSup_mono fun _ => ?_
  exact iSup_le fun h => le_iSup_of_le (fun w hw => ⟨(h w hw).2.1, (h w hw).2.2⟩) le_rfl

theorem negpart_U {α : Type*} (V : α → ℝ) (ε : ℝ) (hε : 0 < ε) (x : α) :
    max (-((1 + ε) * min (V x) 0)) 0 = (1 + ε) * max (-V x) 0 := by
  rcases le_total (V x) 0 with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; simp [h]

theorem fwd (n : ℕ) (hn : 3 ≤ n) (C : ℝ)
    (hA : ∀ V : Rn n → ℝ, Measurable V → Integrable (fun x => (max (-V x) 0) ^ ((n : ℝ) / 2)) →
      (countEig n V : ℝ≥0∞) ≤ ENNReal.ofReal (C * ∫ x, (max (-V x) 0) ^ ((n : ℝ) / 2)))
    (V : Rn n → ℝ) (hV : Measurable V)
    (hint : Integrable (fun x => (max (-V x) 0) ^ ((n : ℝ) / 2))) :
    (countEigRes n V : ℝ≥0∞) ≤ ENNReal.ofReal (C * ∫ x, (max (-V x) 0) ^ ((n : ℝ) / 2)) := by
  set I := ∫ x, (max (-V x) 0) ^ ((n : ℝ) / 2)
  -- bound for each epsilon
  have hε : ∀ ε : ℝ, 0 < ε → (countEig n (fun x => (1 + ε) * min (V x) 0) : ℝ≥0∞) ≤
      ENNReal.ofReal (C * ((1 + ε) ^ ((n : ℝ) / 2) * I)) := by
    intro ε hε
    have hpt : (fun x => (max (-((1 + ε) * min (V x) 0)) 0) ^ ((n : ℝ) / 2)) =
        fun x => (1 + ε) ^ ((n : ℝ) / 2) * (max (-V x) 0) ^ ((n : ℝ) / 2) := by
      funext x
      rw [negpart_U V ε hε x, Real.mul_rpow (by linarith) (le_max_right _ _)]
    have := hA (fun x => (1 + ε) * min (V x) 0) (measurable_const.mul (hV.min measurable_const))
      (by rw [hpt]; exact hint.const_mul _)
    rw [hpt, integral_const_mul] at this
    exact this
  have hW : ∀ W : Submodule ℝ (Amb n), FiniteDimensional ℝ W →
      (W : Set (Amb n)) ⊆ homSobolev n →
      (∀ w ∈ W, Integrable (fun x => V x * (w.1 x) ^ 2) ∧ qForm n V w ≤ 0) →
      Module.finrank ℝ W ≤ ⌊C * I⌋₊ := by
    intro W hfd hsub hq
    set k := Module.finrank ℝ W
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk]; exact Nat.zero_le _
    apply Nat.le_floor
    have hreal : ∀ ε : ℝ, 0 < ε → (k : ℝ) ≤ C * ((1 + ε) ^ ((n : ℝ) / 2) * I) := by
      intro ε hεpos
      have h1 := key n hn V hV hint W hsub hq ε hεpos
      have h2 : ((k : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (C * ((1 + ε) ^ ((n : ℝ) / 2) * I)) :=
        (ENat.toENNReal_le.mpr h1).trans (hε ε hεpos)
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff'] at h2
      rcases h2 with h2 | h2
      · exact h2
      · exfalso
        have : (1:ℝ) ≤ k := by exact_mod_cast hk
        linarith
    have hT : Filter.Tendsto (fun ε : ℝ => C * ((1 + ε) ^ ((n : ℝ) / 2) * I))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (C * ((1 + 0) ^ ((n : ℝ) / 2) * I))) := by
      apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
      apply Continuous.tendsto
      exact continuous_const.mul
        (((continuous_const.add continuous_id).rpow_const (fun x => Or.inr (by positivity))).mul
          continuous_const)
    rw [add_zero, Real.one_rpow, one_mul] at hT
    exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall (fun ε hε => hreal ε hε))
  have hres : countEigRes n V ≤ (⌊C * I⌋₊ : ℕ∞) := by
    unfold countEigRes
    refine iSup_le fun W => iSup_le fun hfd => iSup_le fun hsub => iSup_le fun hq => ?_
    exact_mod_cast hW W hfd hsub hq
  refine (ENat.toENNReal_le.mpr hres).trans ?_
  rw [ENat.toENNReal_coe]
  rcases le_or_gt 0 (C * I) with h | h
  · rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le h)
  · rw [Nat.floor_eq_zero.mpr (by linarith)]
    simp

end X357

theorem OMA.solution : type_of% @OMA.S_mo_357298.main := by
  intro n hn C
  constructor
  · intro hA V hV hint
    exact X357.fwd n hn C hA V hV hint
  · intro hB V hV hint
    exact (ENat.toENNReal_le.mpr (X357.eig_le_res n V)).trans (hB V hV hint)
