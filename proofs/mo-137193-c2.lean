import OMAStatements.S_mo_137193_c2
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open OMA.S_mo_137193_c2 MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

private lemma hhalf : half ≠ 0 := by
  intro he
  have : (1:ℝ)/2 = 0 := congrArg Subtype.val he
  norm_num at this

private lemma weights (n : ℕ) :
    (1 - (half : ℝ))^n * (half : ℝ) = ((2:ℝ)^(n+1))⁻¹ := by
  change (1 - (1:ℝ)/2)^n * (1/2) = _
  rw [show 1 - (1:ℝ)/2 = 2⁻¹ by norm_num,one_div,← pow_succ,inv_pow]

private lemma zNorm (n : ℕ) : ‖Z n‖ = (2:ℝ)^(n+1) / ((n:ℝ)+1)^2 := by
  rw [Z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

private lemma zInt : Integrable Z law := by
  apply (integrable_geometricMeasure_iff hhalf).mpr
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  refine h.congr fun n => ?_
  rw [weights,zNorm]
  push_cast
  field_simp

private lemma zHeavy (p : ℝ) (hp : 1 < p) :
    ¬ Integrable (fun n => ‖Z n‖ ^ p) law := by
  intro hi
  have h := (integrable_geometricMeasure_iff hhalf).mp hi
  let b := Real.log 2 * (p-1)
  have hb : 0 < b := mul_pos (Real.log_pos (by norm_num)) (sub_pos.mpr hp)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hg := (tendsto_exp_mul_div_rpow_atTop (2*p) b hb).comp ht
  obtain ⟨n,hn,hn'⟩ := ((hg.eventually (eventually_gt_atTop (1:ℝ))).and
    (h.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  change 1 < Real.exp (b * (n+1)) / ((n:ℝ)+1)^(2*p) at hn
  apply hn.not_ge
  refine le_trans (le_of_eq ?_) hn'.le
  symm
  rw [weights,Real.norm_eq_abs,abs_of_nonneg (by positivity),zNorm,
    Real.div_rpow (by positivity) (by positivity),← mul_div_assoc,
    Real.rpow_mul (by positivity) 2,Real.rpow_two]
  congr 1
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  have hx : (2:ℝ)^(n+1) = Real.exp (Real.log 2 * ((n:ℝ)+1)) := by
    rw [show (n:ℝ) + 1 = ↑(n+1 : ℕ) by simp,Real.exp_mul,
      Real.exp_log (by norm_num),Real.rpow_natCast]
  rw [hx, ← Real.exp_neg,← Real.exp_add]
  congr 1
  unfold b
  push_cast
  ring

private lemma atom {P : ℕ → Prop} (h : ∀ᵐ n ∂law, P n) (n : ℕ) : P n := by
  by_contra hn
  have hz : law {n} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hn) (ae_iff.mp h)
  rw [law,geometricMeasure_singleton hhalf,weights] at hz
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne' hz

theorem OMA.solution : type_of% @OMA.S_mo_137193_c2.main := by
  intro Ω _ μ _ B ℱ _ hr hi _ hinit hb
  let C := fun z : ℕ × Ω => Z z.1
  let P := law.prod μ
  have hc : StronglyMeasurable[ℱ 0] C :=
    ((measurable_of_countable Z).comp hinit).stronglyMeasurable
  have cAd (t : ℝ≥0) : StronglyMeasurable[ℱ t] C := hc.mono (ℱ.mono (show (0:ℝ≥0) ≤ t from bot_le))
  have bInt (t : ℝ≥0) : Integrable (B t) μ :=
    (hb.integrable t).of_comp_snd (NeZero.ne law)
  have mart : Martingale (tower B 0) ℱ P := by
    refine ⟨fun t => (cAd t).mul (hb.stronglyMeasurable t), ?_⟩
    intro s t hst
    have h := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      (cAd s) (zInt.mul_prod (bInt t)) (hb.integrable t)
    refine h.trans ?_
    exact (hb.condExp_ae_eq hst).mono fun z e => congrArg (C z * ·) e
  constructor
  · intro k
    match k with
    | 0 =>
      refine ⟨mart, ?_, fun s t z => (mul_sub _ _ _).symm⟩
      have hcont : ∀ᵐ ω ∂μ, Continuous (fun t => B t ω) := by
        filter_upwards [hr.cont,hi.cont] with ω re im
        have hc1 : Continuous (fun t => (↑(B t ω).re : ℂ) + ↑(B t ω).im * Complex.I) :=
          (Complex.continuous_ofReal.comp re).add ((Complex.continuous_ofReal.comp im).mul continuous_const)
        simpa only [Complex.re_add_im] using hc1
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hcont] with z hz
      exact continuous_const.mul hz
    | 1 =>
      refine ⟨martingale_const_fun ℱ P hc (zInt.comp_fst μ),
        ae_of_all _ fun z => continuous_const, ?_⟩
      intro s t z
      simp [tower]
    | n+2 =>
      refine ⟨martingale_const ℱ P 0, ae_of_all _ fun z => continuous_const, ?_⟩
      intro s t z
      simp [tower]
  intro t ht
  have hn : ∀ᵐ ω ∂μ, B t ω ≠ 0 := by
    have hr0 : ∀ᵐ ω ∂μ, (B t ω).re ≠ 0 := by
      let : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht.ne'
      rw [ae_iff]
      simp only [ne_eq,not_not]
      exact ((hr.toIsPreBrownianReal.hasLaw_eval t).measure_eq
        (p := fun x => x = 0) (measurableSet_singleton 0)).trans (measure_singleton _)
    exact hr0.mono fun ω h e => h (by rw [e]; rfl)
  constructor
  · rintro ⟨f,hf⟩
    have e (n : ℕ) : ∀ᵐ ω ∂μ, Z n * B t ω = f ω := atom (Measure.ae_ae_of_ae_prod hf) n
    obtain ⟨ω,hb0,h0,h1⟩ := (hn.and ((e 0).and (e 1))).exists
    have h := mul_right_cancel₀ hb0 (h0.trans h1.symm)
    norm_num [Z] at h
  · intro p hp h
    obtain ⟨ω,hω,hx⟩ := (hn.and h.prod_left_ae).exists
    have hu : IsUnit (‖B t ω‖ ^ p) := isUnit_iff_ne_zero.mpr
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hω) p).ne'
    exact zHeavy p hp ((integrable_mul_const_iff hu _).mp (by
      simpa [tower,norm_mul,Real.mul_rpow] using hx))
