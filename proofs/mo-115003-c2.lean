import OMAStatements.S_mo_115003_c2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_115003_c2 MeasureTheory Filter

private lemma centeredStep {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {w g : X → ℝ} {ε B : ℝ} (he : 0 < ε)
    (hw : Measurable w) (hi : Integrable w μ) (hw1 : (∫ y, w y ∂μ) = 1)
    (hl : ∀ x, ε ≤ w x) (hg : Measurable g) (hz : (∫ x, g x ∂μ) = 0)
    (hb : ∀ x, |g x| ≤ B) :
    Measurable (step μ w g) ∧ (∫ x, step μ w g x ∂μ) = 0 ∧
    ∀ x, |step μ w g x| ≤ (1-ε)*B := by
  let d := fun x y => min (w x) (w y) * (g y - g x)
  have ig : Integrable g μ :=
    (integrable_const B).mono' hg.aestronglyMeasurable (Eventually.of_forall hb)
  have md : Measurable (Function.uncurry d) :=
    ((hw.comp measurable_fst).min (hw.comp measurable_snd)).mul
      ((hg.comp measurable_snd).sub (hg.comp measurable_fst))
  have bd (x y : X) : ‖d x y‖ ≤ w y * (B+B) := by
    unfold d
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (he.le.trans (le_min (hl x) (hl y)))]
    exact mul_le_mul (min_le_right _ _) ((abs_sub _ _).trans (add_le_add (hb y) (hb x)))
      (abs_nonneg _) (he.le.trans (hl y))
  have idd : Integrable (Function.uncurry d) (μ.prod μ) :=
    ((hi.mul_const (B+B)).comp_snd μ).mono' md.aestronglyMeasurable
      (Eventually.of_forall fun z => bd z.1 z.2)
  refine ⟨hg.add md.stronglyMeasurable.integral_prod_right.measurable, ?_, ?_⟩
  · have hs (x y : X) : d y x = -d x y := by
      dsimp [d]
      rw [min_comm, ← mul_neg, neg_sub]
    have hf := integral_integral_swap (f := d) idd
    have hn : (∫ y, ∫ x, d x y ∂μ ∂μ) = -(∫ x, ∫ y, d x y ∂μ ∂μ) := by
      calc
        _ = ∫ y, ∫ x, -d y x ∂μ ∂μ := by
          apply integral_congr_ae
          filter_upwards with y
          apply integral_congr_ae
          exact Eventually.of_forall (fun x => hs y x)
        _ = _ := by simp only [integral_neg]
    change (∫ x, g x + ∫ y, d x y ∂μ ∂μ) = 0
    have izi : Integrable (fun x => ∫ y, d x y ∂μ) μ := idd.integral_prod_left
    rw [integral_add ig izi, hz]
    linarith
  intro x
  have id : Integrable (d x) μ :=
    (hi.mul_const (B+B)).mono' (md.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (bd x))
  let r := fun y => w y * g x + d x y - ε * g y
  have ir : Integrable r μ := ((hi.mul_const (g x)).add id).sub (ig.const_mul ε)
  have hr : step μ w g x = ∫ y, r y ∂μ := by
    unfold r
    have iadd : Integrable (fun y => w y * g x + d x y) μ := (hi.mul_const (g x)).add id
    rw [integral_sub iadd (ig.const_mul ε),
      integral_add (hi.mul_const (g x)) id, integral_mul_const, integral_const_mul,
      hw1, hz, one_mul, mul_zero, sub_zero]
    rfl
  have br (y : X) : |r y| ≤ (w y - ε) * B := by
    let m := min (w x) (w y)
    have hlm : ε ≤ m := le_min (hl x) (hl y)
    have hmw : m ≤ w y := min_le_right _ _
    have hxy : r y = (w y - m)*g x + (m-ε)*g y := by
      dsimp [r, d, m]
      ring
    rw [hxy]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hmw),
      abs_of_nonneg (sub_nonneg.mpr hlm)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hb x) (sub_nonneg.mpr hmw))
      (mul_le_mul_of_nonneg_left (hb y) (sub_nonneg.mpr hlm))).trans_eq (by ring)
  rw [hr]
  refine abs_integral_le_integral_abs.trans ((integral_mono ir.abs
    ((hi.sub (integrable_const ε)).mul_const B) br).trans_eq ?_)
  simp only [Pi.sub_apply]
  rw [integral_mul_const, integral_sub hi (integrable_const ε), hw1]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_115003_c2.main := by
  intro X _ μ _ w ε he _ hw hi hw1 hl
  constructor
  · intro x y
    have hp := he.trans_le (hl y)
    rcases le_total (w x) (w y) with h | h
    · rw [min_eq_right ((div_le_one hp).mpr h), min_eq_left h, mul_div_cancel₀ _ hp.ne']
    · rw [min_eq_left ((one_le_div hp).mpr h), min_eq_right h, mul_one]
  intro f hf h01
  let a := ∫ y, f y ∂μ
  let g := fun (n : ℕ) x => (step μ w)^[n] f x - a
  have all (n : ℕ) : Measurable (g n) ∧ (∫ x, g n x ∂μ) = 0 ∧
      ∀ x, |g n x| ≤ (1-ε)^n := by
    induction n with
    | zero =>
      have fi : Integrable f μ :=
        (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
          exact (h01 x).2)
      have ha : 0 ≤ a := integral_nonneg fun x => (h01 x).1
      have hb : a ≤ 1 := (integral_mono fi (integrable_const (1:ℝ))
        fun x => (h01 x).2).trans_eq (by simp)
      change Measurable (fun x => f x - a) ∧ (∫ x, f x - a ∂μ) = 0 ∧
        ∀ x, |f x - a| ≤ (1-ε)^0
      refine ⟨hf.sub measurable_const, ?_, ?_⟩
      · rw [integral_sub fi (integrable_const a)]
        simp [a]
      intro x
      rw [abs_le, pow_zero]
      constructor <;> linarith [(h01 x).1, (h01 x).2]
    | succ n ih =>
      have hs : g (n+1) = step μ w (g n) := by
        funext x
        simp only [g, Function.iterate_succ_apply', step, sub_sub_sub_cancel_right]
        ring
      rw [hs, pow_succ']
      exact centeredStep he hw hi hw1 hl ih.1 ih.2.1 ih.2.2
  exact fun n => (all n).2.2
