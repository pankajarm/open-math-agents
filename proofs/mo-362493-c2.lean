import OMAStatements.S_mo_362493_c2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_362493_c2 MeasureTheory
open scoped ENNReal

variable {a b : ℝ → ℝ}

private theorem scale (ha : Measurable a) (hb : Measurable b)
    (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x) (f : ℝ → ℝ) :
    eLpNorm (fun x => Real.sqrt (a x / b x) * f x) 2 (weighted b) =
      eLpNorm f 2 (weighted a) := by
  simp only [weighted, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞), ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume hb.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable volume ha.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    ← ENNReal.ofReal_mul (pb x).le, ← ENNReal.ofReal_mul (pa x).le, sq_abs,
    mul_pow, Real.sq_sqrt (div_nonneg (pa x).le (pb x).le)]
  congr 1
  field_simp [(pb x).ne']

private theorem mapped (ha : Measurable a) (hb : Measurable b)
    (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x) (f : Lp ℝ 2 (weighted a)) :
    MemLp (fun x => Real.sqrt (a x / b x) * f x) 2 (weighted b) := by
  refine ⟨((ha.div hb).sqrt.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable, ?_⟩
  rw [scale ha hb pa pb]
  exact (Lp.memLp f).2

private theorem ac (ha : Measurable a) (pa : ∀ x, 0 < a x) :
    (volume : Measure ℝ) ≪ weighted a :=
  withDensity_absolutelyContinuous' ha.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (pa x)).ne')

private noncomputable def op (ha : Measurable a) (hb : Measurable b)
    (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x) (f : Lp ℝ 2 (weighted a)) :=
  (mapped ha hb pa pb f).toLp _

private theorem undo (ha : Measurable a) (hb : Measurable b)
    (pa : ∀ x, 0 < a x) (pb : ∀ x, 0 < b x) (f : Lp ℝ 2 (weighted a)) :
    op hb ha pb pa (op ha hb pa pb f) = f := by
  ext1
  apply (withDensity_absolutelyContinuous volume _).ae_eq
  filter_upwards [(ac ha pa).ae_eq (mapped hb ha pb pa (op ha hb pa pb f)).coeFn_toLp,
    (ac hb pb).ae_eq (mapped ha hb pa pb f).coeFn_toLp] with x hx hy
  unfold op at *
  rw [hx, hy, ← mul_assoc, ← Real.sqrt_mul (div_nonneg (pb x).le (pa x).le)]
  have h : b x / a x * (a x / b x) = 1 := by field_simp [(pa x).ne', (pb x).ne']
  rw [h, Real.sqrt_one, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_362493_c2.main := by
  intro k b hb pb a
  have ha : Measurable a := by unfold a; fun_prop
  have pa (x : ℝ) : 0 < a x := by unfold a; positivity
  let T : Lp ℝ 2 (weighted a) ≃ₗᵢ[ℝ] Lp ℝ 2 (weighted b) := {
    toFun := op ha hb pa pb
    invFun := op hb ha pb pa
    left_inv := undo ha hb pa pb
    right_inv := undo hb ha pb pa
    map_add' := by
      intro f g
      ext1
      have hu := (withDensity_absolutelyContinuous volume (fun x => ENNReal.ofReal (b x))).ae_eq
        ((ac ha pa).ae_eq (Lp.coeFn_add f g))
      filter_upwards [hu, (mapped ha hb pa pb (f+g)).coeFn_toLp,
        Lp.coeFn_add (op ha hb pa pb f) (op ha hb pa pb g),
        (mapped ha hb pa pb f).coeFn_toLp, (mapped ha hb pa pb g).coeFn_toLp]
        with x hx hy hz hf hg
      simp only [op, Pi.add_apply] at *
      rw [hy, hz, hx, hf, hg, mul_add]
    map_smul' := by
      intro c f
      ext1
      have hu := (withDensity_absolutelyContinuous volume (fun x => ENNReal.ofReal (b x))).ae_eq
        ((ac ha pa).ae_eq (Lp.coeFn_smul c f))
      filter_upwards [hu, (mapped ha hb pa pb (c • f)).coeFn_toLp,
        Lp.coeFn_smul c (op ha hb pa pb f), (mapped ha hb pa pb f).coeFn_toLp]
        with x hx hy hz hf
      simp only [op, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at *
      rw [hy, hz, hx, hf, mul_left_comm]
    norm_map' := by
      intro f
      change ‖(mapped ha hb pa pb f).toLp _‖ = ‖f‖
      rw [Lp.norm_toLp, scale ha hb pa pb, Lp.norm_def] }
  exact ⟨T, fun f => (ac hb pb).ae_eq (mapped ha hb pa pb f).coeFn_toLp,
    fun g => (ac ha pa).ae_eq (mapped hb ha pb pa g).coeFn_toLp⟩
