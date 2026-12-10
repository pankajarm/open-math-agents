import OMAStatements.S_mo_428658
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_428658.main := by
  intro n M μ _ _
  have hent : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ, ∀ i j, |R.val i j| ≤ 1 := by
    intro R i j
    have hR : R.val * star R.val = 1 := Matrix.mem_unitaryGroup_iff.mp R.prop
    have hii := congrFun (congrFun hR i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply_eq] at hii
    have hle : R.val i j * R.val i j ≤ ∑ k, R.val i k * R.val i k :=
      Finset.single_le_sum (f := fun k => R.val i k * R.val i k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [hii] at hle
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (R.val i j + 1), sq_nonneg (R.val i j - 1)]
  have htr : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ,
      |Matrix.trace (R.val * M)| ≤ OMA.S_mo_428658.entrySum M := by
    intro R
    unfold OMA.S_mo_428658.entrySum
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    calc |∑ i, ∑ j, R.val i j * M j i| ≤ ∑ i, ∑ j, |R.val i j * M j i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |M j i| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hent R i j)
      _ = ∑ i, ∑ j, |M i j| := Finset.sum_comm
  have hcont : Continuous fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      Real.exp (Matrix.trace (R.val * M)) := by
    have hv : Continuous fun R : Matrix.orthogonalGroup (Fin n) ℝ => R.val :=
      continuous_induced_dom
    exact Real.continuous_exp.comp ((hv.matrix_mul continuous_const).matrix_trace)
  have hint : MeasureTheory.Integrable (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      Real.exp (Matrix.trace (R.val * M))) μ := by
    refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable
      (Real.exp (OMA.S_mo_428658.entrySum M)) (Filter.Eventually.of_forall fun R => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (htr R))
  constructor
  · have h := MeasureTheory.integral_mono (MeasureTheory.integrable_const
      (Real.exp (-OMA.S_mo_428658.entrySum M))) hint (fun R => Real.exp_le_exp.mpr
        (neg_le_of_abs_le (htr R)))
    simpa using h
  · have h := MeasureTheory.integral_mono hint (MeasureTheory.integrable_const
      (Real.exp (OMA.S_mo_428658.entrySum M))) (fun R => Real.exp_le_exp.mpr
        ((le_abs_self _).trans (htr R)))
    simpa using h
