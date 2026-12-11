import OMAStatements.S_mo_235774
import Mathlib

namespace W256

open OMA.S_mo_235774

lemma gc_neg (f : ℝ × ℝ → ℝ) (i : Fin 2) (x : ℝ × ℝ) :
    gradComponent (fun p => -f p) i x = -gradComponent f i x := by
  unfold gradComponent
  split_ifs
  · exact deriv.neg
  · exact deriv.neg

lemma st_neg (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    structureTensor (fun p => -f p) x = structureTensor f x := by
  unfold structureTensor
  ext i j
  simp only [gc_neg, neg_mul_neg]

lemma gc_sq0 (x : ℝ × ℝ) : gradComponent (fun p : ℝ × ℝ => p.1 ^ 2) 0 x = 2 * x.1 := by
  simp [gradComponent]

lemma gc_sq1 (x : ℝ × ℝ) : gradComponent (fun p : ℝ × ℝ => p.1 ^ 2) 1 x = 0 := by
  simp [gradComponent]

lemma tr_sq : (hessian (fun p : ℝ × ℝ => p.1 ^ 2) 0).trace = 2 := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag, hessian]
  have h0 : gradComponent (fun p : ℝ × ℝ => p.1 ^ 2) 0 = fun x => 2 * x.1 := funext gc_sq0
  have h1 : gradComponent (fun p : ℝ × ℝ => p.1 ^ 2) 1 = fun x => 0 := funext gc_sq1
  rw [h0, h1]
  simp [gradComponent]

lemma tr_negsq : (hessian (fun p : ℝ × ℝ => -(p.1 ^ 2)) 0).trace = -2 := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag, hessian]
  have h0 : gradComponent (fun p : ℝ × ℝ => -(p.1 ^ 2)) 0 = fun x => -(2 * x.1) := by
    funext x; rw [gc_neg (fun p : ℝ × ℝ => p.1 ^ 2), gc_sq0]
  have h1 : gradComponent (fun p : ℝ × ℝ => -(p.1 ^ 2)) 1 = fun x => -0 := by
    funext x; rw [gc_neg (fun p : ℝ × ℝ => p.1 ^ 2), gc_sq1]
  rw [h0, h1]
  simp [gradComponent]

lemma gc_zero (i : Fin 2) : gradComponent (fun _ : ℝ × ℝ => (0:ℝ)) i = fun _ => 0 := by
  funext x; simp [gradComponent]

lemma gc_lin0 : gradComponent (fun p : ℝ × ℝ => p.1) 0 = fun _ => 1 := by
  funext x; simp [gradComponent]

lemma gc_lin1 : gradComponent (fun p : ℝ × ℝ => p.1) 1 = fun _ => 0 := by
  funext x; simp [gradComponent]

lemma gc_const (c : ℝ) (i : Fin 2) : gradComponent (fun _ : ℝ × ℝ => c) i = fun _ => 0 := by
  funext x; simp [gradComponent]

lemma hess_lin (x : ℝ × ℝ) : hessian (fun p : ℝ × ℝ => p.1) x = hessian (fun _ => (0:ℝ)) x := by
  ext i j
  simp only [hessian]
  fin_cases j
  · simp [gc_lin0, gc_zero, gc_const]
  · simp [gc_lin1, gc_zero]

lemma gauss : ∫ z : ℝ × ℝ, Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) = Real.pi := by
  have h : (fun z : ℝ × ℝ => Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) =
      fun z => Real.exp (-1 * z.1 ^ 2) * Real.exp (-1 * z.2 ^ 2) := by
    funext z; rw [← Real.exp_add]; ring_nf
  rw [h, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.integral_prod_mul (fun x : ℝ => Real.exp (-1 * x ^ 2))
      (fun y : ℝ => Real.exp (-1 * y ^ 2)),
    integral_gaussian]
  simp only [div_one]
  rw [Real.mul_self_sqrt Real.pi_pos.le]

lemma st_zero : (structureTensor (fun _ : ℝ × ℝ => (0:ℝ)) 0).trace = 0 := by
  simp [Matrix.trace, structureTensor, gc_zero]

lemma st_lin : (structureTensor (fun p : ℝ × ℝ => p.1) 0).trace = Real.pi := by
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag, structureTensor, gc_lin0, gc_lin1]
  simp only [mul_one, mul_zero, MeasureTheory.integral_zero, add_zero]
  exact gauss

end W256

open W256 in
theorem OMA.solution : type_of% @OMA.S_mo_235774.main := by
  refine ⟨⟨fun p => p.1 ^ 2, fun p => -(p.1 ^ 2), contDiff_fst.pow 2, (contDiff_fst.pow 2).neg,
    fun x => (st_neg (fun p : ℝ × ℝ => p.1 ^ 2) x).symm, ?_⟩,
    ⟨fun p => p.1, fun _ => 0, contDiff_fst, contDiff_const, fun x => hess_lin x, ?_⟩⟩
  · rw [tr_sq, tr_negsq]; norm_num
  · rw [st_lin, st_zero]; exact Real.pi_pos.ne'

