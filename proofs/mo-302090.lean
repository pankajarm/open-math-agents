import OMAStatements.S_mo_302090
import Mathlib

theorem OMA.S_mo_302090.aux_fd {n m : ℕ} (f : OMA.S_mo_302090.E n → ℝ)
    (hf : Differentiable ℝ f) (L : OMA.S_mo_302090.E m →L[ℝ] OMA.S_mo_302090.E n)
    (x : OMA.S_mo_302090.E n) (θ u : OMA.S_mo_302090.E m) :
    fderiv ℝ (fun a => f (x - L a)) θ u = - fderiv ℝ f (x - L θ) (L u) := by
  have h1 : HasFDerivAt (fun a => x - L a) (-L) θ := by
    exact (L.hasFDerivAt (x := θ)).const_sub x
  have h2 := (hf (x - L θ)).hasFDerivAt.comp θ h1
  show fderiv ℝ (f ∘ fun a => x - L a) θ u = _
  rw [h2.fderiv]
  simp

theorem OMA.S_mo_302090.aux_p1 {n m : ℕ} (f : OMA.S_mo_302090.E n → ℝ)
    (hf : Differentiable ℝ f) (L : OMA.S_mo_302090.E m →L[ℝ] OMA.S_mo_302090.E n)
    (θ u v : OMA.S_mo_302090.E m) :
    OMA.S_mo_302090.parameterForm f L θ u v = OMA.S_mo_302090.spatialForm f (L u) (L v) := by
  unfold OMA.S_mo_302090.parameterForm OMA.S_mo_302090.spatialForm
  simp only [OMA.S_mo_302090.aux_fd f hf, neg_mul_neg]
  exact MeasureTheory.integral_sub_right_eq_self
    (fun y => fderiv ℝ f y (L u) * fderiv ℝ f y (L v) / f y) (L θ)

theorem OMA.solution : type_of% @OMA.S_mo_302090.main := by
  refine ⟨fun n m f hf L θ u v => OMA.S_mo_302090.aux_p1 f hf L θ u v, ?_⟩
  intro n f hf b hint θ
  simp only [OMA.S_mo_302090.aux_p1 f hf, OMA.S_mo_302090.spatialForm,
    ContinuousLinearMap.id_apply]
  simp only [← sq]
  rw [← MeasureTheory.integral_finsetSum _ (fun i _ => hint i)]
  congr 1
  ext x
  rw [Finset.sum_div]
