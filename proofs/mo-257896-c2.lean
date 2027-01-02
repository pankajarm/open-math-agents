import OMAStatements.S_mo_257896_c2
import Mathlib

namespace P257896
open MeasureTheory OMA.S_mo_257896_c2

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A]

lemma real_smul (r : ℝ) (a : A) : r • a = (r : ℂ) • a := (Complex.coe_smul r a).symm

lemma lin_expand (D : ℂ →L[ℝ] A) (c : ℂ) : D c = (c.re : ℂ) • D 1 + (c.im : ℂ) • D Complex.I := by
  have h : c = c.re • (1 : ℂ) + c.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul, real_smul, real_smul]

lemma holo_real {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    HasFDerivAt f (deriv f z • (1 : ℂ →L[ℝ] ℂ)) z := hf.hasDerivAt.complexToReal_fderiv

lemma comp_real {f : ℂ → ℂ} {ψ : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hψ : DifferentiableAt ℝ ψ (f z)) :
    HasFDerivAt (fun x => ψ (f x)) ((fderiv ℝ ψ (f z)).comp (deriv f z • (1 : ℂ →L[ℝ] ℂ))) z :=
  hψ.hasFDerivAt.comp z (holo_real hf)

lemma dbar_pull {f g : ℂ → ℂ} {ψ : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (hψ : DifferentiableAt ℝ ψ (f z)) :
    dbar (pull g f ψ) z = (g z * (starRingEnd ℂ) (deriv f z)) • dbar ψ (f z) := by
  have h := ((holo_real hg).smul (comp_real hf hψ)).fderiv
  have e : pull g f ψ = g • fun x => ψ (f x) := rfl
  unfold dbar
  rw [e, h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  rw [lin_expand _ (deriv f z), lin_expand _ (deriv f z * Complex.I)]
  generalize fderiv ℝ ψ (f z) 1 = p
  generalize fderiv ℝ ψ (f z) Complex.I = q
  have hc : (starRingEnd ℂ) (deriv f z) = (deriv f z).re - (deriv f z).im * Complex.I := by
    apply Complex.ext <;> simp
  rw [hc]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, zero_add, add_zero, Complex.ofReal_neg]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

lemma del_pull {f g : ℂ → ℂ} {ψ : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (hψ : DifferentiableAt ℝ ψ (f z)) :
    del (pullBar g f ψ) z = ((starRingEnd ℂ) (g z) * deriv f z) • del ψ (f z) := by
  have hc : HasFDerivAt (fun x => (starRingEnd ℂ) (g x))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (deriv g z • (1 : ℂ →L[ℝ] ℂ))) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (holo_real hg)
  have h := (hc.smul (comp_real hf hψ)).fderiv
  have e : pullBar g f ψ = (fun x => (starRingEnd ℂ) (g x)) • fun x => ψ (f x) := rfl
  unfold del
  rw [e, h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, mul_one, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_mul, Complex.conj_I]
  rw [lin_expand _ (deriv f z), lin_expand _ (deriv f z * Complex.I)]
  generalize fderiv ℝ ψ (f z) 1 = p
  generalize fderiv ℝ ψ (f z) Complex.I = q
  have hc : deriv f z = (deriv f z).re + (deriv f z).im * Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hc]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, zero_add, add_zero, Complex.ofReal_neg]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

lemma density {f g : ℂ → ℂ} {ψ ψb : ℂ → A} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hg : DifferentiableAt ℂ g z) (h2 : g z ^ 2 = deriv f z) (hψ : DifferentiableAt ℝ ψ (f z))
    (hψb : DifferentiableAt ℝ ψb (f z)) :
    lagrangian 0 (pull g f ψ) (pullBar g f ψb) z =
      ((‖deriv f z‖ ^ 2 : ℝ) : ℂ) • lagrangian 0 ψ ψb (f z) := by
  unfold lagrangian
  rw [dbar_pull hf hg hψ, del_pull hf hg hψb]
  have hn : ((‖deriv f z‖ ^ 2 : ℝ) : ℂ) = deriv f z * (starRingEnd ℂ) (deriv f z) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hn, zero_smul, zero_smul, add_zero, add_zero, smul_add]
  unfold pull pullBar
  rw [smul_mul_smul_comm, smul_mul_smul_comm]
  congr 2
  · rw [← h2]; ring
  · rw [← h2, map_pow]; ring

lemma det_mul (c : ℂ) : (c • (1 : ℂ →L[ℝ] ℂ)).det = ‖c‖ ^ 2 := by
  have : ((c • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    ext <;> simp
  rw [ContinuousLinearMap.det, this, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

lemma const_lag (m : ℂ) (a b : A) (z : ℂ) :
    lagrangian m (fun _ => a) (fun _ => b) z = m • (a * b) := by
  simp [lagrangian, dbar, del]

end P257896

open P257896 MeasureTheory OMA.S_mo_257896_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_257896_c2.main := by
  intro A _ _ _
  refine ⟨?_, ?_⟩
  · intro U f g ψ ψb hU hf hi hg h2 hψ
    have hd : ∀ z ∈ U, lagrangian 0 (pull g f ψ) (pullBar g f ψb) z =
        ((‖deriv f z‖ ^ 2 : ℝ) : ℂ) • lagrangian 0 ψ ψb (f z) := fun z hz =>
      density (hf.differentiableAt (hU.mem_nhds hz)) (hg.differentiableAt (hU.mem_nhds hz))
        (h2 z hz) (hψ _ ⟨z, hz, rfl⟩).1 (hψ _ ⟨z, hz, rfl⟩).2
    refine ⟨hd, ?_⟩
    unfold action
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet
      (fun z hz => (holo_real (hf.differentiableAt (hU.mem_nhds hz))).hasFDerivWithinAt) hi]
    refine setIntegral_congr_fun hU.measurableSet fun z hz => ?_
    rw [hd z hz, det_mul, abs_of_nonneg (by positivity), real_smul]
  · intro m a b hm hab c hc h
    have e1 : pull (fun _ => c) (fun z : ℂ => 2 * z) (fun _ => a) = fun _ => c • a := rfl
    have e2 : pullBar (fun _ => c) (fun z : ℂ => 2 * z) (fun _ => b) =
      fun _ => (starRingEnd ℂ) c • b := rfl
    have hcn : c * (starRingEnd ℂ) c = 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← norm_pow, hc]; norm_num
    have him : (fun z : ℂ => 2 * z) '' Metric.ball 0 1 = Metric.ball 0 2 := by
      have := smul_unitBall (𝕜 := ℂ) (E := ℂ) (c := 2) (by norm_num)
      rw [← Set.image_smul] at this
      simpa using this
    unfold action at h
    rw [e1, e2, him] at h
    simp only [const_lag, smul_mul_smul_comm, hcn, setIntegral_const, Measure.real,
      Complex.volume_ball] at h
    rw [real_smul, real_smul, smul_smul, smul_smul, smul_smul] at h
    have h3 := sub_eq_zero.2 h
    rw [← sub_smul] at h3
    rcases smul_eq_zero.1 h3 with h4 | h4
    · have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      norm_num at h4
      have h5 : m * (Real.pi : ℂ) = 0 := by linear_combination (-1 / 2) * h4
      exact (mul_ne_zero hm hp) h5
    · exact hab h4
