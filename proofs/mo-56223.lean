import OMAStatements.S_mo_56223
import Mathlib

namespace OMA.W282D

open MeasureTheory Set SchwartzMap LineDeriv
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem integ (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (ψ : 𝓢(E, ℝ)) (c : E) :
    Integrable (fun x => f x * ψ (x + c)) μ := by
  have hm : AEStronglyMeasurable (fun x => ψ (x + c)) μ :=
    (ψ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have := hf.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 ψ) hm
    (Filter.Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℝ ψ (x + c))
  simpa [mul_comm] using this

noncomputable def Tm (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (t : ℝ) :
    𝓢(E, ℝ) →L[ℝ] ℝ :=
  SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℝ) (σ := RingHom.id ℝ)
    (fun φ => ∫ x, f x * φ (x + t • h) ∂μ)
    (by
      intro φ ψ
      simp only [_root_.add_apply, mul_add]
      exact integral_add (integ μ f hf φ _) (integ μ f hf ψ _))
    (by
      intro a φ
      simp only [_root_.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [← integral_const_mul]
      congr 1; funext x; ring)
    (by
      refine ⟨{(0, 0)}, ∫ x, ‖f x‖ ∂μ, integral_nonneg (fun x => norm_nonneg _), ?_⟩
      intro φ
      simp only [Finset.sup_singleton]
      have h1 : ‖∫ x, f x * φ (x + t • h) ∂μ‖ ≤ ∫ x, ‖f x‖ * SchwartzMap.seminorm ℝ 0 0 φ ∂μ := by
        apply norm_integral_le_of_norm_le (hf.norm.mul_const _)
        refine Filter.Eventually.of_forall fun x => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)
      rw [integral_mul_const] at h1
      exact h1)

theorem hasDeriv (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (φ : 𝓢(E, ℝ))
    (t : ℝ) : HasDerivAt (fun s => Tm μ f hf h s φ) (Tm μ f hf h t (∂_{h} φ)) t := by
  show HasDerivAt (fun s => ∫ x, f x * φ (x + s • h) ∂μ)
    (∫ x, f x * (∂_{h} φ) (x + t • h) ∂μ) t
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := t)
    (F := fun s x => f x * φ (x + s • h)) (F' := fun s x => f x * (∂_{h} φ) (x + s • h))
    (bound := fun x => ‖f x‖ * SchwartzMap.seminorm ℝ 0 0 (∂_{h} φ))
    (s := univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (integ μ f hf φ _).aestronglyMeasurable)
    (integ μ f hf φ _) (integ μ f hf (∂_{h} φ) _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ _ _) (norm_nonneg _))
    (hf.norm.mul_const _)
    (Filter.Eventually.of_forall fun x s _ => by
      have h1 : HasDerivAt (fun s : ℝ => x + s • h) h s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_add x
      have h2 := (φ.hasFDerivAt (x + s • h)).comp_hasDerivAt s h1
      have h3 := h2.const_mul (f x)
      simpa [SchwartzMap.lineDerivOp_apply_eq_fderiv] using h3)
  exact key.2

theorem deriv_eq (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (φ : 𝓢(E, ℝ)) :
    deriv (fun s => Tm μ f hf h s φ) = fun t => Tm μ f hf h t (∂_{h} φ) := by
  funext t; exact (hasDeriv μ f hf h φ t).deriv

theorem contDiff_nat (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (n : ℕ) :
    ∀ φ : 𝓢(E, ℝ), ContDiff ℝ n (fun s => Tm μ f hf h s φ) := by
  induction n with
  | zero =>
    intro φ
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hasDeriv μ f hf h φ t).continuousAt)
  | succ n ih =>
    intro φ
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast]
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDeriv μ f hf h φ t).differentiableAt, by simp, ?_⟩
    rw [deriv_eq]
    exact ih _

theorem contDiff_top (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E)
    (φ : 𝓢(E, ℝ)) : ContDiff ℝ ∞ (fun s => Tm μ f hf h s φ) :=
  contDiff_infty.2 fun n => contDiff_nat μ f hf h n φ

theorem iter (μ : Measure E) (f : E → ℝ) (hf : Integrable f μ) (h : E) (k : ℕ) :
    ∀ φ : 𝓢(E, ℝ), iteratedDeriv k (fun s => Tm μ f hf h s φ) =
      fun t => Tm μ f hf h t ((fun ψ : 𝓢(E, ℝ) ↦ ∂_{h} ψ)^[k] φ) := by
  induction k with
  | zero => intro φ; simp
  | succ k ih =>
    intro φ
    rw [iteratedDeriv_succ', deriv_eq, ih]
    rfl

end OMA.W282D

open MeasureTheory Set SchwartzMap LineDeriv in
open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_56223.main := by
  intro E _ _ _ _ μ f hf h
  refine ⟨OMA.W282D.Tm μ f hf h, fun t φ => rfl, fun φ => OMA.W282D.contDiff_top μ f hf h φ,
    fun φ k t => by rw [OMA.W282D.iter], ?_⟩
  intro φ n a b hab
  have hcd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
      (fun s => OMA.W282D.Tm μ f hf h s φ) (uIcc a b) :=
    ((OMA.W282D.contDiff_top μ f hf h φ).of_le (by exact_mod_cast le_top)).contDiffOn
  have key := taylor_integral_remainder (x := b) (x₀ := a) (n := n) hcd
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_uIcc hab
  have hw : ∀ k t, t ∈ uIcc a b →
      iteratedDerivWithin k (fun s => OMA.W282D.Tm μ f hf h s φ) (uIcc a b) t =
        OMA.W282D.Tm μ f hf h t ((fun ψ : 𝓢(E, ℝ) ↦ ∂_{h} ψ)^[k] φ) := by
    intro k t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      ((OMA.W282D.contDiff_top μ f hf h φ).contDiffAt.of_le (by exact_mod_cast le_top)) ht,
      OMA.W282D.iter]
  rw [taylor_within_apply] at key
  have ha : a ∈ uIcc a b := left_mem_uIcc
  simp only [hw _ a ha] at key
  rw [key]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [hw _ t ht]
