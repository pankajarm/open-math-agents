import OMAStatements.S_mo_344331
import Mathlib
-- Credit: @pankajarm

namespace OMA.P344331

open OMA.S_mo_344331 Filter Topology

theorem hadamard_eq (a b : ℂ) (F : Finset ℂ) (s : ℂ) :
    hadamardTrunc a b F s = truncLambda a (b + ∑ ρ ∈ F, ρ⁻¹) F s := by
  unfold hadamardTrunc truncLambda
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, add_mul, Complex.exp_add, Finset.sum_mul]
  have : ∑ i ∈ F, s / i = ∑ i ∈ F, i⁻¹ * s := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, mul_comm]
  rw [this]; ring

theorem prod_deriv (F : Finset ℂ) (s : ℂ) (h0 : ∀ ρ ∈ F, ρ ≠ 0) (hs : ∀ ρ ∈ F, s ≠ ρ) :
    HasDerivAt (fun t => ∏ ρ ∈ F, (1 - t / ρ))
      ((∏ ρ ∈ F, (1 - s / ρ)) * ∑ ρ ∈ F, (s - ρ)⁻¹) s := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (1 : ℂ)
  | @insert a T ha ih =>
    have h0' : ∀ ρ ∈ T, ρ ≠ 0 := fun ρ hρ => h0 ρ (Finset.mem_insert_of_mem hρ)
    have hs' : ∀ ρ ∈ T, s ≠ ρ := fun ρ hρ => hs ρ (Finset.mem_insert_of_mem hρ)
    have ha0 : a ≠ 0 := h0 a (Finset.mem_insert_self a T)
    have hsa : s - a ≠ 0 := sub_ne_zero.mpr (hs a (Finset.mem_insert_self a T))
    have h1 : HasDerivAt (fun t : ℂ => 1 - t / a) (-(1 / a)) s := by
      simpa using ((hasDerivAt_id s).div_const a).const_sub 1
    have := h1.mul (ih h0' hs')
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine this.congr_deriv ?_
    have e : (1 - s / a) * (s - a)⁻¹ = -(1 / a) := by
      field_simp; ring
    linear_combination (-(∏ ρ ∈ T, (1 - s / ρ))) * e

theorem trunc_deriv (a c : ℂ) (F : Finset ℂ) (s : ℂ) (h0 : ∀ ρ ∈ F, ρ ≠ 0)
    (hs : ∀ ρ ∈ F, s ≠ ρ) :
    HasDerivAt (truncLambda a c F) (truncLambda a c F s * logDerivSum c F s) s := by
  have he : HasDerivAt (fun t : ℂ => Complex.exp (c * t)) (Complex.exp (c * s) * c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).cexp
  have := (he.const_mul a).mul (prod_deriv F s h0 hs)
  have hf : truncLambda a c F = fun t => a * Complex.exp (c * t) * ∏ ρ ∈ F, (1 - t / ρ) := rfl
  rw [hf]
  refine this.congr_deriv ?_
  simp only [logDerivSum]; ring

theorem refl_sum (k : ℝ) (c : ℂ) (F : Finset ℂ) (s : ℂ)
    (hF : ∀ ρ ∈ F, (k : ℂ) - starRingEnd ℂ ρ ∈ F) :
    starRingEnd ℂ (logDerivSum c F (starRingEnd ℂ s)) + logDerivSum c F ((k : ℂ) - s) =
      (2 * c.re : ℂ) := by
  unfold logDerivSum
  have hsum : ∑ ρ ∈ F, ((k : ℂ) - s - ρ)⁻¹ = ∑ ρ ∈ F, (starRingEnd ℂ ρ - s)⁻¹ := by
    symm
    refine Finset.sum_nbij' (fun ρ => (k : ℂ) - starRingEnd ℂ ρ)
      (fun ρ => (k : ℂ) - starRingEnd ℂ ρ) hF hF ?_ ?_ ?_
    · intro ρ _; simp [Complex.conj_ofReal]
    · intro ρ _; simp [Complex.conj_ofReal]
    · intro ρ _; congr 1; ring
  rw [map_add, map_sum, hsum]
  have hc : ∀ ρ ∈ F, starRingEnd ℂ (starRingEnd ℂ s - ρ)⁻¹ + (starRingEnd ℂ ρ - s)⁻¹ = 0 := by
    intro ρ _
    rw [map_inv₀, map_sub, Complex.conj_conj, ← neg_sub, inv_neg]; ring
  have : starRingEnd ℂ c + c = (2 * c.re : ℂ) := by
    apply Complex.ext <;> simp; ring
  calc _ = (starRingEnd ℂ c + c) + ∑ ρ ∈ F, (starRingEnd ℂ (starRingEnd ℂ s - ρ)⁻¹
        + (starRingEnd ℂ ρ - s)⁻¹) := by rw [Finset.sum_add_distrib]; ring
    _ = _ := by rw [Finset.sum_eq_zero hc, add_zero, this]

theorem re_zero (Λ : ℂ → ℂ) (k : ℝ) (ω c s L₁ L₂ : ℂ) (F : ℕ → Finset ℂ)
    (hω : ω ≠ 0) (hΛ : Λ (starRingEnd ℂ s) ≠ 0)
    (hfe : ∀ z : ℂ, Λ ((k : ℂ) - z) = ω * starRingEnd ℂ (Λ (starRingEnd ℂ z)))
    (h1 : HasDerivAt Λ L₁ (starRingEnd ℂ s)) (h2 : HasDerivAt Λ L₂ ((k : ℂ) - s))
    (hF : ∀ n ρ, ρ ∈ F n → (k : ℂ) - starRingEnd ℂ ρ ∈ F n)
    (t1 : Tendsto (fun n => logDerivSum c (F n) (starRingEnd ℂ s)) atTop
          (𝓝 (L₁ / Λ (starRingEnd ℂ s))))
    (t2 : Tendsto (fun n => logDerivSum c (F n) ((k : ℂ) - s)) atTop
          (𝓝 (L₂ / Λ ((k : ℂ) - s)))) : c.re = 0 := by
  have d1 : HasDerivAt (fun z => Λ ((k : ℂ) - z)) (L₂ * (-1)) s := by
    have hl : HasDerivAt (fun z : ℂ => (k : ℂ) - z) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (k : ℂ)
    exact h2.comp s hl
  have d2 : HasDerivAt (fun z => ω * starRingEnd ℂ (Λ (starRingEnd ℂ z)))
      (ω * starRingEnd ℂ L₁) s := by
    have := h1.conj_conj
    rw [Complex.conj_conj] at this
    exact this.const_mul ω
  have hfun : (fun z => Λ ((k : ℂ) - z)) = fun z => ω * starRingEnd ℂ (Λ (starRingEnd ℂ z)) :=
    funext hfe
  rw [hfun] at d1
  have hL : L₂ * (-1) = ω * starRingEnd ℂ L₁ := d1.unique d2
  have hv : Λ ((k : ℂ) - s) = ω * starRingEnd ℂ (Λ (starRingEnd ℂ s)) := hfe s
  have hcΛ : starRingEnd ℂ (Λ (starRingEnd ℂ s)) ≠ 0 := by
    rwa [map_ne_zero]
  have key : starRingEnd ℂ (L₁ / Λ (starRingEnd ℂ s)) + L₂ / Λ ((k : ℂ) - s) = 0 := by
    have hL2 : L₂ = -(ω * starRingEnd ℂ L₁) := by linear_combination -hL
    rw [hv, hL2, map_div₀]
    field_simp
    ring
  have t3 := ((Complex.continuous_conj.tendsto _).comp t1).add t2
  rw [key] at t3
  have hconst : (fun n => (starRingEnd ℂ ∘ fun n => logDerivSum c (F n) (starRingEnd ℂ s)) n
      + logDerivSum c (F n) ((k : ℂ) - s)) = fun _ => (2 * c.re : ℂ) := by
    funext n
    exact refl_sum k c (F n) s (hF n)
  rw [hconst] at t3
  have := tendsto_nhds_unique tendsto_const_nhds t3
  have h' : ((2 * c.re : ℝ) : ℂ) = 0 := by push_cast; exact this
  have : 2 * c.re = 0 := by exact_mod_cast h'
  linarith

theorem inv_tendsto (ρ : ℂ) :
    Tendsto (fun σ : ℝ => ((σ : ℂ) - ρ)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun σ : ℝ => (σ : ℂ)) atTop (Bornology.cobounded ℂ) :=
    RCLike.tendsto_ofReal_atTop_cobounded ℂ
  exact tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded ρ).comp h1)

theorem im_tendsto (c : ℂ) (F : Finset ℂ) :
    Tendsto (fun σ : ℝ => (logDerivSum c F (σ : ℂ)).im) atTop (𝓝 c.im) := by
  have : Tendsto (fun σ : ℝ => logDerivSum c F (σ : ℂ)) atTop (𝓝 (c + 0)) := by
    unfold logDerivSum
    refine tendsto_const_nhds.add ?_
    have := tendsto_finsetSum F (fun ρ _ => inv_tendsto ρ)
    simpa using this
  simpa [Function.comp_def] using (Complex.continuous_im.tendsto _).comp this

theorem twist (Λ : ℂ → ℂ) (k θ : ℝ) (ω : ℂ)
    (hfe : ∀ z : ℂ, Λ ((k : ℂ) - z) = ω * starRingEnd ℂ (Λ (starRingEnd ℂ z))) (z : ℂ) :
    Complex.exp (Complex.I * (θ : ℂ) * ((k : ℂ) - z)) * Λ ((k : ℂ) - z) =
      (Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) * ω) *
        starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ) * starRingEnd ℂ z) *
          Λ (starRingEnd ℂ z)) := by
  rw [hfe, map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  have : Complex.I * (θ : ℂ) * ((k : ℂ) - z) = Complex.I * (θ : ℂ) * (k : ℂ) +
      (-Complex.I * (θ : ℂ) * z) := by ring
  rw [this, Complex.exp_add]; ring

theorem norm_twist (k θ : ℝ) (ω : ℂ) :
    ‖Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) * ω‖ = ‖ω‖ := by
  rw [norm_mul, Complex.norm_exp]
  simp

theorem explicit (k θ : ℝ) (z : ℂ) :
    truncLambda 1 (Complex.I * (θ : ℂ)) ∅ ((k : ℂ) - z) =
      Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) *
        starRingEnd ℂ (truncLambda 1 (Complex.I * (θ : ℂ)) ∅ (starRingEnd ℂ z)) := by
  simp only [truncLambda, Finset.prod_empty, one_mul, mul_one]
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj]
  rw [← Complex.exp_add]; congr 1; ring

end OMA.P344331

open OMA.S_mo_344331 OMA.P344331 in
theorem OMA.solution : type_of% @OMA.S_mo_344331.main := by
  refine ⟨⟨hadamard_eq, fun a c F s h0 hs => trunc_deriv a c F s h0 hs⟩,
    ⟨refl_sum, re_zero⟩, ⟨im_tendsto, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c F hc ht
    have h := tendsto_nhds_unique (im_tendsto c F) ht
    exact Complex.ext hc h
  · intro Λ k θ ω hfe
    exact ⟨twist Λ k θ ω hfe, norm_twist k θ ω⟩
  · intro k θ hθ
    refine ⟨by simp, ?_, explicit k θ⟩
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
