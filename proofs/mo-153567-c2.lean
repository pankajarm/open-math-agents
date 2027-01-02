import OMAStatements.S_mo_153567_c2
import Mathlib

open scoped RealInnerProductSpace

namespace Mo153567c2

open OMA.S_mo_153567_c2

/-- Chain rule for the reparametrisation `s ↦ f (s / c)`. -/
lemma hasDerivAt_rescale {f : ℝ → E3} {f' : ℝ → E3} (hf : ∀ s, HasDerivAt f (f' s) s)
    (c : ℝ) (_hc : 0 < c) (s : ℝ) :
    HasDerivAt (fun u => f (u / c)) ((1 / c) • f' (s / c)) s := by
  have h1 : HasDerivAt (fun u : ℝ => u / c) (1 / c) s := by
    simpa using (hasDerivAt_id s).div_const c
  have h2 := (hf (s / c)).scomp s h1
  simpa [Function.comp_def] using h2

lemma rescale_frenet (γ T N B : ℝ → E3) (κ τ : ℝ → ℝ) (h : IsFrenetCurve γ T N B κ τ)
    (c : ℝ) (hc : 0 < c) :
    IsFrenetCurve (fun s => c • γ (s / c)) (fun s => T (s / c)) (fun s => N (s / c))
      (fun s => B (s / c)) (fun s => κ (s / c) / c) (fun s => τ (s / c) / c) := by
  obtain ⟨hγ, hT, hN, hB, hON, hκ⟩ := h
  have hc0 : c ≠ 0 := hc.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    have h := (hasDerivAt_rescale hγ c hc s).const_smul c
    refine h.congr_deriv ?_
    rw [smul_smul, mul_one_div_cancel hc0, one_smul]
  · intro s
    refine (hasDerivAt_rescale hT c hc s).congr_deriv ?_
    simp only [smul_smul]
    congr 1
    ring
  · intro s
    refine (hasDerivAt_rescale hN c hc s).congr_deriv ?_
    simp only [smul_add, smul_smul]
    congr 2 <;> ring
  · intro s
    refine (hasDerivAt_rescale hB c hc s).congr_deriv ?_
    simp only [smul_smul]
    congr 1
    ring
  · intro s
    exact hON (s / c)
  · intro s
    exact div_pos (hκ (s / c)) hc

lemma rescale_pairs (κ τ : ℝ → ℝ) (h : RealizesAllPairs κ τ) (c : ℝ) (hc : 0 < c) :
    RealizesAllPairs (fun s => κ (s / c) / c) (fun s => τ (s / c) / c) := by
  intro k t hk
  obtain ⟨s₀, hs₁, hs₂⟩ := h (c * k) (c * t) (mul_pos hc hk)
  refine ⟨c * s₀, ?_, ?_⟩
  · have : c * s₀ / c = s₀ := by field_simp
    simp only [this, hs₁]
    field_simp
  · have : c * s₀ / c = s₀ := by field_simp
    simp only [this, hs₂]
    field_simp

lemma rescale_ball (γ : ℝ → E3) (c : ℝ) (hc : 0 < c) (p : E3) (R : ℝ)
    (h : ∀ s, γ s ∈ Metric.closedBall p R) (s : ℝ) :
    c • γ (s / c) ∈ Metric.closedBall (c • p) (c * R) := by
  have h1 := h (s / c)
  rw [Metric.mem_closedBall] at h1 ⊢
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left h1 hc.le

end Mo153567c2

open Mo153567c2 OMA.S_mo_153567_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_153567_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ T N B κ τ h c hc
    exact ⟨rescale_frenet γ T N B κ τ h c hc, fun hp => rescale_pairs κ τ hp c hc,
      fun p R hR => rescale_ball γ c hc p R hR⟩
  · intro R R' hR hR' hfit
    obtain ⟨γ, T, N, B, κ, τ, p, hF, hP, hball⟩ := hfit
    set c := R' / R with hcdef
    have hc : 0 < c := div_pos hR' hR
    refine ⟨fun s => c • γ (s / c), fun s => T (s / c), fun s => N (s / c), fun s => B (s / c),
      fun s => κ (s / c) / c, fun s => τ (s / c) / c, c • p, rescale_frenet γ T N B κ τ hF c hc,
      rescale_pairs κ τ hP c hc, ?_⟩
    intro s
    have h := rescale_ball γ c hc p R hball s
    have hcR : c * R = R' := by rw [hcdef]; field_simp
    rwa [hcR] at h
  · rintro ⟨γ, T, N, B, κ, τ, p, hF, -, hball⟩
    obtain ⟨hγ, -, -, -, hON, -⟩ := hF
    have hconst : ∀ s, γ s = p := fun s => by
      have := hball s
      rwa [Metric.closedBall_zero, Set.mem_singleton_iff] at this
    have hfun : γ = fun _ => p := funext hconst
    have h0 := hγ 0
    rw [hfun] at h0
    have hT0 : T 0 = 0 := (hasDerivAt_const (0 : ℝ) p).unique h0 |>.symm
    have := (hON 0).1
    rw [hT0, norm_zero] at this
    exact zero_ne_one this
