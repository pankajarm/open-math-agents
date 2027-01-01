import OMAStatements.S_arxiv_2312_09310_c2
import Mathlib

/-!
Proof for the scalar linear-quadratic case of the time-reversed Riccati policy. With `k = B² / R` and
`w(t) = ((1 + c) exp(ωt) + (1 - c) exp(-ωt)) / 2`, `c = (k θ(0) - A) / ω`, every run satisfies `(k θ - A) w = w'` and
`x w = x(0)`. Both follow from Grönwall's inequality, and everything is read off from `w`.
-/

namespace LQRev

open OMA.S_arxiv_2312_09310_c2 Filter Topology Set

lemma H_rho' (A B Q R ξ ϑ : ℝ) (hR : R ≠ 0) :
    deriv (fun ρ => H A B Q R ξ ρ) (ϑ * ξ) = (A - B ^ 2 / R * ϑ) * ξ := by
  have : HasDerivAt (fun ρ => H A B Q R ξ ρ) (0 - B ^ 2 * (2 * (ϑ * ξ)) / (2 * R) + A * ξ) (ϑ * ξ) := by
    unfold H
    have h1 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * (ϑ * ξ)) (ϑ * ξ) := by simpa using hasDerivAt_pow 2 (ϑ * ξ)
    have h2 : HasDerivAt (fun ρ : ℝ => A * ξ * ρ) (A * ξ) (ϑ * ξ) := by
      simpa using (hasDerivAt_id (ϑ * ξ)).const_mul (A * ξ)
    exact ((hasDerivAt_const _ _).sub ((h1.const_mul (B ^ 2)).div_const (2 * R))).add h2
  rw [this.deriv]; field_simp; ring

lemma H_xi (A B Q R ξ ρ : ℝ) : deriv (fun s => H A B Q R s ρ) ξ = Q * ξ + A * ρ := by
  have : HasDerivAt (fun s => H A B Q R s ρ) (Q * (2 * ξ) / 2 - 0 + A * ρ) ξ := by
    unfold H
    have h1 : HasDerivAt (fun ρ : ℝ => ρ ^ 2) (2 * ξ) ξ := by simpa using hasDerivAt_pow 2 ξ
    have h2 : HasDerivAt (fun s : ℝ => A * s * ρ) (A * ρ) ξ := by
      simpa using ((hasDerivAt_id ξ).const_mul A).mul_const ρ
    exact (((h1.const_mul Q).div_const 2).sub (hasDerivAt_const _ _)).add h2
  rw [this.deriv]; ring

lemma loss_eq (A B Q R ξ ϑ φ : ℝ) (hR : R ≠ 0) :
    loss A B Q R ξ ϑ φ = (ξ * (φ - (B ^ 2 / R * ϑ ^ 2 - 2 * A * ϑ - Q))) ^ 2 / 2 := by
  rw [loss, H_rho' _ _ _ _ _ _ hR, H_xi]; ring

/-- The minimiser of the loss is the right-hand side of the Riccati equation. -/
lemma loss_min (A B Q R ξ ϑ d : ℝ) (hR : R ≠ 0) (hξ : ξ ≠ 0)
    (h : ∀ φ, loss A B Q R ξ ϑ d ≤ loss A B Q R ξ ϑ φ) : d = B ^ 2 / R * ϑ ^ 2 - 2 * A * ϑ - Q := by
  have h1 := h (B ^ 2 / R * ϑ ^ 2 - 2 * A * ϑ - Q)
  rw [loss_eq _ _ _ _ _ _ _ hR, loss_eq _ _ _ _ _ _ _ hR, sub_self] at h1
  have h2 : (ξ * (d - (B ^ 2 / R * ϑ ^ 2 - 2 * A * ϑ - Q))) ^ 2 = 0 := by nlinarith [sq_nonneg (ξ * (d - (B ^ 2 / R * ϑ ^ 2 - 2 * A * ϑ - Q)))]
  have h3 := (mul_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h2)).resolve_left hξ
  linarith

/-- Grönwall: a solution of `f' = a f` with continuous `a` and `f 0 = 0` vanishes. -/
lemma zero_of_linear {f a : ℝ → ℝ} {T : ℝ} (ha : ContinuousOn a (Icc 0 T)) (hf : ContinuousOn f (Icc 0 T))
    (h : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (a t * f t) (Ici t) t) (h0 : f 0 = 0) :
    ∀ t ∈ Icc 0 T, f t = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  intro t ht
  have := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := K) (ε := 0) hf h (by simp [h0])
    (fun s hs => by
      rw [norm_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (hK s ⟨hs.1, hs.2.le⟩) (norm_nonneg _)) t ht
  rw [gronwallBound_ε0, zero_mul] at this
  exact norm_le_zero_iff.1 this

noncomputable def w (ω c t : ℝ) : ℝ := ((1 + c) * Real.exp (ω * t) + (1 - c) * Real.exp (-(ω * t))) / 2
noncomputable def w' (ω c t : ℝ) : ℝ := ω * (((1 + c) * Real.exp (ω * t) - (1 - c) * Real.exp (-(ω * t))) / 2)

lemma exp_d (ω t : ℝ) : HasDerivAt (fun t => Real.exp (ω * t)) (Real.exp (ω * t) * ω) t := by
  simpa using ((hasDerivAt_id t).const_mul ω).exp
lemma exp_d' (ω t : ℝ) : HasDerivAt (fun t => Real.exp (-(ω * t))) (Real.exp (-(ω * t)) * (-ω)) t := by
  simpa using ((hasDerivAt_id t).const_mul ω).neg.exp

lemma w_d (ω c t : ℝ) : HasDerivAt (w ω c) (w' ω c t) t := by
  refine HasDerivAt.congr_deriv ((((exp_d ω t).const_mul (1 + c)).add ((exp_d' ω t).const_mul (1 - c))).div_const 2) ?_
  rw [w']; ring
lemma w'_d (ω c t : ℝ) : HasDerivAt (w' ω c) (ω ^ 2 * w ω c t) t := by
  refine HasDerivAt.congr_deriv
    (((((exp_d ω t).const_mul (1 + c)).sub ((exp_d' ω t).const_mul (1 - c))).div_const 2).const_mul ω) ?_
  rw [w]; ring

lemma ee (s : ℝ) : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp

/-- Lower bound for `w`. -/
lemma w_ge {ω c t : ℝ} (hω : 0 < ω) (ht : 0 ≤ t) : min 1 ((1 + c) / 2) * Real.exp (ω * t) ≤ w ω c t := by
  have h1 : Real.exp (-(ω * t)) ≤ Real.exp (ω * t) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hω.le ht])
  have h2 := Real.exp_pos (-(ω * t))
  rw [w]
  rcases le_total c 1 with h | h
  · rw [min_eq_right (by linarith)]; nlinarith
  · rw [min_eq_left (by linarith)]; nlinarith

lemma run_facts {A B Q R : ℝ} (hR : 0 < R) {ω c : ℝ} (hω2 : ω ^ 2 = A ^ 2 + B ^ 2 * Q / R)
    {θ x : ℝ → ℝ} (h : Run A B Q R θ x) (hx : x 0 ≠ 0) (hc : B ^ 2 / R * θ 0 - A = ω * c) :
    ∀ t, 0 ≤ t → (B ^ 2 / R * θ t - A) * w ω c t = w' ω c t ∧ x t * w ω c t = x 0 := by
  have cx : ContinuousOn x (Ici 0) := fun t ht => (h t ht).1.continuousWithinAt
  have cθ : ContinuousOn θ (Ici 0) := fun t ht => (h t ht).2.choose_spec.1.continuousWithinAt
  have dx : ∀ t, 0 ≤ t → HasDerivWithinAt x ((A - B ^ 2 / R * θ t) * x t) (Ici 0) t := fun t ht => by
    have := (h t ht).1
    rwa [H_rho' _ _ _ _ _ _ hR.ne'] at this
  have ca : ContinuousOn (fun t => A - B ^ 2 / R * θ t) (Ici 0) := continuousOn_const.sub (continuousOn_const.mul cθ)
  have nz : ∀ T, 0 ≤ T → x T ≠ 0 := by
    intro T hT h0
    have mt : MapsTo (fun s => T - s) (Icc 0 T) (Ici 0) := fun s hs => by simpa using hs.2
    have cs : ContinuousOn (fun s : ℝ => T - s) (Icc 0 T) := by fun_prop
    have := zero_of_linear (f := fun s => x (T - s)) (a := fun s => -(A - B ^ 2 / R * θ (T - s))) (T := T)
      (ca.comp cs mt).neg (cx.comp cs mt) (fun s hs => by
        have hs' : 0 < T - s := by linarith [hs.2]
        have h1 := ((dx (T - s) hs'.le).hasDerivAt (Ici_mem_nhds hs')).comp_const_sub T s
        refine (HasDerivAt.congr_deriv h1 ?_).hasDerivWithinAt
        ring) (by simpa using h0) T ⟨hT, le_rfl⟩
    exact hx (by simpa using this)
  have dθ : ∀ t, 0 ≤ t → HasDerivWithinAt θ (-(B ^ 2 / R * θ t ^ 2 - 2 * A * θ t - Q)) (Ici 0) t := fun t ht => by
    obtain ⟨d, hd, hm⟩ := (h t ht).2
    rwa [← loss_min A B Q R (x t) (θ t) d hR.ne' (nz t ht) hm]
  have E0 : ∀ t, 0 ≤ t → (B ^ 2 / R * θ t - A) * w ω c t - w' ω c t = 0 := by
    intro T hT
    have dE : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => (B ^ 2 / R * θ t - A) * w ω c t - w' ω c t)
        ((A - B ^ 2 / R * θ t) * ((B ^ 2 / R * θ t - A) * w ω c t - w' ω c t)) (Ici 0) t := by
      intro t ht
      refine HasDerivWithinAt.congr_deriv (((((dθ t ht).const_mul (B ^ 2 / R)).sub_const A).fun_mul
        (w_d ω c t).hasDerivWithinAt).fun_sub (w'_d ω c t).hasDerivWithinAt) ?_
      rw [hω2]; ring
    refine zero_of_linear (f := fun t => (B ^ 2 / R * θ t - A) * w ω c t - w' ω c t)
      (ca.mono Icc_subset_Ici_self) (fun t ht => ((dE t ht.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun t ht => (dE t ht.1).mono (Ici_subset_Ici.2 ht.1)) ?_ T ⟨hT, le_rfl⟩
    simp only [hc, w, w', mul_zero, neg_zero, Real.exp_zero]; ring
  intro T hT
  refine ⟨by linarith [E0 T hT], ?_⟩
  have dX : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => x t * w ω c t - x 0) (0 * (x t * w ω c t - x 0)) (Ici 0) t := by
    intro t ht
    refine HasDerivWithinAt.congr_deriv (((dx t ht).fun_mul (w_d ω c t).hasDerivWithinAt).sub_const (x 0)) ?_
    linear_combination (-x t) * E0 t ht
  have := zero_of_linear (f := fun t => x t * w ω c t - x 0) (a := fun _ => 0) (T := T) continuousOn_const
    (fun t ht => ((dX t ht.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun t ht => (dX t ht.1).mono (Ici_subset_Ici.2 ht.1)) (by simp [w]) T ⟨hT, le_rfl⟩
  linarith

/-- A run exists when `w` has no zero on `[0, ∞)`. -/
lemma run_exists {A B Q R : ℝ} (hB : B ≠ 0) (hR : 0 < R) {ω c : ℝ} (hω2 : ω ^ 2 = A ^ 2 + B ^ 2 * Q / R)
    (hw : ∀ t, 0 ≤ t → w ω c t ≠ 0) (x₀ : ℝ) :
    Run A B Q R (fun t => R / B ^ 2 * (A + w' ω c t / w ω c t)) (fun t => x₀ / w ω c t) := by
  intro t ht
  have h0 := hw t ht
  have hQ : Q = R / B ^ 2 * (ω ^ 2 - A ^ 2) := by rw [hω2]; field_simp; ring
  constructor
  · rw [H_rho' _ _ _ _ _ _ hR.ne']
    refine (HasDerivAt.congr_deriv ((hasDerivAt_const t x₀).fun_div (w_d ω c t) h0) ?_).hasDerivWithinAt
    field_simp; ring
  · refine ⟨B ^ 2 / R * (R / B ^ 2 * (A + w' ω c t / w ω c t)) ^ 2 - 2 * A * (R / B ^ 2 * (A + w' ω c t / w ω c t)) - Q,
      ?_, fun φ => ?_⟩
    · refine (HasDerivAt.congr_deriv ((((w'_d ω c t).fun_div (w_d ω c t) h0).const_add A).const_mul (R / B ^ 2)) ?_).hasDerivWithinAt
      rw [hQ]; field_simp; ring
    · rw [loss_eq _ _ _ _ _ _ _ hR.ne', loss_eq _ _ _ _ _ _ _ hR.ne', sub_self]
      have := sq_nonneg (x₀ / w ω c t * (φ - (B ^ 2 / R * (R / B ^ 2 * (A + w' ω c t / w ω c t)) ^ 2
        - 2 * A * (R / B ^ 2 * (A + w' ω c t / w ω c t)) - Q)))
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      linarith

lemma tend_exp {ω : ℝ} (hω : 0 < ω) : Tendsto (fun t : ℝ => Real.exp (ω * t)) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hω)

lemma tend_exp' {ω : ℝ} (hω : 0 < ω) : Tendsto (fun t : ℝ => Real.exp (-(ω * t))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hω)

/-- If a run exists then `c ≥ -1`. -/
lemma c_ge {ω c : ℝ} (hω : 0 < ω) {x : ℝ → ℝ} (hx : x 0 ≠ 0) (h : ∀ t, 0 ≤ t → x t * w ω c t = x 0) : -1 ≤ c := by
  by_contra hc
  push Not at hc
  have hlim : Tendsto (w ω c) atTop atBot := by
    have h1 : Tendsto (fun t => (1 + c) / 2 * Real.exp (ω * t)) atTop atBot :=
      (tend_exp hω).const_mul_atTop_of_neg (by linarith)
    have h2 : Tendsto (fun t => (1 - c) / 2 * Real.exp (-(ω * t))) atTop (𝓝 ((1 - c) / 2 * 0)) :=
      (tend_exp' hω).const_mul _
    refine (h1.atBot_add h2).congr fun t => ?_
    rw [w]; ring
  obtain ⟨T, hT, hT0⟩ := ((hlim.eventually (eventually_lt_atBot 0)).and (eventually_ge_atTop 0)).exists
  have hcont : ContinuousOn (w ω c) (Icc 0 T) := fun t _ => (w_d ω c t).continuousAt.continuousWithinAt
  have h0 : w ω c 0 = 1 := by simp [w]
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hT0 hcont ⟨hT.le, by rw [h0]; exact zero_le_one⟩
  have := h s hs.1
  rw [hs0, mul_zero] at this
  exact hx this.symm

end LQRev

open LQRev OMA.S_arxiv_2312_09310_c2 Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_09310_c2.main := by
  intro A B Q R hB hQ hR ω θp θm
  have hB2 : 0 < B ^ 2 := by positivity
  have hq : 0 < B ^ 2 * Q / R := by positivity
  have hω2 : ω ^ 2 = A ^ 2 + B ^ 2 * Q / R := Real.sq_sqrt (by positivity)
  have hω : 0 < ω := Real.sqrt_pos.2 (by positivity)
  have hk : 0 < R / B ^ 2 := by positivity
  have hkk : ∀ z, B ^ 2 / R * (R / B ^ 2 * z) = z := fun z => by field_simp
  have hkk' : ∀ z, R / B ^ 2 * (B ^ 2 / R * z) = z := fun z => by field_simp
  have hlt : |A| < ω := abs_lt_of_sq_lt_sq (by rw [hω2]; linarith) hω.le
  have habs := abs_lt.1 hlt
  have hcof : ∀ ϑ : ℝ, B ^ 2 / R * ϑ - A = ω * ((B ^ 2 / R * ϑ - A) / ω) := fun ϑ => by field_simp
  have hθ : ∀ ϑ : ℝ, ϑ - θm = R / B ^ 2 * ω * (1 + (B ^ 2 / R * ϑ - A) / ω) := fun ϑ => by
    have : R / B ^ 2 * ω * (1 + (B ^ 2 / R * ϑ - A) / ω) = R / B ^ 2 * (B ^ 2 / R * ϑ) - R / B ^ 2 * (A - ω) := by
      field_simp; ring
    rw [this, hkk']
  have hkω : 0 < R / B ^ 2 * ω := by positivity
  refine ⟨fun ξ ρ => ⟨⟨-B * ρ / R, ?_⟩, ?_⟩, hω, ?_, ?_, fun ϑ x₀ hx₀ => ⟨?_, fun h => ?_⟩, fun θ x h hx hm => ⟨?_, ?_⟩,
    fun θ x h hx hm t ht => ?_⟩
  · simp only [H]; field_simp; ring
  · rintro _ ⟨a, rfl⟩
    have : ρ * (A * ξ + B * a) + (Q * ξ ^ 2 / 2 + R * a ^ 2 / 2) - H A B Q R ξ ρ = (R * a + B * ρ) ^ 2 / (2 * R) := by
      simp only [H]; field_simp; ring
    have h2 : 0 ≤ (R * a + B * ρ) ^ 2 / (2 * R) := by positivity
    show H A B Q R ξ ρ ≤ ρ * (A * ξ + B * a) + (Q * ξ ^ 2 / 2 + R * a ^ 2 / 2)
    linarith
  · exact mul_neg_of_pos_of_neg hk (by linarith [habs.2])
  · exact mul_pos hk (by linarith [habs.1])
  · rintro ⟨θ, x, h, rfl, rfl⟩
    have h1 := c_ge hω hx₀ fun t ht => (run_facts hR hω2 h hx₀ (hcof (θ 0)) t ht).2
    have := hθ (θ 0)
    nlinarith [mul_nonneg hkω.le (by linarith : 0 ≤ 1 + (B ^ 2 / R * θ 0 - A) / ω)]
  · set c := (B ^ 2 / R * ϑ - A) / ω with hc
    have h1 : 0 ≤ 1 + c := by
      have := hθ ϑ
      by_contra h'
      push Not at h'
      nlinarith [mul_neg_of_pos_of_neg hkω h']
    refine ⟨_, _, run_exists hB hR hω2 (c := c) (fun t ht => ?_) x₀, ?_, ?_⟩
    · have e1 := Real.exp_pos (ω * t)
      have e2 := Real.exp_pos (-(ω * t))
      refine ne_of_gt ?_
      rcases h1.eq_or_lt with h1 | h1
      · rw [w, ← h1]; nlinarith
      · exact lt_of_lt_of_le (mul_pos (lt_min one_pos (by linarith)) e1) (w_ge hω ht)
    · have e1 : w' ω c 0 = ω * c := by simp only [w', mul_zero, neg_zero, Real.exp_zero]; ring
      have e2 : w ω c 0 = 1 := by simp [w]
      show R / B ^ 2 * (A + w' ω c 0 / w ω c 0) = ϑ
      rw [e1, e2, div_one, hc, ← hcof, add_sub_cancel, hkk']
    · simp [w]
  · set c := (B ^ 2 / R * θ 0 - A) / ω with hc
    have h1 : 0 < 1 + c := by
      have := hθ (θ 0)
      exact (mul_pos_iff_of_pos_left hkω).1 (by linarith)
    have hf := run_facts (c := c) hR hω2 h hx (hcof (θ 0))
    have hm0 : 0 < min 1 ((1 + c) / 2) := lt_min one_pos (by linarith)
    have hwp : ∀ t, 0 ≤ t → 0 < w ω c t := fun t ht =>
      lt_of_lt_of_le (mul_pos hm0 (Real.exp_pos _)) (w_ge hω ht)
    have hwt : Tendsto (w ω c) atTop atTop :=
      tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun t ht => w_ge hω ht) ((tend_exp hω).const_mul_atTop hm0)
    have hl : Tendsto (fun t => R / B ^ 2 * (A + (ω - ω * (1 - c) * (Real.exp (-(ω * t)) * (w ω c t)⁻¹)))) atTop
        (𝓝 (R / B ^ 2 * (A + (ω - ω * (1 - c) * (0 * 0))))) :=
      (((((tend_exp' hω).mul hwt.inv_tendsto_atTop).const_mul _).const_sub _).const_add _).const_mul _
    have e : R / B ^ 2 * (A + (ω - ω * (1 - c) * (0 * 0))) = θp := by simp only [θp]; ring
    rw [e] at hl
    refine hl.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
    have h2 := (hf t ht).1
    have h3 := (hwp t ht).ne'
    have h4 : B ^ 2 / R * θ t = A + w' ω c t / w ω c t := by rw [← h2]; field_simp; ring
    rw [← hkk' (θ t), h4]
    congr 2
    field_simp
    rw [w, w']; ring
  · intro t ht
    set c := (B ^ 2 / R * θ 0 - A) / ω with hc
    have h0 := hθ (θ 0)
    have h1 : 0 < 1 + c := (mul_pos_iff_of_pos_left hkω).1 (by linarith)
    have hf := (run_facts (c := c) hR hω2 h hx (hcof (θ 0)) t ht).2
    have hr : (θp - θm) / (θ 0 - θm) = 2 / (1 + c) := by
      rw [h0]
      have : θp - θm = R / B ^ 2 * ω * 2 := by simp only [θp, θm]; ring
      rw [this, mul_div_mul_left _ _ hkω.ne']
    rw [hr, ← hf, abs_mul]
    have hw := w_ge (c := c) hω ht
    have hE := ee (ω * t)
    have e1 := Real.exp_pos (ω * t)
    have e2 := Real.exp_pos (-(ω * t))
    have hone : 1 ≤ max 1 (2 / (1 + c)) * min 1 ((1 + c) / 2) := by
      rcases le_total 1 ((1 + c) / 2) with h' | h'
      · rw [min_eq_left h', mul_one]; exact le_max_left _ _
      · rw [min_eq_right h']
        calc (1 : ℝ) = 2 / (1 + c) * ((1 + c) / 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    have hmax : 0 < max 1 (2 / (1 + c)) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have key : 1 ≤ max 1 (2 / (1 + c)) * |w ω c t| * Real.exp (-(ω * t)) := by
      calc (1 : ℝ) ≤ max 1 (2 / (1 + c)) * min 1 ((1 + c) / 2) := hone
        _ = max 1 (2 / (1 + c)) * (min 1 ((1 + c) / 2) * Real.exp (ω * t)) * Real.exp (-(ω * t)) := by
          linear_combination (-(max 1 (2 / (1 + c)) * min 1 ((1 + c) / 2))) * hE
        _ ≤ _ := by gcongr; exact hw.trans (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_left key (abs_nonneg (x t))]
  · have hc : B ^ 2 / R * θ 0 - A = ω * (-1) := by rw [hm]; simp only [θm]; rw [hkk]; ring
    have hf := (run_facts hR hω2 h hx hc t ht).2
    have hE := ee (ω * t)
    have : w ω (-1) t = Real.exp (-(ω * t)) := by rw [w]; ring
    rw [this] at hf
    rw [← hf]; linear_combination (-x t) * hE
