import OMAStatements.S_arxiv_2605_30823_c2
import Mathlib

namespace Sigma2Ridge

open Matrix OMA.S_arxiv_2605_30823_c2 Filter Topology Set

/-- One-dimensional maximum principle. -/
lemma oned {a b ε₀ : ℝ} (hab : a < b) (hε : 0 < ε₀) (v : ℝ → ℝ) (hc : ContinuousOn v (Icc a b))
    (ha : v a = 0) (hb : v b = 0)
    (H : ∀ ε, 0 < ε → ε < ε₀ → ∀ τ ∈ Ioo a b,
      ¬ IsLocalMax (fun t => v t + ε * ((t - a) * (t - b))) τ) :
    ∀ t ∈ Icc a b, v t ≤ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, hvt⟩ := hcon
  have hD : 0 ≤ (t - a) * (b - t) := mul_nonneg (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨ε, h0, h1, h2⟩ : ∃ ε, 0 < ε ∧ ε < ε₀ ∧ ε * ((t - a) * (b - t)) < v t := by
    refine ⟨min (ε₀ / 2) (v t / (2 * ((t - a) * (b - t) + 1))), by positivity, ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hD) ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le)
    (f := fun t => v t + ε * ((t - a) * (t - b))) (by fun_prop)
  have hpos : 0 < v τ + ε * ((τ - a) * (τ - b)) := by
    have := hmax ht
    simp only [mem_ofPred_eq] at this
    nlinarith
  have hτ' : τ ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hτ.1 ?_, lt_of_le_of_ne hτ.2 ?_⟩
    · rintro rfl; simp [ha] at hpos
    · rintro rfl; simp [hb] at hpos
  exact H ε h0 h1 τ hτ' (hmax.isLocalMax (Icc_mem_nhds hτ'.1 hτ'.2))

/-- A second antiderivative. -/
lemma antideriv (g : ℝ → ℝ) (hg : Continuous g) :
    ∃ G : ℝ → ℝ, ContDiff ℝ 2 G ∧ ∀ t, deriv (deriv G) t = g t := by
  let G1 : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, g s
  have h1 : ∀ t, HasDerivAt G1 (g t) t := fun t => hg.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hc1 : Continuous G1 := continuous_iff_continuousAt.2 fun t => (h1 t).continuousAt
  let G : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, G1 s
  have h2 : ∀ t, HasDerivAt G (G1 t) t := fun t => hc1.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have d1 : deriv G1 = g := funext fun t => (h1 t).deriv
  have d2 : deriv G = G1 := funext fun t => (h2 t).deriv
  refine ⟨G, ?_, fun t => by rw [d2, d1]⟩
  have c1 : ContDiff ℝ 1 G1 := by
    rw [contDiff_one_iff_deriv, d1]
    exact ⟨fun t => (h1 t).differentiableAt, hg⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, d2]
  exact ⟨fun t => (h2 t).differentiableAt, by simp, c1⟩

variable {n : ℕ}

/-- The quadratic polynomial plus a function of one coordinate. -/
noncomputable def rid (Q : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (k : Fin n) (ψ : ℝ → ℝ)
    (x : Fin n → ℝ) : ℝ := (x ⬝ᵥ Q *ᵥ x) / 2 + ℓ ⬝ᵥ x + ψ (x k)

lemma rid_contDiff (Q : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (k : Fin n) (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 2 (rid Q ℓ k ψ) := by
  unfold rid
  simp only [dotProduct, mulVec]
  have : ContDiff ℝ 2 fun x : Fin n → ℝ => ψ (x k) := hψ.comp (contDiff_apply ℝ ℝ k)
  fun_prop

lemma quad_deriv (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (x : Fin n → ℝ) :
    ∃ L : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt (fun x : Fin n → ℝ => x ⬝ᵥ Q *ᵥ x) L x ∧
      ∀ j, L (Pi.single j 1) = 2 * (Q *ᵥ x) j := by
  refine ⟨_, by
    simp only [dotProduct, mulVec]
    exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i x).mul
      (HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j x).const_mul (Q i j)), ?_⟩
  intro j
  have hs : ∀ i, Q i j = Q j i := fun i => hQ.apply j i
  simp [Pi.single_apply, mulVec, dotProduct, Finset.sum_add_distrib, hs, mul_comm, two_mul]

lemma rid_fderiv (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (ℓ : Fin n → ℝ) (k : Fin n)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ) (x : Fin n → ℝ) (j : Fin n) :
    fderiv ℝ (rid Q ℓ k ψ) x (Pi.single j 1) =
      (Q *ᵥ x) j + ℓ j + deriv ψ (x k) * (if k = j then 1 else 0) := by
  obtain ⟨L, hL, hLj⟩ := quad_deriv Q hQ x
  have h1 : HasFDerivAt (fun x : Fin n → ℝ => ℓ ⬝ᵥ x)
      (∑ i, ℓ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) x := by
    simp only [dotProduct]
    exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i x).const_mul (ℓ i)
  have h2 : HasFDerivAt (fun x : Fin n → ℝ => ψ (x k))
      (deriv ψ (x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k) x :=
    ((hψ.differentiable (by norm_num) (x k)).hasDerivAt).comp_hasFDerivAt x (hasFDerivAt_apply k x)
  have h0 : HasFDerivAt (fun x : Fin n → ℝ => (x ⬝ᵥ Q *ᵥ x) / 2) ((1 / 2 : ℝ) • L) x := by
    have := hL.const_mul (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    change _ / 2 = 1 / 2 * _
    ring
  have h3 : HasFDerivAt (rid Q ℓ k ψ) _ x := (h0.add h1).add h2
  rw [h3.fderiv]
  simp [hLj, Pi.single_apply]

/-- The Hessian is `Q` plus `ψ''` in the `(k,k)` entry. -/
lemma rid_hess (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (ℓ : Fin n → ℝ) (k : Fin n)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 2 ψ) (x : Fin n → ℝ) :
    hess (rid Q ℓ k ψ) x = Q + Matrix.single k k (deriv (deriv ψ) (x k)) := by
  ext i j
  unfold hess
  simp only [rid_fderiv Q hQ ℓ k ψ hψ]
  have hd : Differentiable ℝ (deriv ψ) := by
    have : ContDiff ℝ 1 (deriv ψ) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hψ
      exact hψ.2.2
    exact this.differentiable (by norm_num)
  have h1 : HasFDerivAt (fun y : Fin n → ℝ => (Q *ᵥ y) j)
      (∑ i, Q j i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) x := by
    simp only [dotProduct, mulVec]
    exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i x).const_mul (Q j i)
  have h2 : HasFDerivAt (fun x : Fin n → ℝ => deriv ψ (x k))
      (deriv (deriv ψ) (x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k) x := by
    have a := (hd (x k)).hasDerivAt
    have b : HasFDerivAt (fun y : Fin n → ℝ => y k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k) x := hasFDerivAt_apply k x
    exact HasDerivAt.comp_hasFDerivAt (h₂ := deriv ψ) (f := fun y : Fin n → ℝ => y k) x a b
  have h3 := ((h1.add_const (ℓ j)).fun_add (h2.mul_const (if k = j then (1:ℝ) else 0))).fderiv
  refine (congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) h3).trans ?_
  have hs : Q j i = Q i j := hQ.apply i j
  by_cases h1 : k = j <;> by_cases h2 : k = i <;>
    simp [Pi.single_apply, Matrix.single_apply, h1, h2, hs, eq_comm]
  have h5 : i ≠ j := fun h => h1 (h2.trans h)
  simp [h5]

lemma sigma2_add (Q : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (s : ℝ) :
    sigma2 (Q + Matrix.single k k s) = sigma2 Q + s * (Q.trace - Q k k) := by
  unfold sigma2
  have h1 : (Q * Matrix.single k k s).trace = s * Q k k := by
    rw [Matrix.trace_mul_single]; simp [mul_comm]
  have h2 : (Matrix.single k k s * Q).trace = s * Q k k := by
    rw [Matrix.trace_mul_comm, h1]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, h1, h2,
    Matrix.trace_single_eq_same, Matrix.single_mul_single_same]
  ring

/-- If `σ₂(Q + s E)` is positive then so is `σ₁(Q + s E)`. -/
lemma trace_pos (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (k : Fin n) (s : ℝ)
    (hc : 0 < Q.trace - Q k k) (h : 0 < sigma2 (Q + Matrix.single k k s)) :
    0 < (Q + Matrix.single k k s).trace := by
  rw [sigma2_add] at h
  rw [Matrix.trace_add, Matrix.trace_single_eq_same]
  have h3 : Q k k ^ 2 ≤ (Q * Q).trace := by
    have e : (Q * Q).trace = ∑ i, ∑ j, Q i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hQ.apply i j]; ring
    rw [e]
    calc Q k k ^ 2 ≤ ∑ j, Q k j ^ 2 :=
          Finset.single_le_sum (f := fun j => Q k j ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ k)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, Q i j ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ k)
  unfold sigma2 at h
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg (sub_nonneg.2 hcon) hc.le, sq_nonneg (Q.trace - Q k k)]

/-- Local structure: near every point the profile agrees with a `C²` function. -/
lemma local_profile (Ω : Set (Fin n → ℝ)) (hΩ : IsOpen Ω) (f u : (Fin n → ℝ) → ℝ)
    (hf : ContinuousOn f Ω) (hpos : ∀ x ∈ Ω, 0 < f x) (hu : IsViscositySolution Ω f u)
    (k : Fin n) (Q : Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin n → ℝ) (h : ℝ → ℝ) (hQ : Q.IsSymm)
    (hc : 0 < Q.trace - Q k k) (hform : ∀ x ∈ Ω, u x = rid Q ℓ k h x)
    (x : Fin n → ℝ) (hx : x ∈ Ω) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 2 H ∧ u =ᶠ[𝓝 x] rid Q ℓ k H ∧
      sigma2 Q + deriv (deriv H) (x k) * (Q.trace - Q k k) = f x := by
  set c := Q.trace - Q k k with hcdef
  let p : ℝ → (Fin n → ℝ) := fun t => Function.update x k t
  have hp : Continuous p := continuous_const.update k continuous_id
  have hpk : ∀ t, p t k = t := fun t => by simp [p]
  have hpx : p (x k) = x := by simp [p]
  have hnh : p ⁻¹' Ω ∈ 𝓝 (x k) := (hΩ.preimage hp).mem_nhds (by simpa [hpx] using hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnh
  let a := x k - δ / 2
  let b := x k + δ / 2
  have hab : a < b := by simp only [a, b]; linarith
  have hI : ∀ t ∈ Icc a b, p t ∈ Ω := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    simp only [a, b, mem_Icc] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hxk : x k ∈ Ioo a b := by simp only [a, b, mem_Ioo]; constructor <;> linarith
  have hfp : ContinuousOn (fun t => f (p t)) (Icc a b) := hf.comp hp.continuousOn hI
  -- the right hand side
  let g : ℝ → ℝ := IccExtend hab.le (fun t : Icc a b => (f (p t) - sigma2 Q) / c)
  have hg : Continuous g := by
    refine Continuous.Icc_extend' ?_
    exact ((continuousOn_iff_continuous_domRestrict.1 hfp).sub continuous_const).div_const c
  have hgt : ∀ t ∈ Icc a b, sigma2 Q + g t * c = f (p t) := by
    intro t ht
    simp only [g, IccExtend_of_mem hab.le _ ht]
    field_simp
    ring
  obtain ⟨G, hG, hG2⟩ := antideriv g hg
  have hhc : ContinuousOn h (Icc a b) := by
    have h1 : ContinuousOn (fun t => u (p t) - rid Q ℓ k (fun _ => 0) (p t)) (Icc a b) := by
      refine (hu.1.comp hp.continuousOn hI).sub ?_
      exact ((rid_contDiff Q ℓ k _ contDiff_const).continuous.comp hp).continuousOn
    refine h1.congr fun t ht => ?_
    change h t = u (p t) - rid Q ℓ k (fun _ => 0) (p t)
    rw [hform _ (hI t ht)]
    simp [rid, hpk]
  -- minimum of f on the slice
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hfp
  have hm : 0 < f (p t₀) := hpos _ (hI _ ht₀)
  -- the chord of `h - G`
  let w : ℝ → ℝ := fun t => h t - G t
  let sl : ℝ := (w b - w a) / (b - a)
  have hba : b - a ≠ 0 := by linarith
  -- test functions
  let ψ : ℝ → ℝ → ℝ := fun e t => G t + (w a + sl * (t - a)) + e * ((t - a) * (t - b))
  have hψ : ∀ e, ContDiff ℝ 2 (ψ e) := fun e => by
    simp only [ψ]; fun_prop
  have hψ2 : ∀ e t, deriv (deriv (ψ e)) t = g t + 2 * e := by
    intro e t
    have d0 : Differentiable ℝ G := hG.differentiable (by norm_num)
    have d0' : Differentiable ℝ (deriv G) := by
      have : ContDiff ℝ 1 (deriv G) := by
        have h' := hG
        rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at h'
        exact h'.2.2
      exact this.differentiable (by norm_num)
    have d1 : deriv (ψ e) = fun t => deriv G t + sl + e * ((t - b) + (t - a)) := by
      funext s
      have h1 : HasDerivAt (fun t : ℝ => w a + sl * (t - a)) (sl * 1) s :=
        (((hasDerivAt_id s).sub_const a).const_mul sl).const_add (w a)
      have h2 : HasDerivAt (fun t : ℝ => e * ((t - a) * (t - b)))
          (e * (1 * (s - b) + (s - a) * 1)) s :=
        (((hasDerivAt_id s).sub_const a).mul ((hasDerivAt_id s).sub_const b)).const_mul e
      have h3 : HasDerivAt (ψ e) _ s := ((d0 s).hasDerivAt.add h1).add h2
      rw [h3.deriv]; ring
    rw [d1]
    have h1 : HasDerivAt (fun t : ℝ => e * ((t - b) + (t - a))) (e * (1 + 1)) t :=
      (((hasDerivAt_id t).sub_const b).add ((hasDerivAt_id t).sub_const a)).const_mul e
    have h3 := ((d0' t).hasDerivAt.add_const sl).add h1
    have h4 : deriv (fun t => deriv G t + sl + e * ((t - b) + (t - a))) t = _ := h3.deriv
    rw [h4, hG2]; ring
  have hs2 : ∀ e, ∀ τ ∈ Icc a b, sigma2 (hess (rid Q ℓ k (ψ e)) (p τ)) = f (p τ) + 2 * e * c := by
    intro e τ hτ
    rw [rid_hess Q hQ ℓ k _ (hψ e), sigma2_add, hψ2, hpk, ← hgt τ hτ]
    ring
  have hloc : ∀ e, ∀ τ ∈ Ioo a b, ∀ᶠ y in 𝓝 (p τ),
      u y - rid Q ℓ k (ψ e) y = h (y k) - ψ e (y k) := by
    intro e τ hτ
    filter_upwards [hΩ.mem_nhds (hI τ (Ioo_subset_Icc_self hτ))] with y hy
    rw [hform y hy]; simp [rid]
  have htend : ∀ τ, Tendsto (fun y : Fin n → ℝ => y k) (𝓝 (p τ)) (𝓝 τ) := by
    intro τ
    have := (continuous_apply (A := fun _ : Fin n => ℝ) k).tendsto (p τ)
    rwa [hpk] at this
  let v : ℝ → ℝ := fun t => w t - (w a + sl * (t - a))
  have hv : ContinuousOn v (Icc a b) :=
    (hhc.sub hG.continuous.continuousOn).sub (by fun_prop)
  have hva : v a = 0 := by simp [v]
  have hvb : v b = 0 := by simp only [v, sl]; field_simp; ring
  have hup : ∀ t ∈ Icc a b, v t ≤ 0 := by
    refine oned hab (ε₀ := f (p t₀) / (2 * c)) (by positivity) v hv hva hvb ?_
    intro ε h0 h1 τ hτ hmax
    have hτ' := Ioo_subset_Icc_self hτ
    have hs := hs2 (-ε) τ hτ'
    have hle : f (p t₀) ≤ f (p τ) := hmin hτ'
    rw [lt_div_iff₀ (by positivity)] at h1
    have hsp : 0 < sigma2 (hess (rid Q ℓ k (ψ (-ε))) (p τ)) := by rw [hs]; nlinarith
    have htr : 0 < (hess (rid Q ℓ k (ψ (-ε))) (p τ)).trace := by
      rw [rid_hess Q hQ ℓ k _ (hψ _)] at hsp ⊢
      exact trace_pos Q hQ k _ hc hsp
    have hl : IsLocalMax (fun y => u y - rid Q ℓ k (ψ (-ε)) y) (p τ) := by
      have hl' := (htend τ).eventually hmax
      filter_upwards [hl', hloc (-ε) τ hτ] with y hy1 hy2
      rw [hy2, (hloc (-ε) τ hτ).self_of_nhds, hpk]
      simp only [v, w, ψ] at hy1 ⊢
      linarith
    have := (hu.2 _ (hI τ hτ') _ (rid_contDiff Q ℓ k _ (hψ (-ε))).contDiffOn htr hsp).1 hl
    rw [hs] at this
    nlinarith
  have hdown : ∀ t ∈ Icc a b, -v t ≤ 0 := by
    refine oned hab (ε₀ := 1) one_pos (fun t => - v t) hv.neg (by simp [hva]) (by simp [hvb]) ?_
    intro ε h0 h1 τ hτ hmax
    have hτ' := Ioo_subset_Icc_self hτ
    have hs := hs2 ε τ hτ'
    have hfp' : 0 < f (p τ) := hpos _ (hI _ hτ')
    have hsp : 0 < sigma2 (hess (rid Q ℓ k (ψ ε)) (p τ)) := by rw [hs]; positivity
    have htr : 0 < (hess (rid Q ℓ k (ψ ε)) (p τ)).trace := by
      rw [rid_hess Q hQ ℓ k _ (hψ _)] at hsp ⊢
      exact trace_pos Q hQ k _ hc hsp
    have hl : IsLocalMin (fun y => u y - rid Q ℓ k (ψ ε) y) (p τ) := by
      have hl' := (htend τ).eventually hmax
      filter_upwards [hl', hloc ε τ hτ] with y hy1 hy2
      rw [hy2, (hloc ε τ hτ).self_of_nhds, hpk]
      simp only [v, w, ψ] at hy1 ⊢
      linarith
    have := (hu.2 _ (hI τ hτ') _ (rid_contDiff Q ℓ k _ (hψ ε)).contDiffOn htr hsp).2 hl
    rw [hs] at this
    nlinarith
  have heq : ∀ t ∈ Icc a b, h t = ψ 0 t := by
    intro t ht
    have h1 := hup t ht
    have h2 := hdown t ht
    simp only [v, w, ψ] at h1 h2 ⊢
    linarith
  refine ⟨ψ 0, hψ 0, ?_, ?_⟩
  · have hkx : Tendsto (fun y : Fin n → ℝ => y k) (𝓝 x) (𝓝 (x k)) :=
      (continuous_apply (A := fun _ : Fin n => ℝ) k).tendsto x
    filter_upwards [hΩ.mem_nhds hx, hkx (Icc_mem_nhds hxk.1 hxk.2)] with y hy1 hy2
    rw [hform y hy1]
    simp only [rid]
    rw [heq _ hy2]
  · rw [hψ2, mul_zero, add_zero, hgt _ (Ioo_subset_Icc_self hxk), hpx]

lemma hess_congr {φ χ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : φ =ᶠ[𝓝 x] χ) :
    hess φ x = hess χ x := by
  ext i j
  unfold hess
  have h1 : (fun y => fderiv ℝ φ y (Pi.single j 1)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ χ y (Pi.single j 1) := by
    filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
  rw [h1.fderiv_eq]

end Sigma2Ridge

open OMA.S_arxiv_2605_30823_c2 Sigma2Ridge in
theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30823_c2.main := by
  intro n Ω hΩ f u hf hpos hu k Q ℓ h hQ hc hform
  have key := local_profile Ω hΩ f u hf hpos hu k Q ℓ h hQ hc hform
  have hH : ∀ x ∈ Ω, hess u x =
      Q + Matrix.single k k ((f x - sigma2 Q) / (Q.trace - Q k k)) := by
    intro x hx
    obtain ⟨H, h1, h2, h3⟩ := key x hx
    rw [hess_congr h2, rid_hess Q hQ ℓ k H h1, ← h3]
    congr 2
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨H, h1, h2, -⟩ := key x hx
    exact ((rid_contDiff Q ℓ k H h1).contDiffAt.congr_of_eventuallyEq h2).contDiffWithinAt
  · intro x hx
    rw [hH x hx, sigma2_add]
    field_simp
    ring
  · intro α C _ hC x hx y hy i j
    rw [hH x hx, hH y hy]
    have h1 := hC x hx y hy
    have h0 : 0 ≤ C / (Q.trace - Q k k) * dist x y ^ α := by
      rw [div_mul_eq_mul_div]
      exact div_nonneg ((abs_nonneg _).trans h1) hc.le
    by_cases hij : k = i ∧ k = j
    · obtain ⟨rfl, rfl⟩ := hij
      simp only [Matrix.add_apply, Matrix.single_apply, and_self, if_true]
      rw [show ∀ q r s t m : ℝ, q + (r - s) / m - (q + (t - s) / m) = (r - t) / m by
        intros; ring]
      rw [abs_div, abs_of_pos hc, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 hc.le
    · simpa [Matrix.add_apply, Matrix.single_apply, hij] using h0
