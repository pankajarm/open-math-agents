import OMAStatements.S_mo_92285_c2
import Mathlib

namespace RauchPoly
open Polynomial Filter Topology

/-- the coefficientwise derivative of the family -/
noncomputable def qd (d : ℕ) (p : ℂ → ℂ[X]) (t₀ : ℂ) : ℂ[X] :=
  ∑ i ∈ Finset.range d, monomial i (deriv (fun t => (p t).coeff i) t₀)

section
variable {d : ℕ} {p : ℂ → ℂ[X]} {t₀ : ℂ}
  (hp : ∀ t, (p t).Monic ∧ (p t).natDegree = d ∧ (p t).coeff (d - 1) = 0)
  (hc : ∀ i, DifferentiableAt ℂ (fun t => (p t).coeff i) t₀)
include hp hc

lemma coeff_hd (i : ℕ) : HasDerivAt (fun t => (p t).coeff i) ((qd d p t₀).coeff i) t₀ := by
  have h1 : (qd d p t₀).coeff i = deriv (fun t => (p t).coeff i) t₀ := by
    unfold qd
    rw [finsetSum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range d) i]
    split_ifs with h
    · rfl
    · have hi : d ≤ i := by simpa using h
      have : (fun t => (p t).coeff i) = fun _ => if i = d then (1 : ℂ) else 0 := by
        funext t
        split_ifs with h2
        · rw [h2]; have := (hp t).1.coeff_natDegree; rwa [(hp t).2.1] at this
        · exact coeff_eq_zero_of_natDegree_lt (by rw [(hp t).2.1]; omega)
      rw [this]; simp
  rw [h1]
  exact (hc i).hasDerivAt

lemma eval_hd {z : ℂ → ℂ} {z' : ℂ} (hz : HasDerivAt z z' t₀) :
    HasDerivAt (fun t => (p t).eval (z t))
      ((qd d p t₀).eval (z t₀) + (derivative (p t₀)).eval (z t₀) * z') t₀ := by
  have h1 : (fun t => (p t).eval (z t)) = fun t => ∑ i ∈ Finset.range (d + 1), (p t).coeff i * z t ^ i := by
    funext t; rw [eval_eq_sum_range, (hp t).2.1]
  rw [h1]
  have h2 := HasDerivAt.fun_sum (u := Finset.range (d + 1)) fun i _ => (coeff_hd hp hc i).mul (hz.pow i)
  refine h2.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · have : (qd d p t₀).natDegree ≤ d := natDegree_sum_le_of_forall_le (n := d) _ _ fun i hi =>
      (natDegree_monomial_le _).trans (Finset.mem_range.1 hi).le
    rw [eval_eq_sum_range' (n := d + 1) (by omega)]
    simp only [Pi.pow_apply]
  · rw [derivative_eval, sum_over_range' _ (fun n => by simp) (d + 1) (by rw [(hp t₀).2.1]; omega), Finset.sum_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring

lemma deval_hd {z : ℂ → ℂ} {z' : ℂ} (hz : HasDerivAt z z' t₀) :
    HasDerivAt (fun t => (derivative (p t)).eval (z t))
      ((derivative (qd d p t₀)).eval (z t₀) + (derivative (derivative (p t₀))).eval (z t₀) * z') t₀ := by
  have h1 : (fun t => (derivative (p t)).eval (z t)) =
      fun t => ∑ i ∈ Finset.range d, ((p t).coeff (i + 1) * (i + 1)) * z t ^ i := by
    funext t
    rw [eval_eq_sum_range' (n := d)]
    · simp only [coeff_derivative]
    · by_cases h : d = 0
      · exfalso
        have := (hp t).2.2
        have h3 := (hp t).1.coeff_natDegree
        rw [(hp t).2.1, h] at h3; rw [h] at this; simp at this; rw [this] at h3; simp at h3
      · have := natDegree_derivative_lt (p := p t) (by rw [(hp t).2.1]; exact h)
        rwa [(hp t).2.1] at this
  rw [h1]
  have h2 := HasDerivAt.fun_sum (u := Finset.range d) fun i _ =>
    ((coeff_hd hp hc (i + 1)).mul_const ((i : ℂ) + 1)).mul (hz.pow i)
  refine h2.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  have hd0 : d ≠ 0 := by
    intro h
    have := (hp t₀).2.2
    have h3 := (hp t₀).1.coeff_natDegree
    rw [(hp t₀).2.1, h] at h3; rw [h] at this; simp at this; rw [this] at h3; simp at h3
  congr 1
  · rw [eval_eq_sum_range' (n := d)]
    · simp only [coeff_derivative, Pi.pow_apply]
    · refine lt_of_le_of_lt (natDegree_derivative_le _) ?_
      have : (qd d p t₀).natDegree ≤ d := natDegree_sum_le_of_forall_le (n := d) _ _ fun i hi =>
        (natDegree_monomial_le _).trans (Finset.mem_range.1 hi).le
      omega
  · rw [derivative_eval, sum_over_range' _ (fun n => by simp) d, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_derivative]; ring
    · have := natDegree_derivative_lt (p := p t₀) (by rw [(hp t₀).2.1]; exact hd0)
      rwa [(hp t₀).2.1] at this

end

lemma tau_sq (q : ℂ[X]) (τ : ℂ → ℂ) (b t₀ : ℂ) (hτ : AnalyticAt ℂ τ b) (hq : q.eval b = t₀)
    (h : ∀ᶠ z in 𝓝 b, τ z ^ 2 = q.eval z - t₀) :
    2 * deriv τ b ^ 2 = (derivative (derivative q)).eval b := by
  have h0 : τ b = 0 := by
    have := h.self_of_nhds
    rw [hq, sub_self] at this; exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have h1 : ∀ᶠ z in 𝓝 b, 2 * τ z * deriv τ z = (derivative q).eval z := by
    filter_upwards [h.eventually_nhds, hτ.eventually_analyticAt] with z hz hz2
    have e1 : HasDerivAt (fun z => τ z ^ 2) (2 * τ z * deriv τ z) z := by
      have := hz2.differentiableAt.hasDerivAt.pow 2
      refine this.congr_deriv ?_
      push_cast; ring
    have e2 : HasDerivAt (fun z => q.eval z - t₀) ((derivative q).eval z) z := (q.hasDerivAt z).sub_const _
    exact e1.unique (e2.congr_of_eventuallyEq hz)
  have e3 : HasDerivAt (fun z => 2 * τ z * deriv τ z) (2 * deriv τ b ^ 2) b := by
    have a1 := (hτ.differentiableAt.hasDerivAt.const_mul (2 : ℂ)).mul hτ.deriv.differentiableAt.hasDerivAt
    refine a1.congr_deriv ?_
    rw [h0]; ring
  exact e3.unique (((derivative q).hasDerivAt b).congr_of_eventuallyEq h1)

/-- the algebra behind the formula: `D = C * (X - a) * L`, `L a = 1` -/
lemma alg (z w z' w' a C Lz Lw Lz' Lw' s : ℂ) (hz : C * (z - a) * Lz ≠ 0) (hw : C * (w - a) * Lw ≠ 0) (hzw : z ≠ w)
    (hs : 2 * s ^ 2 = C)
    (e1 : Lz + C * (z - a) * Lz * z' = 0) (e2 : Lw + C * (w - a) * Lw * w' = 0) :
    -(((Lz' + (C * Lz + C * (z - a) * Lz') * z') * (C * (w - a) * Lw) +
        C * (z - a) * Lz * (Lw' + (C * Lw + C * (w - a) * Lw') * w')) * (z - w) ^ 2 +
        C * (z - a) * Lz * (C * (w - a) * Lw) * (2 * (z - w) * (z' - w'))) /
      (C * (z - a) * Lz * (C * (w - a) * Lw) * (z - w) ^ 2) ^ 2 =
    1 / 2 * (1 / (C * (w - a) * Lw * s * (w - a) ^ 2)) * (1 / (C * (z - a) * Lz * s * (z - a) ^ 2)) := by
  have hC : C ≠ 0 := by rintro rfl; simp at hz
  have hza : z - a ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hwa : w - a ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hLz : Lz ≠ 0 := by rintro rfl; simp at hz
  have hLw : Lw ≠ 0 := by rintro rfl; simp at hw
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hC hs.symm
  have hd : z - w ≠ 0 := sub_ne_zero.2 hzw
  have z1 : z' = -1 / (C * (z - a)) := by
    rw [eq_div_iff (mul_ne_zero hC hza)]
    apply mul_left_cancel₀ hLz
    linear_combination e1
  have w1 : w' = -1 / (C * (w - a)) := by
    rw [eq_div_iff (mul_ne_zero hC hwa)]
    apply mul_left_cancel₀ hLw
    linear_combination e2
  subst hs
  rw [z1, w1]
  field_simp
  ring

theorem go (d : ℕ) (p : ℂ → ℂ[X]) (t₀ : ℂ) (a : Fin (d - 1) → ℂ → ℂ) (k : Fin (d - 1)) (τ : ℂ → ℂ)
    (x₁ x₂ : ℂ) (P Q : ℂ → ℂ) (hd : 2 ≤ d)
    (hp : ∀ t, (p t).Monic ∧ (p t).natDegree = d ∧ (p t).coeff (d - 1) = 0)
    (hc : ∀ i, DifferentiableAt ℂ (fun t => (p t).coeff i) t₀)
    (ha : ∀ j, DifferentiableAt ℂ (a j) t₀)
    (hinj : Function.Injective fun j => a j t₀)
    (hcr : ∀ j, ∀ᶠ t in 𝓝 t₀, (derivative (p t)).eval (a j t) = 0)
    (hk : ∀ᶠ t in 𝓝 t₀, (p t).eval (a k t) = t)
    (hj : ∀ j, j ≠ k → ∀ᶠ t in 𝓝 t₀, (p t).eval (a j t) = (p t₀).eval (a j t₀))
    (hτ : AnalyticAt ℂ τ (a k t₀)) (hτ2 : ∀ᶠ z in 𝓝 (a k t₀), τ z ^ 2 = (p t₀).eval z - t₀)
    (hP : DifferentiableAt ℂ P t₀) (hQ : DifferentiableAt ℂ Q t₀)
    (hP1 : ∀ᶠ t in 𝓝 t₀, (p t).eval (P t) = x₁) (hQ1 : ∀ᶠ t in 𝓝 t₀, (p t).eval (Q t) = x₂)
    (hPn : (derivative (p t₀)).eval (P t₀) ≠ 0) (hQn : (derivative (p t₀)).eval (Q t₀) ≠ 0) (hPQ : P t₀ ≠ Q t₀) :
    HasDerivAt (fun t => 1 / ((derivative (p t)).eval (P t) * (derivative (p t)).eval (Q t) * (P t - Q t) ^ 2))
      (1 / 2 * (1 / ((derivative (p t₀)).eval (Q t₀) * deriv τ (a k t₀) * (Q t₀ - a k t₀) ^ 2)) *
        (1 / ((derivative (p t₀)).eval (P t₀) * deriv τ (a k t₀) * (P t₀ - a k t₀) ^ 2))) t₀ := by
  classical
  set L := qd d p t₀ with hL
  set D := derivative (p t₀) with hD
  -- values of `L` at the ramification points
  have L0 : ∀ j, j ≠ k → L.eval (a j t₀) = 0 := by
    intro j hjk
    have h1 := eval_hd hp hc (ha j).hasDerivAt
    have h2 : HasDerivAt (fun t => (p t).eval (a j t)) 0 t₀ :=
      (hasDerivAt_const t₀ _).congr_of_eventuallyEq (hj j hjk)
    have h3 := h1.unique h2
    rw [(hcr j).self_of_nhds] at h3
    simpa using h3
  have L1 : L.eval (a k t₀) = 1 := by
    have h1 := eval_hd hp hc (ha k).hasDerivAt
    have h2 : HasDerivAt (fun t => (p t).eval (a k t)) 1 t₀ := (hasDerivAt_id t₀).congr_of_eventuallyEq hk
    have h3 := h1.unique h2
    rw [(hcr k).self_of_nhds] at h3
    simpa using h3
  have Ldeg : L.degree < ((d - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro i hi
    have h1 := coeff_hd hp hc i
    have h2 : HasDerivAt (fun t => (p t).coeff i) 0 t₀ := by
      rcases Nat.lt_or_ge i d with h | h
      · have : i = d - 1 := by omega
        subst this
        refine (hasDerivAt_const t₀ (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => (hp t).2.2)
      · refine (hasDerivAt_const t₀ (if i = d then (1 : ℂ) else 0)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => ?_)
        show (p t).coeff i = _
        split_ifs with h2
        · rw [h2]; have := (hp t).1.coeff_natDegree; rwa [(hp t).2.1] at this
        · exact coeff_eq_zero_of_natDegree_lt (by rw [(hp t).2.1]; omega)
    exact h1.unique h2
  have Ddeg : D.natDegree = d - 1 := by
    rw [hD, natDegree_derivative, (hp t₀).2.1]
  -- `D` is a multiple of `(X - a k) L`
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℂ, D = C C₀ * ((X - C (a k t₀)) * L) := by
    refine ⟨(derivative D).eval (a k t₀), ?_⟩
    have hdvd : (X - C (a k t₀)) ∣ D := dvd_iff_isRoot.2 (hcr k).self_of_nhds
    obtain ⟨M, hM⟩ := hdvd
    have hMdeg : M.degree < ((d - 1 : ℕ) : WithBot ℕ) := by
      have hM0 : M ≠ 0 := by rintro rfl; rw [hM] at hPn; simp at hPn
      have h1 : D.natDegree = 1 + M.natDegree := by
        rw [hM, natDegree_mul (X_sub_C_ne_zero _) hM0, natDegree_X_sub_C]
      rw [degree_eq_natDegree hM0]
      exact_mod_cast (by omega : M.natDegree < d - 1)
    have hMk : (derivative D).eval (a k t₀) = M.eval (a k t₀) := by
      rw [hM]; simp
    have : M = C (M.eval (a k t₀)) * L := by
      refine eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ) (v := fun j => a j t₀) (hinj.injOn) ?_ ?_ ?_
      · simpa using hMdeg
      · rw [← smul_eq_C_mul]
        refine lt_of_le_of_lt (degree_smul_le _ _) ?_
        simpa using Ldeg
      · intro j _
        by_cases h : j = k
        · subst h; simp [L1]
        · have h1 : D.eval (a j t₀) = 0 := (hcr j).self_of_nhds
          rw [hM, eval_mul] at h1
          have h2 : (X - C (a k t₀)).eval (a j t₀) ≠ 0 := by
            simp only [eval_sub, eval_X, eval_C]
            exact sub_ne_zero.2 fun h' => h (hinj h')
          rw [(mul_eq_zero.1 h1).resolve_left h2]
          simp [L0 j h]
    rw [hMk]
    nth_rewrite 1 [hM]
    nth_rewrite 1 [this]
    ring
  have De : ∀ z, D.eval z = C₀ * (z - a k t₀) * L.eval z := by
    intro z; rw [hC₀]; simp; ring
  have DDe : ∀ z, (derivative D).eval z = C₀ * L.eval z + C₀ * (z - a k t₀) * (derivative L).eval z := by
    intro z; rw [hC₀]; simp; ring
  have hs := tau_sq (p t₀) τ (a k t₀) t₀ hτ hk.self_of_nhds hτ2
  rw [← hD, DDe, L1] at hs
  simp only [mul_one, sub_self, mul_zero, zero_mul, add_zero] at hs
  have eP : L.eval (P t₀) + D.eval (P t₀) * deriv P t₀ = 0 :=
    (eval_hd hp hc hP.hasDerivAt).unique ((hasDerivAt_const t₀ _).congr_of_eventuallyEq hP1)
  have eQ : L.eval (Q t₀) + D.eval (Q t₀) * deriv Q t₀ = 0 :=
    (eval_hd hp hc hQ.hasDerivAt).unique ((hasDerivAt_const t₀ _).congr_of_eventuallyEq hQ1)
  have main := ((deval_hd hp hc hP.hasDerivAt).mul (deval_hd hp hc hQ.hasDerivAt)).mul
    ((hP.hasDerivAt.sub hQ.hasDerivAt).pow 2)
  have hne : D.eval (P t₀) * D.eval (Q t₀) * (P t₀ - Q t₀) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hPn hQn) (pow_ne_zero _ (sub_ne_zero.2 hPQ))
  have inv := main.inv hne
  simp only [one_div]
  refine inv.congr_deriv ?_
  rw [De] at hPn hQn eP eQ
  have key := alg _ _ _ _ _ _ _ _ ((derivative L).eval (P t₀)) ((derivative L).eval (Q t₀)) _ hPn hQn hPQ hs eP eQ
  simp only [one_div] at key
  simp only [← hL, ← hD, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, De, DDe]
  rw [← key]
  push_cast
  ring

end RauchPoly

theorem OMA.solution : type_of% @OMA.S_mo_92285_c2.main := by
  intro d p t₀ a k τ x₁ x₂ P Q hd hp hc ha hinj hcr hk hj hτ hτ2 hP hQ hP1 hQ1 hPn hQn hPQ
  exact RauchPoly.go d p t₀ a k τ x₁ x₂ P Q hd hp hc ha hinj hcr hk hj hτ hτ2 hP hQ hP1 hQ1 hPn hQn hPQ
