import OMAStatements.S_mo_414530_c2
import Mathlib

namespace P414530
open OMA.S_mo_414530_c2 Filter Topology

/-- mass conservation for a linear equation with real potential -/
lemma mass {n : ℕ} (a : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.IsSymm) (V : ℝ → Fin n → ℝ) (δ : ℝ → Fin n → ℂ)
    (h : ∀ t j, HasDerivAt (fun t => δ t j) (Complex.I * (a * ∑ k, (L j k : ℂ) * δ t k + (V t j : ℂ) * δ t j)) t)
    (t : ℝ) : ∑ j, ‖δ t j‖ ^ 2 = ∑ j, ‖δ 0 j‖ ^ 2 := by
  have hd : ∀ t, HasDerivAt (fun t => ∑ j, ‖δ t j‖ ^ 2) 0 t := by
    intro t
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h t j).norm_sq
    refine h1.congr_deriv ?_
    have h2 : ∀ j, 2 * inner ℝ (δ t j) (Complex.I * (a * ∑ k, (L j k : ℂ) * δ t k + (V t j : ℂ) * δ t j)) =
        ∑ k, 2 * a * L j k * ((δ t j).im * (δ t k).re - (δ t j).re * (δ t k).im) := by
      intro j
      rw [Complex.inner]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.re_sum, Complex.im_sum]
      simp only [zero_mul, one_mul, zero_sub, sub_zero, zero_add, add_zero]
      have e : ∑ k, 2 * a * L j k * ((δ t j).im * (δ t k).re - (δ t j).re * (δ t k).im) =
          2 * a * (δ t j).im * ∑ k, L j k * (δ t k).re - 2 * a * (δ t j).re * ∑ k, L j k * (δ t k).im := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e]; ring
    rw [Finset.sum_congr rfl fun j _ => h2 j]
    have h3 : ∀ S : ℝ, S = -S → S = 0 := fun S h => by linarith
    apply h3
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hL.apply j k]; ring
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  exact this

lemma expo {n : ℕ} (δ : ℝ → Fin n → ℂ) (h0 : δ 0 ≠ 0) (h : ∀ t, ∑ j, ‖δ t j‖ ^ 2 = ∑ j, ‖δ 0 j‖ ^ 2) :
    HasExponent δ 0 := by
  constructor
  · intro t ht
    have h1 := h t
    rw [ht] at h1
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h1
    apply h0
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h1.symm j (Finset.mem_univ _)
    simpa using this
  · have : (fun t => Real.log (nrm (δ t)) / t) = fun t => Real.log (nrm (δ 0)) / t := by
      funext t; rw [nrm, nrm, h t]
    rw [this]
    exact tendsto_const_nhds.div_atTop tendsto_id

lemma unstable (a : ℝ) (ha : 0 < a) : ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (ω : ℝ) (δ : ℝ → Fin 2 → ℂ),
      W.IsSymm ∧ (∀ i j, 0 < W i j) ∧
      IsSolution a !![-1, 1; 1, -1] W (fun t _ => Complex.exp (ω * t * Complex.I)) ∧
      IsLinearized a !![-1, 1; 1, -1] W (fun t _ => Complex.exp (ω * t * Complex.I)) δ ∧
      HasExponent δ (2 * a) := by
  let ε : Fin 2 → ℝ := ![1, -1]
  have hE : ∀ (ω t : ℝ), ‖Complex.exp (ω * t * Complex.I)‖ = 1 := fun ω t => by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hd : ∀ (ω t : ℝ), HasDerivAt (fun t : ℝ => Complex.exp (ω * t * Complex.I))
      (Complex.exp (ω * t * Complex.I) * (ω * Complex.I)) t := by
    intro ω t
    have := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (ω : ℂ)).mul_const Complex.I).cexp
    simpa using this
  have hx : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((Real.exp (2 * a * t) : ℝ) : ℂ))
      ((Real.exp (2 * a * t) : ℝ) * (2 * a)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (2 * a)).exp.ofReal_comp
    simpa using this
  refine ⟨!![1 + 2 * a, 1; 1, 1 + 2 * a], 2 + 2 * a,
    fun t j => Complex.exp ((2 + 2 * a : ℝ) * t * Complex.I) * (Real.exp (2 * a * t) : ℝ) * ((1 + Complex.I) * ε j),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · intro t j
    refine (hd _ t).congr_deriv ?_
    fin_cases j <;> simp only [pot, Fin.sum_univ_two, hE] <;> simp <;> ring
  · intro t j
    refine (((hd _ t).mul (hx t)).mul_const ((1 + Complex.I) * (ε j : ℂ))).congr_deriv ?_
    have hr : ∀ k, (star (Complex.exp ((2 + 2 * a : ℝ) * t * Complex.I)) *
        (Complex.exp ((2 + 2 * a : ℝ) * t * Complex.I) * (Real.exp (2 * a * t) : ℝ) * ((1 + Complex.I) * ε k))).re =
        Real.exp (2 * a * t) * ε k := by
      intro k
      have h1 : star (Complex.exp ((2 + 2 * a : ℝ) * t * Complex.I)) * Complex.exp ((2 + 2 * a : ℝ) * t * Complex.I)
          = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hE]; simp
      rw [mul_assoc (Complex.exp _), ← mul_assoc, h1, one_mul, show ((Real.exp (2 * a * t) : ℝ) : ℂ) * ((1 + Complex.I) * (ε k : ℂ)) =
        ((Real.exp (2 * a * t) * ε k : ℝ) : ℂ) * (1 + Complex.I) by push_cast; ring, Complex.re_ofReal_mul]
      simp
    simp only [hr, pot, Fin.sum_univ_two, hE]
    generalize Complex.exp ((2 + 2 * a : ℝ) * t * Complex.I) = E
    generalize Real.exp (2 * a * t) = x
    have hI := Complex.I_sq
    fin_cases j <;> simp [ε] <;>
      first | linear_combination (2 * a * E * x) * hI | linear_combination (-2 * a * E * x) * hI
  · intro t ht
    have := congrFun ht 0
    simp [ε] at this
    have h2 := congrArg Complex.re this
    simp at h2
  · have hn : ∀ t : ℝ, nrm (fun j => Complex.exp ((2 + 2 * a : ℝ) * t * Complex.I) * (Real.exp (2 * a * t) : ℝ) *
        ((1 + Complex.I) * (ε j : ℂ))) = Real.exp (2 * a * t) * nrm (fun j => (1 + Complex.I) * (ε j : ℂ)) := by
      intro t
      rw [nrm, nrm]
      simp_rw [norm_mul (Complex.exp _ * _), norm_mul (Complex.exp _), hE, one_mul, mul_pow (‖_‖)]
      rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hp : 0 < nrm (fun j => (1 + Complex.I) * (ε j : ℂ)) := by
      refine Real.sqrt_pos.2 ?_
      rw [Fin.sum_univ_two]
      have : (1 + Complex.I) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
      have h1 : 0 < ‖(1 + Complex.I) * (ε 0 : ℂ)‖ := by simpa [ε] using this
      positivity
    have h1 : Tendsto (fun t : ℝ => 2 * a + Real.log (nrm (fun j => (1 + Complex.I) * (ε j : ℂ))) / t) atTop
        (𝓝 (2 * a + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hn t, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, add_div, mul_div_cancel_right₀ _ ht.ne']

end P414530

open P414530 OMA.S_mo_414530_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_414530_c2.main := by
  refine ⟨fun n a L W ψ hL _ h h0 => ⟨fun t j => ?_, ?_⟩, fun n a L ψ δ hL _ h h0 => ?_, unstable⟩
  · have hz : ∀ k, (star (ψ t k) * (Complex.I * ψ t k)).re = 0 := by
      intro k
      simp [Complex.mul_re]; ring
    refine ((h t j).const_mul Complex.I).congr_deriv ?_
    simp only [hz, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, add_zero]
    have : ∑ k, (L j k : ℂ) * (Complex.I * ψ t k) = Complex.I * ∑ k, (L j k : ℂ) * ψ t k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  · have hm := mass a L hL (fun t => pot W (ψ t)) ψ h
    refine expo _ (fun h1 => h0 ?_) fun t => by simpa using hm t
    funext j
    simpa using congrFun h1 j
  · refine expo δ h0 (mass a L hL (fun _ _ => 0) δ fun t j => (h t j).congr_deriv ?_)
    simp [pot]
