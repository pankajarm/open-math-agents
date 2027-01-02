import OMAStatements.S_mo_405171_c2
import Mathlib

namespace MO405171C2

open Polynomial

lemma quartic_coprime (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    IsCoprime (X ^ 4 + 1 : K[X]) (derivative (X ^ 4 + 1 : K[X])) := by
  have hc : (C (1 / 4 : K)) * C ((4 : ℕ) : K) = 1 := by
    rw [← C_mul]; norm_num
  refine ⟨1, -(C (1 / 4 : K)) * X, ?_⟩
  simp only [derivative_add, derivative_X_pow, derivative_one, add_zero]
  norm_num
  linear_combination (-(X : K[X]) ^ 4) * hc

lemma no_point (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y z : K)
    (h : y ^ 2 = -(x ^ 4 + z ^ 4)) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx : 0 ≤ x ^ 4 := by positivity
  have hz : 0 ≤ z ^ 4 := by positivity
  have hy : 0 ≤ y ^ 2 := by positivity
  have ex : x ^ 4 = 0 := by linarith
  have ez : z ^ 4 = 0 := by linarith
  have ey : y ^ 2 = 0 := by linarith
  exact ⟨pow_eq_zero_iff (by norm_num) |>.mp ex, pow_eq_zero_iff (by norm_num) |>.mp ey,
    pow_eq_zero_iff (by norm_num) |>.mp ez⟩

lemma eval_neg_cubic (F : MvPolynomial (Fin 3) ℝ) (hF : F.IsHomogeneous 3) (v : Fin 3 → ℝ) :
    MvPolynomial.eval (-v) F = - MvPolynomial.eval v F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdeg : ∑ i, d i = 3 := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hF (MvPolynomial.mem_support_iff.mp hd)
  have hp : ∏ i, (-v) i ^ d i = - ∏ i, v i ^ d i := by
    have hi : ∀ i, (-v) i ^ d i = (-1 : ℝ) ^ d i * v i ^ d i := fun i => by
      rw [Pi.neg_apply, neg_pow]
    rw [Finset.prod_congr rfl (fun i _ => hi i), Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
    ring
  rw [hp]; ring

lemma cubic_form_has_zero (F : MvPolynomial (Fin 3) ℝ) (hF : F.IsHomogeneous 3) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ MvPolynomial.eval v F = 0 := by
  let γ : ℝ → (Fin 3 → ℝ) := fun t => ![Real.cos t, Real.sin t, 0]
  have hγ : Continuous γ := by
    refine continuous_pi (fun i => ?_)
    fin_cases i <;> simp [γ] <;> fun_prop
  have hne : ∀ t, γ t ≠ 0 := by
    intro t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [γ] at h0 h1
    have := Real.cos_sq_add_sin_sq t
    rw [h0, h1] at this; norm_num at this
  have hπ : γ Real.pi = - γ 0 := by
    funext i; fin_cases i <;> simp [γ]
  let φ : ℝ → ℝ := fun t => MvPolynomial.eval (γ t) F
  have hφ : Continuous φ := (MvPolynomial.continuous_eval F).comp hγ
  have hφπ : φ Real.pi = - φ 0 := by
    simp only [φ, hπ, eval_neg_cubic F hF]
  have key : ∃ t ∈ Set.Icc 0 Real.pi, φ t = 0 := by
    rcases le_total (φ 0) 0 with h | h
    · have hm : (0 : ℝ) ∈ Set.Icc (φ 0) (φ Real.pi) := ⟨h, by rw [hφπ]; linarith⟩
      exact intermediate_value_Icc Real.pi_pos.le hφ.continuousOn hm
    · have hm : (0 : ℝ) ∈ Set.Icc (φ Real.pi) (φ 0) := ⟨by rw [hφπ]; linarith, h⟩
      exact intermediate_value_Icc' Real.pi_pos.le hφ.continuousOn hm
  obtain ⟨t, -, ht⟩ := key
  exact ⟨γ t, hne t, ht⟩

end MO405171C2

theorem OMA.solution : type_of% @OMA.S_mo_405171_c2.main := by
  refine ⟨fun K _ _ _ => ⟨MO405171C2.quartic_coprime K, MO405171C2.no_point K⟩, ?_⟩
  exact MO405171C2.cubic_form_has_zero
