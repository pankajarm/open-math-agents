import OMAStatements.S_mo_199039
import Mathlib
-- Credit: @pankajarm
open MeasureTheory ComplexConjugate
open scoped BigOperators
open OMA.S_mo_199039

theorem x198_a_norm (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

theorem x198_a_int {E : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace (E →ₗ[ℝ] ℝ)] (P : Measure (E →ₗ[ℝ] ℝ)) [IsProbabilityMeasure P]
    (hm : ∀ f : E, AEStronglyMeasurable (fun u : E →ₗ[ℝ] ℝ => u f) P) (f : E) :
    Integrable (fun u : E →ₗ[ℝ] ℝ => Complex.exp (Complex.I * (u f : ℂ))) P := by
  have hc : Continuous (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine Integrable.of_bound (hc.comp_aestronglyMeasurable (hm f)) 1 ?_
  exact Filter.Eventually.of_forall (fun u => (x198_a_norm (u f)).le)

theorem x198_a_pt {E : Type} [AddCommGroup E] [Module ℝ E] (n : ℕ) (c : Fin n → ℂ)
    (f : Fin n → E) (u : E →ₗ[ℝ] ℝ) :
    ∑ j : Fin n, ∑ k : Fin n,
      c j * star (c k) * Complex.exp (Complex.I * ((u (f j - f k) : ℝ) : ℂ)) =
      ((Complex.normSq (∑ j : Fin n, c j * Complex.exp (Complex.I * ((u (f j) : ℝ) : ℂ))) : ℝ)
        : ℂ) := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, map_sub,
    Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add, Complex.star_def]
  rw [neg_mul]
  ring

theorem x198_a_all {E : Type} [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace (E →ₗ[ℝ] ℝ)] (P : Measure (E →ₗ[ℝ] ℝ)) [IsProbabilityMeasure P]
    (hm : ∀ f : E, AEStronglyMeasurable (fun u : E →ₗ[ℝ] ℝ => u f) P) :
      charFunc P 0 = 1 ∧
      (∀ f : E, ‖charFunc P f‖ ≤ 1) ∧
      (∀ f : E, charFunc P (-f) = star (charFunc P f)) ∧
      (∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → E),
        0 ≤ (∑ j : Fin n, ∑ k : Fin n,
          c j * star (c k) * charFunc P (f j - f k)).re) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [charFunc]
  · intro f
    unfold charFunc
    calc ‖∫ u, Complex.exp (Complex.I * (u f : ℂ)) ∂P‖ ≤ 1 * P.real Set.univ :=
          norm_integral_le_of_norm_le_const
            (Filter.Eventually.of_forall (fun u => (x198_a_norm (u f)).le))
      _ = 1 := by simp
  · intro f
    unfold charFunc
    rw [Complex.star_def, ← integral_conj]
    congr 1
    funext u
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, map_neg,
      Complex.ofReal_neg]
    ring_nf
  · intro n c f
    have h1 : ∑ j : Fin n, ∑ k : Fin n, c j * star (c k) * charFunc P (f j - f k) =
        ∫ u, ∑ j : Fin n, ∑ k : Fin n,
          c j * star (c k) * Complex.exp (Complex.I * ((u (f j - f k) : ℝ) : ℂ)) ∂P := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro k _
          rw [charFunc, integral_const_mul]
        · intro k _
          exact (x198_a_int P hm (f j - f k)).const_mul _
      · intro j _
        exact integrable_finsetSum _ (fun k _ => (x198_a_int P hm (f j - f k)).const_mul _)
    rw [h1]
    simp_rw [x198_a_pt n c f]
    rw [integral_complex_ofReal, Complex.ofReal_re]
    exact integral_nonneg (fun u => Complex.normSq_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_199039.main := by
  intro E _ _ _ P _ hm
  exact x198_a_all P hm
