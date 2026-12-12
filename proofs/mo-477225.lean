import OMAStatements.S_mo_477225
import Mathlib
-- Credit: @pankajarm
open MvPolynomial

namespace OMA.X169w7A

theorem quad_decomp {k : Type*} [Field k] (q : OMA.S_mo_477225.QuadraticCoefficients k)
    (b : Bool) : ∃ R : MvPolynomial (Fin 4) k,
      OMA.S_mo_477225.quadOnChart q b = C (q 0) + X 1 * R := by
  cases b
  · refine ⟨C (q 1) + C (q 2) * X 0 + C (q 3) * X 1 + C (q 4) * X 1 * X 0 +
      C (q 5) * X 1 * X 0 ^ 2, ?_⟩
    simp only [OMA.S_mo_477225.quadOnChart, Bool.false_eq_true, if_false]
    ring
  · refine ⟨C (q 1) * X 0 + C (q 2) + C (q 3) * X 1 * X 0 ^ 2 + C (q 4) * X 1 * X 0 +
      C (q 5) * X 1, ?_⟩
    simp only [OMA.S_mo_477225.quadOnChart, if_true]
    ring

theorem sol {k : Type*} [Field k] (a : k) (q : OMA.S_mo_477225.QuadraticCoefficients k)
    (b : Bool) :
      (a ≠ 0 →
        OMA.S_mo_477225.intersectionIdeal a q b =
          Ideal.span {X 1, X 2 + C (q 0 / a) * X 3}) ∧
      (a = 0 → q 0 ≠ 0 →
        OMA.S_mo_477225.intersectionIdeal a q b = Ideal.span {X 1, X 3}) ∧
      (a = 0 → q 0 = 0 →
        OMA.S_mo_477225.intersectionIdeal a q b = Ideal.span {X 1}) := by
  obtain ⟨R, hR⟩ := quad_decomp q b
  unfold OMA.S_mo_477225.intersectionIdeal
  rw [hR]
  refine ⟨fun ha => ?_, fun ha hq => ?_, fun ha hq => ?_⟩
  · have h1 : (C a : MvPolynomial (Fin 4) k) * C a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    have h2 : (C a : MvPolynomial (Fin 4) k) * C (q 0 / a) = C (q 0) := by
      rw [← map_mul, mul_div_cancel₀ _ ha]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | hx
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [SetLike.mem_coe, Ideal.mem_span_pair]
        exact ⟨R * X 3, C a, by linear_combination (X 3 : MvPolynomial (Fin 4) k) * h2⟩
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | hx
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [SetLike.mem_coe, Ideal.mem_span_pair]
        refine ⟨-(C a⁻¹ * R * X 3), C a⁻¹, ?_⟩
        linear_combination (X 2 + C (q 0 / a) * X 3 : MvPolynomial (Fin 4) k) * h1
          - (C a⁻¹ * X 3 : MvPolynomial (Fin 4) k) * h2
  · subst ha
    have h1 : (C (q 0) : MvPolynomial (Fin 4) k) * C (q 0)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hq, map_one]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | hx
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [SetLike.mem_coe, Ideal.mem_span_pair]
        exact ⟨R * X 3, C (q 0), by simp only [map_zero]; ring⟩
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | hx
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [SetLike.mem_coe, Ideal.mem_span_pair]
        refine ⟨-(C (q 0)⁻¹ * R * X 3), C (q 0)⁻¹, ?_⟩
        simp only [map_zero]
        linear_combination (X 3 : MvPolynomial (Fin 4) k) * h1
  · subst ha
    rw [hq]
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | hx
      · exact Ideal.subset_span (by simp)
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [SetLike.mem_coe, Ideal.mem_span_singleton']
        exact ⟨R * X 3, by simp only [map_zero]; ring⟩
    · exact Ideal.span_mono (by simp)

end OMA.X169w7A

theorem OMA.solution : type_of% @OMA.S_mo_477225.main := by
  intro k _ a q b
  exact OMA.X169w7A.sol a q b
