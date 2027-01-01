import OMAStatements.S_mo_491660_c2
import Mathlib

open FirstOrder Polynomial

namespace W2e491660

theorem not_sq (K : Type) [Field K] (y : RatFunc K) : y * y ≠ RatFunc.X := by
  intro hy
  have hd : algebraMap K[X] (RatFunc K) y.denom ≠ 0 := RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have e : algebraMap K[X] (RatFunc K) (y.num * y.num)
      = algebraMap K[X] (RatFunc K) (Polynomial.X * y.denom * y.denom) := by
    rw [← RatFunc.num_div_denom y, ← RatFunc.algebraMap_X] at hy
    simp only [map_mul]
    field_simp at hy
    linear_combination hy
  have e2 := RatFunc.algebraMap_injective K e
  have hn : y.num ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e2
    exact mul_ne_zero (mul_ne_zero X_ne_zero y.denom_ne_zero) y.denom_ne_zero e2.symm
  have := congrArg natDegree e2
  rw [natDegree_mul hn hn, natDegree_mul (mul_ne_zero X_ne_zero y.denom_ne_zero) y.denom_ne_zero,
    natDegree_mul X_ne_zero y.denom_ne_zero, natDegree_X] at this
  omega

theorem fails (K : Type) [Field K] :
    letI := Ring.compatibleRingOfRing (RatFunc K)
    ¬ (RatFunc K ⊨ Field.genericMonicPolyHasRoot 2) := by
  letI := Ring.compatibleRingOfRing (RatFunc K)
  rw [Field.realize_genericMonicPolyHasRoot]
  intro h
  have hm : (X ^ 2 - C (RatFunc.X : RatFunc K)).Monic := by
    apply monic_X_pow_sub_C
    norm_num
  have hdeg : (X ^ 2 - C (RatFunc.X : RatFunc K)).natDegree = 2 := natDegree_X_pow_sub_C
  obtain ⟨y, hy⟩ := h ⟨_, hm, hdeg⟩
  simp only [eval_sub, eval_pow, eval_X, eval_C] at hy
  exact not_sq K y (by rw [← sq]; exact sub_eq_zero.mp hy)

theorem holds (K : Type) [Field K] [IsAlgClosed K] :
    letI := Ring.compatibleRingOfRing K
    K ⊨ Field.genericMonicPolyHasRoot 2 := by
  letI := Ring.compatibleRingOfRing K
  rw [Field.realize_genericMonicPolyHasRoot]
  rintro ⟨p, hm, hdeg⟩
  exact IsAlgClosed.exists_root p (by rw [degree_eq_natDegree hm.ne_zero, hdeg]; norm_num)

end W2e491660

open W2e491660 in
theorem OMA.solution : type_of% @OMA.S_mo_491660_c2.main := by
  intro K _
  refine ⟨fails K, fun _ => holds K, ?_⟩
  intro _
  letI := Ring.compatibleRingOfRing K
  letI := Ring.compatibleRingOfRing (RatFunc K)
  intro h
  exact fails K ((Language.elementarilyEquivalent_iff.1 h _).1 (holds K))
