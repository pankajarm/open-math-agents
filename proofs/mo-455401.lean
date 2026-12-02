import OMAStatements.S_mo_455401
import Mathlib

namespace OMA.P455401

open LaurentPolynomial

noncomputable abbrev A : Subalgebra ℂ ℂ[T;T⁻¹] := Algebra.adjoin ℂ {(T 1 + T (-1) : ℂ[T;T⁻¹])}

lemma gen_mem : (T 1 + T (-1) : ℂ[T;T⁻¹]) ∈ A := Algebra.subset_adjoin rfl

lemma TT_nat (k : ℕ) : (T (k : ℤ) + T (-(k : ℤ)) : ℂ[T;T⁻¹]) ∈ A ∧
    (T ((k + 1 : ℕ) : ℤ) + T (-((k + 1 : ℕ) : ℤ)) : ℂ[T;T⁻¹]) ∈ A := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [gen_mem]⟩
    simp only [Nat.cast_zero, neg_zero, T_zero]
    exact Subalgebra.add_mem _ (Subalgebra.one_mem _) (Subalgebra.one_mem _)
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : (T (((k + 1 + 1 : ℕ)) : ℤ) + T (-((k + 1 + 1 : ℕ) : ℤ)) : ℂ[T;T⁻¹]) =
        (T 1 + T (-1)) * (T ((k + 1 : ℕ) : ℤ) + T (-((k + 1 : ℕ) : ℤ))) -
          (T (k : ℤ) + T (-(k : ℤ))) := by
      have h1 : (T 1 * T ((k + 1 : ℕ) : ℤ) : ℂ[T;T⁻¹]) = T ((k + 1 + 1 : ℕ) : ℤ) := by
        rw [← T_add]; congr 1; push_cast; ring
      have h2 : (T 1 * T (-((k + 1 : ℕ) : ℤ)) : ℂ[T;T⁻¹]) = T (-(k : ℤ)) := by
        rw [← T_add]; congr 1; push_cast; ring
      have h3 : (T (-1) * T ((k + 1 : ℕ) : ℤ) : ℂ[T;T⁻¹]) = T (k : ℤ) := by
        rw [← T_add]; congr 1; push_cast; ring
      have h4 : (T (-1) * T (-((k + 1 : ℕ) : ℤ)) : ℂ[T;T⁻¹]) = T (-((k + 1 + 1 : ℕ) : ℤ)) := by
        rw [← T_add]; congr 1; push_cast; ring
      rw [add_mul, mul_add, mul_add, h1, h2, h3, h4]
      abel
    rw [e]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ gen_mem ih.2) ih.1

lemma TT (n : ℤ) : (T n + T (-n) : ℂ[T;T⁻¹]) ∈ A := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact (TT_nat k).1
  · rw [neg_neg, add_comm]; exact (TT_nat k).1

lemma add_invert_mem (p : ℂ[T;T⁻¹]) : p + invert p ∈ A := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_add_add_comm]
    exact Subalgebra.add_mem _ hp hq
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, ← mul_add]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem A a) (TT n)

end OMA.P455401

open LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_455401.main := by
  ext f
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hf
    have h := OMA.P455401.add_invert_mem f
    rw [hf] at h
    have h2 := Subalgebra.smul_mem OMA.P455401.A h (1 / 2 : ℂ)
    have e : (1 / 2 : ℂ) • (f + f) = f := by
      rw [← two_smul ℂ f, smul_smul]; norm_num
    rwa [e] at h2
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [add_comm]
    | algebraMap r => exact AlgEquiv.commutes _ r
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]

