import OMAStatements.S_mo_352320_c2
import Mathlib

open Polynomial

namespace W2C352320

theorem lin_mem {K : Type} [Field K] (s t : K) :
    C s * X - C t ∈ OMA.S_mo_352320_c2.fiber s t := by
  have h1 : X ^ 2 - C s ∈ OMA.S_mo_352320_c2.fiber s t := Ideal.subset_span (by simp)
  have h2 : X ^ 3 - C t ∈ OMA.S_mo_352320_c2.fiber s t := Ideal.subset_span (by simp)
  have : C s * X - C t = (X ^ 3 - C t) - X * (X ^ 2 - C s) := by ring
  rw [this]
  exact Ideal.sub_mem _ h2 (Ideal.mul_mem_left _ _ h1)

theorem not_top_of_deg {K : Type} [Field K] (p : K[X]) (hp : 0 < p.natDegree) :
    Ideal.span {p} ≠ ⊤ := by
  intro h
  rw [Ideal.span_singleton_eq_top] at h
  have := natDegree_eq_zero_of_isUnit h
  omega

end W2C352320

open W2C352320 in
theorem OMA.solution : type_of% @OMA.S_mo_352320_c2.main := by
  intro K _ s t
  have h1 : X ^ 2 - C s ∈ OMA.S_mo_352320_c2.fiber s t := Ideal.subset_span (by simp)
  refine ⟨?_, ?_, ?_⟩
  · intro hst
    rw [Ideal.eq_top_iff_one]
    by_cases hs : s = 0
    · subst hs
      have ht : t ≠ 0 := by
        intro ht; apply hst; subst ht; ring
      have hm := lin_mem (0 : K) t
      have : (1 : K[X]) = C (-t⁻¹) * (C 0 * X - C t) := by
        rw [C_0, zero_mul, zero_sub, mul_neg, ← C_mul, neg_mul, inv_mul_cancel₀ ht]; simp
      rw [this]; exact Ideal.mul_mem_left _ _ hm
    · have hm := lin_mem s t
      have hu : s ^ 3 - t ^ 2 ≠ 0 := sub_ne_zero.mpr hst
      have key : C (s ^ 3 - t ^ 2) = C (s ^ 2) * (X ^ 2 - C s) * (-1)
          + (C s * X + C t) * (C s * X - C t) := by
        simp only [map_sub, map_pow]; ring
      have hmem : C (s ^ 3 - t ^ 2) ∈ OMA.S_mo_352320_c2.fiber s t := by
        rw [key]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h1))
          (Ideal.mul_mem_left _ _ hm)
      have : (1 : K[X]) = C (s ^ 3 - t ^ 2)⁻¹ * C (s ^ 3 - t ^ 2) := by
        rw [← C_mul, inv_mul_cancel₀ hu, C_1]
      rw [this]; exact Ideal.mul_mem_left _ _ hmem
  · intro hst hs
    set a := t / s with ha
    have has : a ^ 2 = s := by
      rw [ha, div_pow]; field_simp; rw [← hst]
    have hat : a ^ 3 = t := by
      rw [ha, div_pow]; field_simp; rw [show t ^ 3 = t * t ^ 2 by ring, ← hst]
    have hq : OMA.S_mo_352320_c2.fiber s t = Ideal.span {X - C a} := by
      apply le_antisymm
      · rw [OMA.S_mo_352320_c2.fiber, Ideal.span_le]
        intro f hf
        rcases hf with rfl | rfl
        · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          exact ⟨X + C a, by rw [← has, C_pow]; ring⟩
        · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          exact ⟨X ^ 2 + C a * X + C a ^ 2, by rw [← hat, C_pow]; ring⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
        have hm := lin_mem s t
        have : X - C a = C s⁻¹ * (C s * X - C t) := by
          rw [mul_sub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul, ← C_mul, ha,
            div_eq_inv_mul]
        rw [this]; exact Ideal.mul_mem_left _ _ hm
    refine ⟨hq, ?_⟩
    rw [hq]
    apply not_top_of_deg
    rw [natDegree_X_sub_C]; omega
  · have hq : OMA.S_mo_352320_c2.fiber (0 : K) 0 = Ideal.span {X ^ 2} := by
      apply le_antisymm
      · rw [OMA.S_mo_352320_c2.fiber, Ideal.span_le]
        intro f hf
        rcases hf with rfl | rfl
        · simp
        · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
          exact ⟨X, by simp; ring⟩
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
        exact Ideal.subset_span (by simp)
    refine ⟨hq, ?_⟩
    rw [hq]
    apply not_top_of_deg
    rw [natDegree_X_pow]; omega
