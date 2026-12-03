import OMAStatements.S_mo_313576
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  refine ⟨?_, ?_⟩
  · simp only [zero_mul, zero_add]
    exact Function.bijective_id
  intro z hz
  refine ⟨?_, ?_⟩
  · intro y
    set P : ℂ[X] := C z * X ^ d + X - C y with hP
    have hdeg : P.natDegree = d := by
      rw [hP]
      compute_degree!
      · simp [show (1:ℕ) ≠ d by omega, show d ≠ 0 by omega, hz]
      · omega
    have hP0 : P ≠ 0 := by
      intro h
      rw [h, natDegree_zero] at hdeg
      omega
    have hsub : {x : ℂ | z * x ^ d + x = y} ⊆ (P.roots.toFinset : Set ℂ) := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hP]
      simp [hx]
    calc {x : ℂ | z * x ^ d + x = y}.ncard ≤ (P.roots.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = P.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' P
      _ = d := hdeg
  · have hd1 : 0 < d - 1 := by omega
    have ha : (-z⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
    set T : Finset ℂ := (nthRoots (d - 1) (-z⁻¹)).toFinset with hT
    have hset : {x : ℂ | z * x ^ d + x = 0} = insert 0 (T : Set ℂ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Finset.mem_coe, hT, Multiset.mem_toFinset,
        mem_nthRoots hd1]
      have e : z * x ^ d + x = x * (z * (x ^ (d - 1) + z⁻¹)) := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ]
        field_simp
      rw [e, mul_eq_zero, mul_eq_zero, eq_neg_iff_add_eq_zero]
      simp [hz]
    have h0 : (0 : ℂ) ∉ (T : Set ℂ) := by
      simp only [Finset.mem_coe, hT, Multiset.mem_toFinset, mem_nthRoots hd1]
      rw [zero_pow (by omega)]
      exact fun h => ha h.symm
    rw [hset, Set.ncard_insert_of_notMem h0 (Finset.finite_toSet _), Set.ncard_coe_finset, hT,
      Multiset.toFinset_card_of_nodup
        ((Complex.isPrimitiveRoot_exp (d - 1) (by omega)).nthRoots_nodup ha),
      (Complex.isPrimitiveRoot_exp (d - 1) (by omega)).card_nthRoots,
      if_pos (IsAlgClosed.exists_pow_nat_eq _ hd1)]
    omega
