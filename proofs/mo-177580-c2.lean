import OMAStatements.S_mo_177580_c2
import Mathlib

open Polynomial OMA.S_mo_177580_c2

private lemma flat_of_monic {g : ℤ[X]} (hg : g.Monic) : Module.Flat ℤ (AdjoinRoot g) := by
  have := Module.Free.of_basis (AdjoinRoot.powerBasis' hg).basis
  infer_instance

private lemma monic2 : (X - 2 : ℤ[X]).Monic := by
  simpa using monic_X_sub_C (2 : ℤ)

private lemma J_eq : J = Ideal.span {2, X} := by
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Ideal.subset_span (by simp), ?_⟩
    rw [SetLike.mem_coe, Ideal.mem_span_pair]
    exact ⟨-1, 1, by ring⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, Ideal.subset_span (by simp)⟩
    rw [SetLike.mem_coe, Ideal.mem_span_pair]
    exact ⟨1, -1, by ring⟩

private lemma two_mem : (2 : ℤ[X]) ∈ J := by
  rw [J_eq]; exact Ideal.subset_span (by simp)

private lemma J_ne_top : J ≠ ⊤ := by
  intro h
  have h1 : (1 : ℤ[X]) ∈ J := by rw [h]; trivial
  rw [J_eq, Ideal.mem_span_pair] at h1
  obtain ⟨c, d, hcd⟩ := h1
  have := congrArg (eval 0) hcd
  simp only [eval_add, eval_mul, eval_X, mul_zero, add_zero, eval_one] at this
  have h2 : eval 0 (2 : ℤ[X]) = 2 := by simp
  rw [h2] at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_177580_c2.main := by
  have hnt : Nontrivial (ℤ[X] ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr J_ne_top
  have h2 : (2 : ℤ[X] ⧸ J) = 0 := by
    have := (Ideal.Quotient.eq_zero_iff_mem).mpr two_mem
    rwa [map_ofNat] at this
  refine ⟨J_eq, flat_of_monic (monic_X.mul monic2), flat_of_monic monic_X, flat_of_monic monic2,
    hnt, h2, ?_⟩
  intro hf
  have ht := Module.Flat.torsion_eq_bot (R := ℤ) (M := ℤ[X] ⧸ J)
  have h1 : (1 : ℤ[X] ⧸ J) ∈ Submodule.torsion ℤ (ℤ[X] ⧸ J) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
    change (2 : ℤ) • (1 : ℤ[X] ⧸ J) = 0
    rw [zsmul_eq_mul, mul_one]
    exact_mod_cast h2
  rw [ht, Submodule.mem_bot] at h1
  exact one_ne_zero h1
