import OMAStatements.S_arxiv_1809_04186_c2
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

open OMA.S_arxiv_1809_04186_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_04186_c2.main := by
  intro C _ P K σ τ satellite earlier diag
  have test (i j) : σ i (P (K j) - P 0) = τ i (K j) := by
    rw [map_sub, satellite, add_sub_cancel_left]
  constructor
  · intro h
    apply diag 0
    rw [← test, h, sub_self, map_zero]
  intro s a relation i hi
  apply Classical.byContradiction
  intro nonzero
  let t := s.filter (fun j => a j ≠ 0)
  have hne : t.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, nonzero⟩⟩
  let m := t.max' hne
  have hm : m ∈ t := Finset.max'_mem t hne
  obtain ⟨ms, am⟩ := Finset.mem_filter.mp hm
  have eq := congrArg (σ m) relation
  rw [map_sum, map_zero] at eq
  simp_rw [map_zsmul, test, zsmul_eq_mul, Int.cast_id] at eq
  have other (j) (hj : j ∈ s) (hne : j ≠ m) : a j * τ m (K j) = 0 := by
    by_cases hz : a j = 0
    · rw [hz, zero_mul]
    have mem : j ∈ t := Finset.mem_filter.mpr ⟨hj, hz⟩
    have le : j ≤ m := Finset.le_max' t j mem
    rw [earlier m j (lt_of_le_of_ne le hne), mul_zero]
  rw [Finset.sum_eq_single_of_mem m ms other] at eq
  exact (mul_ne_zero am (diag m)) eq
