import OMAStatements.S_mo_129201_c2
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem OMA.solution : type_of% @OMA.S_mo_129201_c2.main := by
  intro P C _ _ e D A deg hits hd ha contact
  have rel : (e A) • D = (e D) • A := by
    apply e.injective
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id, mul_comm]
  have ratio : e A * deg D = e D * deg A := by
    simpa only [map_zsmul, zsmul_eq_mul, Int.cast_id] using congrArg deg rel
  have nz : deg D ≠ 0 := by
    intro hz
    have h : e D * deg A = 0 := by rw [← ratio, hz, mul_zero]
    have he := (mul_eq_zero.mp h).resolve_right ha.ne'
    exact hd (e.injective (he.trans (map_zero e).symm))
  have meet : hits.Nonempty := by
    by_cases h : hits = Set.univ
    · rw [h]
      exact Set.univ_nonempty
    obtain ⟨S, m, hs, _, he⟩ := contact h
    by_contra hempty
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      hempty ⟨x, (hs x).mp hx⟩
    exact nz (by rw [he,hS,Finset.sum_empty])
  refine ⟨meet, ratio, ?_⟩
  intro _ S m hs hpos he
  have aux : S.Nonempty := by
    obtain ⟨x,hx⟩ := meet
    exact ⟨x, (hs x).mpr hx⟩
  refine ⟨he.symm ▸ Finset.sum_pos hpos aux, ?_⟩
  intro b hb
  rw [he]
  constructor
  · have low : ∑ _x ∈ S, (1 : ℤ) ≤ ∑ x ∈ S, m x :=
      Finset.sum_le_sum (fun x hx => Int.add_one_le_iff.mpr (hpos x hx))
    simpa using low
  · have high : ∑ x ∈ S, m x ≤ ∑ _x ∈ S, b := Finset.sum_le_sum hb
    simpa [nsmul_eq_mul] using high
