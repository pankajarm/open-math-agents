import OMAStatements.S_mo_291080_c2
import Mathlib

namespace MO291080C2

open OMA.S_mo_291080_c2

/-- A sum of `s` positive `k`-th powers is at least `s`. -/
theorem sum_pow_ge (s k : ℕ) (v : Fin s → ℕ) (hv : ∀ i, 1 ≤ v i) :
    s ≤ ∑ i, v i ^ k := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin s)), (1 : ℕ) ≤ v i ^ k :=
    fun i _ => Nat.one_le_pow _ _ (hv i)
  have := Finset.sum_le_sum h
  simpa using this

theorem part1 (s k : ℕ) (hs : 2 ≤ s) : r s k 1 = 0 := by
  unfold r
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv hsum
  rw [Fintype.mem_piFinset] at hv
  have hv1 : ∀ i, 1 ≤ v i := fun i => (Finset.mem_Icc.mp (hv i)).1
  have := sum_pow_ge s k v hv1
  omega

theorem part2 (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : p.Prime) : r 1 k p = 0 := by
  unfold r
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hsum
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
    Finset.sum_singleton] at hsum
  rw [← hsum] at hp
  have := Nat.Prime.eq_one_of_pow hp
  omega

end MO291080C2

theorem OMA.solution : type_of% @OMA.S_mo_291080_c2.main :=
  ⟨MO291080C2.part1, MO291080C2.part2⟩
