import OMAStatements.S_mo_401914_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mo_401914_c2

open Finset

private theorem finiteDecay (e : ℕ → ℤ → ℝ) (h : eachBlock e) (S : Finset ℤ) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∑ j ∈ S, e n j < ε := by
  induction S using Finset.induction_on with
  | empty => exact fun _ he => ⟨0, fun _ _ => by simpa using he⟩
  | @insert a S ha ih =>
    intro ε he
    obtain ⟨N,hN⟩ := ih (ε/2) (half_pos he)
    obtain ⟨M,hM⟩ := h a (ε/2) (half_pos he)
    refine ⟨max N M, fun n hn => ?_⟩
    rw [sum_insert ha]
    exact (add_lt_add (hM n (le_of_max_le_right hn)) (hN n (le_of_max_le_left hn))).trans_eq
      (add_halves ε)

theorem OMA.solution : type_of% @OMA.S_mo_401914_c2.main := by
  constructor
  · intro E u χ hp
    let e := err E u χ
    change strong e ↔ eachBlock e ∧ tails e
    constructor
    · intro h
      constructor
      · intro j ε he
        obtain ⟨N,hN⟩ := h ε he
        exact ⟨N, fun n hn => by simpa using hN n hn {j}⟩
      · intro ε he
        obtain ⟨N,hN⟩ := h ε he
        exact ⟨N,∅,fun n hn F _ => hN n hn F⟩
    · rintro ⟨h,ht⟩ ε he
      obtain ⟨N,S,hN⟩ := ht (ε/2) (half_pos he)
      obtain ⟨M,hM⟩ := finiteDecay e h S (ε/2) (half_pos he)
      refine ⟨max N M, fun n hn F => ?_⟩
      have hs : F.filter (fun j => j ∈ S) ⊆ S :=
        fun _ hj => (mem_filter.mp hj).2
      have hd : Disjoint (F.filter (fun j => j ∉ S)) S :=
        disjoint_left.mpr fun _ hj hj' => (mem_filter.mp hj).2 hj'
      have h1 := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hs
        (fun j _ _ => hp n j)) (hM n (le_of_max_le_right hn))
      have h2 := hN n (le_of_max_le_left hn) _ hd
      rw [← sum_filter_add_sum_filter_not F (fun j => j ∈ S) (e n)]
      exact (add_lt_add h1 h2).trans_eq (add_halves ε)
  · refine ⟨fun n j => if j = (n:ℤ) then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro n j
      by_cases h : j = (n:ℤ) <;> simp [h]
    · intro n F
      by_cases h : (n:ℤ) ∈ F <;> simp [h]
    · intro j ε he
      refine ⟨j.toNat+1, fun n hn => ?_⟩
      have h : j ≠ (n:ℤ) := by omega
      simpa [h] using he
    · intro h
      obtain ⟨N,hN⟩ := h 1 zero_lt_one
      simpa using hN N le_rfl {(N:ℤ)}
