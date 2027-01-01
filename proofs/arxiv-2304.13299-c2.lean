import OMAStatements.S_arxiv_2304_13299_c2
import Mathlib

namespace WG00e

open OMA.S_arxiv_2304_13299_c2

variable {V : Type} [Fintype V] [DecidableEq V]

lemma inner_edges (n : ℕ) (A : Finset (Fin (n + 1))) (hA : A.Nonempty) :
    (Finset.univ.filter fun k : Fin n => k.castSucc ∈ A ∧ k.succ ∈ A).card ≤ A.card - 1 := by
  rw [← Finset.card_erase_of_mem (A.max'_mem hA)]
  apply Finset.card_le_card_of_injOn (fun k => k.castSucc)
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
    simp only [Finset.coe_erase, Set.mem_diff, Finset.mem_coe, Set.mem_singleton_iff]
    refine ⟨hk.1, ?_⟩
    intro h
    have h1 : k.succ ≤ A.max' hA := A.le_max' _ hk.2
    have h2 : k.castSucc < k.succ := Fin.castSucc_lt_succ
    rw [h] at h2
    exact absurd h1 (not_le.2 h2)
  · intro x _ y _ h
    exact Fin.castSucc_injective n h

lemma coverCount_cons (A : Finset V) (D : Multiset (Finset V)) (i j : V) :
    coverCount (A ::ₘ D) i j = (if i ∈ A ∧ j ∈ A then 1 else 0) + coverCount D i j := by
  unfold coverCount
  by_cases h : i ∈ A ∧ j ∈ A
  · rw [Multiset.filter_cons, if_pos h, if_pos h]; simp [add_comm]
  · rw [Multiset.filter_cons, if_neg h, if_neg h]; simp

lemma sum_cover_le (n : ℕ) (D : Multiset (Finset (Fin (n + 1)))) (hD : ∀ A ∈ D, A.Nonempty) :
    ∑ k : Fin n, coverCount D k.castSucc k.succ ≤ clusterCost D := by
  induction D using Multiset.induction_on with
  | empty => simp [coverCount, clusterCost]
  | cons A D ih =>
    have hA : A.Nonempty := hD A (Multiset.mem_cons_self A D)
    have hD' : ∀ B ∈ D, B.Nonempty := fun B hB => hD B (Multiset.mem_cons_of_mem hB)
    simp only [coverCount_cons, Finset.sum_add_distrib]
    have hc : clusterCost (A ::ₘ D) = (A.card - 1) + clusterCost D := by
      simp [clusterCost]
    rw [hc]
    have h1 : ∑ k : Fin n, (if k.castSucc ∈ A ∧ k.succ ∈ A then 1 else 0) ≤ A.card - 1 := by
      rw [Finset.sum_boole]
      exact_mod_cast inner_edges n A hA
    exact Nat.add_le_add h1 (ih hD')

lemma adj_edge (n : ℕ) (k : Fin n) :
    (SimpleGraph.pathGraph (n + 1)).Adj k.castSucc k.succ := by
  rw [SimpleGraph.pathGraph_adj]
  left
  simp [Fin.val_succ]

lemma lower (n : ℕ) (m : ℕ) (a : Fin (n + 1) → ℕ) (D : Multiset (Finset (Fin (n + 1))))
    (hm : 0 < m) (hc : Covers (SimpleGraph.pathGraph (n + 1)) m a D) :
    (n : ℝ) ≤ price m a D := by
  obtain ⟨hne, hcov⟩ := hc
  have key : m * n ≤ 2 * ∑ i, a i + clusterCost D := by
    have h1 : ∑ _k : Fin n, m ≤ ∑ k : Fin n,
        (a k.castSucc + a k.succ + coverCount D k.castSucc k.succ) :=
      Finset.sum_le_sum fun k _ => hcov _ _ (adj_edge n k)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have h2 : ∑ k : Fin n, a k.castSucc ≤ ∑ i, a i := by
      have := Fin.sum_univ_castSucc a
      rw [this]; exact Nat.le_add_right _ _
    have h3 : ∑ k : Fin n, a k.succ ≤ ∑ i, a i := by
      have := Fin.sum_univ_succ a
      rw [this]; exact Nat.le_add_left _ _
    have h4 := sum_cover_le n D hne
    calc m * n = n * m := Nat.mul_comm _ _
      _ ≤ _ := h1
      _ ≤ ∑ i, a i + ∑ i, a i + clusterCost D := by omega
      _ = 2 * ∑ i, a i + clusterCost D := by ring
  unfold price
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hm']
  have : ((m * n : ℕ) : ℝ) ≤ ((2 * ∑ i, a i + clusterCost D : ℕ) : ℝ) := by exact_mod_cast key
  push_cast at this ⊢
  linarith

lemma upper_mem (n : ℕ) : Covers (SimpleGraph.pathGraph (n + 1)) 1 (fun _ => 0)
    {(Finset.univ : Finset (Fin (n + 1)))} ∧
    laminar ({(Finset.univ : Finset (Fin (n + 1)))} : Multiset (Finset (Fin (n + 1)))) ∧
    price 1 (fun _ : Fin (n + 1) => 0) {(Finset.univ : Finset (Fin (n + 1)))} = n := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro A hA
    rw [Multiset.mem_singleton] at hA
    rw [hA]; exact Finset.univ_nonempty
  · intro i j _
    unfold coverCount
    rw [Multiset.filter_singleton, if_pos ⟨Finset.mem_univ _, Finset.mem_univ _⟩]
    simp
  · intro A hA B hB
    rw [Multiset.mem_singleton] at hA hB
    left; rw [hA, hB]
  · simp [price, clusterCost]

end WG00e

open WG00e OMA.S_arxiv_2304_13299_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13299_c2.main := by
  intro n
  obtain ⟨hcov, hlam, hpr⟩ := upper_mem n
  constructor
  · apply le_antisymm
    · apply csInf_le
      · refine ⟨n, ?_⟩
        rintro s ⟨m, a, D, hm, hc, _, rfl⟩
        exact lower n m a D hm hc
      · exact ⟨1, _, _, Nat.one_pos, hcov, hlam, hpr.symm⟩
    · refine le_csInf ⟨price 1 (fun _ : Fin (n + 1) => 0) {(Finset.univ : Finset (Fin (n + 1)))},
        1, _, _, Nat.one_pos, hcov, hlam, rfl⟩ ?_
      rintro s ⟨m, a, D, hm, hc, _, rfl⟩
      exact lower n m a D hm hc
  · apply le_antisymm
    · apply csInf_le
      · refine ⟨n, ?_⟩
        rintro s ⟨m, a, D, hm, hc, rfl⟩
        exact lower n m a D hm hc
      · exact ⟨1, _, _, Nat.one_pos, hcov, hpr.symm⟩
    · refine le_csInf ⟨price 1 (fun _ : Fin (n + 1) => 0) {(Finset.univ : Finset (Fin (n + 1)))},
        1, _, _, Nat.one_pos, hcov, rfl⟩ ?_
      rintro s ⟨m, a, D, hm, hc, rfl⟩
      exact lower n m a D hm hc
