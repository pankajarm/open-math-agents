import OMAStatements.S_oeis_a293239_c2
import Mathlib

/-!
Facts about the coefficients of the expanded derivatives of x^x: the row k = 0 is binomial, the
support lies in j + k <= n, and the count of nonzero coefficients is between n + 1 and
(n + 1)(n + 2)/2. The upper bound comes from the support, the lower bound from the binomial row.
-/

namespace OMAproof293239

open Finset OMA.S_oeis_a293239_c2

private lemma log_row (n : ℕ) : ∀ j : ℕ, c n j 0 = (n.choose j : ℤ) := by
  induction n with
  | zero => intro j; cases j with
    | zero => simp [c]
    | succ m => simp [c]
  | succ n ih =>
    intro j
    cases j with
    | zero => simp [c, ih]
    | succ m =>
      have : c (n+1) (m+1) 0 = c n (m+1) 0 + c n m 0 := by
        simp [c]
      rw [this, ih, ih, Nat.choose_succ_succ n m]
      push_cast
      ring

private lemma support (n : ℕ) : ∀ j k : ℕ, n < j + k → c n j k = 0 := by
  induction n with
  | zero =>
    intro j k h
    have : ¬ (j = 0 ∧ k = 0) := by omega
    simp [c, this]
  | succ n ih =>
    intro j k h
    have h1 : c n j k = 0 := ih j k (by omega)
    have h2 : (if 0 < j then c n (j-1) k else 0) = 0 := by
      split
      · rename_i hj; exact ih _ _ (by omega)
      · rfl
    have h3 : (if 0 < k then ((j+1 : ℕ) : ℤ) * c n (j+1) (k-1) -
        ((k-1 : ℕ) : ℤ) * c n j (k-1) else 0) = 0 := by
      split
      · rename_i hk
        rw [ih (j+1) (k-1) (by omega), ih j (k-1) (by omega)]; ring
      · rfl
    rw [c, h1, h2, h3]; ring

private def S (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n+1) ×ˢ Finset.range (n+1)).filter (fun jk => c n jk.1 jk.2 ≠ 0)

private lemma a_eq (n : ℕ) : a n = ((S n).card : ℤ) := by
  simp [a, S]

private lemma card_lb (n : ℕ) : n + 1 ≤ (S n).card := by
  have hsub : (Finset.range (n+1)) ×ˢ ({0} : Finset ℕ) ⊆ S n := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hp
    obtain ⟨h1, h2⟩ := hp
    have hc : c n p.1 p.2 ≠ 0 := by
      rw [h2, log_row]
      exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (by omega))
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h1, by omega⟩, hc⟩
  have := Finset.card_le_card hsub
  simpa using this

private lemma sum_sub (m : ℕ) : ∑ j ∈ Finset.range m, (m - j) = ∑ i ∈ Finset.range m, (i + 1) := by
  rw [← Finset.sum_range_reflect (fun i => i + 1) m]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [Finset.mem_range] at hj
  omega

private lemma sum_tri (m : ℕ) : 2 * ∑ i ∈ Finset.range (m+1), (i + 1) = (m + 1) * (m + 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

private lemma card_ub (n : ℕ) : 2 * (S n).card ≤ (n + 1) * (n + 2) := by
  have hsub : S n ⊆ (Finset.range (n+1)).biUnion
      (fun j => ({j} : Finset ℕ) ×ˢ Finset.range (n + 1 - j)) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hjk : p.1 + p.2 ≤ n := by
      by_contra hcon
      exact hp.2 (support n p.1 p.2 (by omega))
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_singleton]
    exact ⟨p.1, by omega, rfl, by omega⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := Finset.range (n+1))
    (t := fun j => ({j} : Finset ℕ) ×ˢ Finset.range (n + 1 - j))
  have h3 : ∑ j ∈ Finset.range (n+1), (({j} : Finset ℕ) ×ˢ Finset.range (n + 1 - j)).card
      = ∑ j ∈ Finset.range (n+1), (n + 1 - j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    simp
  rw [h3, sum_sub] at h2
  have h4 := sum_tri n
  omega

end OMAproof293239

open OMAproof293239 OMA.S_oeis_a293239_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a293239_c2.main := by
  refine ⟨log_row, support, fun n => ?_, fun n => ?_⟩
  · rw [a_eq]; exact_mod_cast card_lb n
  · rw [a_eq]; exact_mod_cast card_ub n
