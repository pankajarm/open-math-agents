import OMAReductions.R_oeis_a000009_R1

/-! Count odd partitions using Euler’s equality with partitions into distinct parts.
Adding a 1 and adjoining a large odd part to several 3s give disjoint families. -/

open Nat.Partition
open scoped Multiset

private theorem odds_iff {m : ℕ} {p : Nat.Partition m} :
    p ∈ odds m ↔ ∀ v ∈ p.parts, ¬ Even v := by
  simp [odds, restricted]

private def addOne {n : ℕ} (p : ↥(odds n)) : ↥(odds (n+1)) := by
  let b : Nat.Partition (n+1) :=
    { parts := 1 ::ₘ p.val.parts
      parts_pos := by
        intro v hv
        rcases Multiset.mem_cons.mp hv with rfl | hv
        · decide
        · exact p.val.parts_pos hv
      parts_sum := by simp [p.val.parts_sum, Nat.add_comm] }
  refine ⟨b, odds_iff.mpr ?_⟩
  intro v hv
  rcases Multiset.mem_cons.mp hv with rfl | hv
  · decide
  · exact odds_iff.mp p.property _ hv

private def repeats (n j : ℕ) := 2 * j + n % 2
private def lastPart (n j : ℕ) := n + 1 - 3 * repeats n j

private theorem lastPart_large {n k : ℕ} (hn : 6*k+9 ≤ n) (j : Fin k) :
    3 < lastPart n j := by
  have hj := j.isLt
  unfold lastPart repeats
  omega

private def addExtra {n k : ℕ} (hn : 6*k+9 ≤ n) (j : Fin k) : ↥(odds (n+1)) := by
  have h := lastPart_large hn j
  let b : Nat.Partition (n+1) :=
    { parts := lastPart n j ::ₘ Multiset.replicate (repeats n j) 3
      parts_pos := by
        intro v hv
        rcases Multiset.mem_cons.mp hv with rfl | hv
        · omega
        · rw [Multiset.eq_of_mem_replicate hv]
          decide
      parts_sum := by
        simp only [Multiset.sum_cons, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
        change lastPart n j + repeats n j * 3 = n + 1
        unfold lastPart at *
        omega }
  refine ⟨b, odds_iff.mpr ?_⟩
  intro v hv
  change v ∈ lastPart n j ::ₘ Multiset.replicate (repeats n j) 3 at hv
  rcases Multiset.mem_cons.mp hv with rfl | hv
  · intro he
    rcases he with ⟨a, ha⟩
    unfold lastPart repeats at *
    omega
  · rw [Multiset.eq_of_mem_replicate hv]
    decide

private theorem injections {n k : ℕ} (hn : 6*k+9 ≤ n) :
    Function.Injective (Sum.elim (addOne (n:=n)) (addExtra hn)) := by
  have disjoint (p : ↥(odds n)) (j : Fin k) : addOne p ≠ addExtra hn j := by
    intro heq
    have he := congrArg (fun b : ↥(odds (n+1)) => b.val.parts) heq
    change 1 ::ₘ p.val.parts = lastPart n j ::ₘ Multiset.replicate (repeats n j) 3 at he
    have hmem : 1 ∈ 1 ::ₘ p.val.parts := Multiset.mem_cons_self _ _
    rw [he] at hmem
    rcases Multiset.mem_cons.mp hmem with hl | hr
    · have := lastPart_large hn j
      omega
    · have := Multiset.eq_of_mem_replicate hr
      omega
  intro a b heq
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      have he := congrArg (fun t : ↥(odds (n+1)) => t.val.parts) heq
      change 1 ::ₘ p.val.parts = 1 ::ₘ q.val.parts at he
      have hp : p.val.parts = q.val.parts := by simpa using he
      exact congrArg Sum.inl (Subtype.ext (Nat.Partition.ext hp))
    | inr j => exact False.elim (disjoint p j heq)
  | inr j =>
    cases b with
    | inl p => exact False.elim (disjoint p j heq.symm)
    | inr l =>
      have he := congrArg (fun t : ↥(odds (n+1)) => t.val.parts.card) heq
      change (lastPart n j ::ₘ Multiset.replicate (repeats n j) 3).card =
        (lastPart n l ::ₘ Multiset.replicate (repeats n l) 3).card at he
      simp [repeats] at he
      exact congrArg Sum.inr (Fin.ext (by omega))

private theorem growth (k n : ℕ) (hn : 6*k+9 ≤ n) :
    (distincts n).card + k ≤ (distincts (n+1)).card := by
  rw [← card_odds_eq_card_distincts, ← card_odds_eq_card_distincts]
  have h := Fintype.card_le_of_injective _ (injections hn)
  simpa using h

theorem OMA.solution : OMA.R_oeis_a000009_R1.H1 := by
  intro k n hn
  exact growth k n hn
