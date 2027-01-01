import OMAStatements.S_oeis_a274121_c2
import Mathlib

namespace F2A274121

open OMA.S_oeis_a274121_c2

lemma inf_primes : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime

lemma no_prime_in_run (G j : ℕ) (hj2 : 2 ≤ j) (hjG : j ≤ G + 1) :
    ¬ Nat.Prime ((G + 1).factorial + j) := by
  intro hp
  have hd : j ∣ (G + 1).factorial + j :=
    Nat.dvd_add (Nat.dvd_factorial (by omega) hjG) dvd_rfl
  rcases hp.eq_one_or_self_of_dvd j hd with h | h
  · omega
  · have : 0 < (G + 1).factorial := Nat.factorial_pos _
    omega

lemma gap_large (G : ℕ) : ∃ i : ℕ, G < gap i := by
  have hF : 1 ≤ (G + 1).factorial := Nat.factorial_pos _
  set A := (G + 1).factorial + 1 with hA
  have hA2 : 2 ≤ A := by omega
  set c := Nat.count Nat.Prime (A + 1) with hc
  have hcpos : 0 < c := by
    rw [hc, Nat.lt_nth_iff_count_lt inf_primes, Nat.nth_prime_zero_eq_two]
    omega
  refine ⟨c - 1, ?_⟩
  have h1 : Nat.nth Nat.Prime (c - 1) < A + 1 := Nat.nth_lt_of_lt_count (by omega)
  have h2 : A + 1 ≤ Nat.nth Nat.Prime (c - 1 + 1) :=
    (Nat.count_le_iff_le_nth inf_primes).1 (by omega)
  have hP : Nat.Prime (Nat.nth Nat.Prime (c - 1 + 1)) := Nat.nth_mem_of_infinite inf_primes _
  have h3 : (G + 1).factorial + G + 2 ≤ Nat.nth Nat.Prime (c - 1 + 1) := by
    by_contra hlt
    push Not at hlt
    have := no_prime_in_run G (Nat.nth Nat.Prime (c - 1 + 1) - (G + 1).factorial)
      (by omega) (by omega)
    rw [show (G + 1).factorial + (Nat.nth Nat.Prime (c - 1 + 1) - (G + 1).factorial) =
      Nat.nth Nat.Prime (c - 1 + 1) by omega] at this
    exact this hP
  unfold gap
  omega

lemma first_occurrence_beyond (B : ℕ) : ∃ i, B < i ∧ occurrence i = 1 := by
  obtain ⟨i0, hi0⟩ := gap_large ((Finset.range (B + 1)).sup gap)
  have hex : ∃ j, gap j = gap i0 := ⟨i0, rfl⟩
  classical
  set i := Nat.find hex with hi
  have hgi : gap i = gap i0 := Nat.find_spec hex
  have hmin : ∀ j < i, gap j ≠ gap i := by
    intro j hj
    rw [hgi]
    exact Nat.find_min hex hj
  refine ⟨i, ?_, ?_⟩
  · by_contra hle
    push Not at hle
    have : gap i ≤ (Finset.range (B + 1)).sup gap :=
      Finset.le_sup (f := gap) (Finset.mem_range.2 (by omega))
    omega
  · unfold occurrence
    rw [Nat.count_succ]
    have h0 : Nat.count (fun j => gap j = gap i) i = 0 := by
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j hj
      exact hmin j (Finset.mem_range.1 hj)
    rw [h0]
    simp

lemma infinite_ones : {i : ℕ | occurrence i = 1}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨i, hBi, hi⟩ := first_occurrence_beyond B
  exact ⟨i, hi, hBi⟩

end F2A274121

theorem OMA.solution : type_of% @OMA.S_oeis_a274121_c2.main :=
  ⟨F2A274121.gap_large, F2A274121.infinite_ones⟩
