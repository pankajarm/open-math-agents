import OMAStatements.S_oeis_a324154_c2
import Mathlib

namespace Zf324154

open OMA.S_oeis_a324154_c2

lemma Icc_succ (c : ℕ) : Finset.Icc 1 (c + 1) = insert (c + 1) (Finset.Icc 1 c) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

lemma count_succ (p : ℕ → Prop) [DecidablePred p] (c : ℕ) :
    ((Finset.Icc 1 (c + 1)).filter p).card =
      ((Finset.Icc 1 c).filter p).card + if p (c + 1) then 1 else 0 := by
  rw [Icc_succ, Finset.filter_insert]
  have hn : c + 1 ∉ (Finset.Icc 1 c).filter p := by simp
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hn]
  · rfl

theorem key (b : ℕ) (hb : 2 ≤ b) (hex : ∃ N, 0 < N ∧ atLeastAsManyPrimes b N) :
    (a b).Prime ∧ 0 ∈ Nat.digits b (a b) ∧ primeCount (a b) = zerofreeCount b (a b) := by
  have hmem : 0 < a b ∧ atLeastAsManyPrimes b (a b) := Nat.sInf_mem hex
  obtain ⟨hpos, hge⟩ := hmem
  have hne1 : a b ≠ 1 := by
    intro h1
    rw [h1] at hge
    unfold atLeastAsManyPrimes at hge
    have hd : Nat.digits b 1 = [1] := Nat.digits_of_lt b 1 one_ne_zero (by omega)
    simp [Finset.Icc_self, Finset.filter_singleton, Nat.not_prime_one, hd] at hge
  obtain ⟨c, hc⟩ : ∃ c, a b = c + 1 := ⟨a b - 1, by omega⟩
  have hc1 : 1 ≤ c := by omega
  have hnot : ¬ atLeastAsManyPrimes b c := by
    intro h
    have := Nat.sInf_le (show c ∈ {N | 0 < N ∧ atLeastAsManyPrimes b N} from ⟨hc1, h⟩)
    rw [← a] at this
    omega
  unfold atLeastAsManyPrimes at hge hnot
  rw [hc, count_succ, count_succ] at hge
  rw [not_le] at hnot
  rw [hc]
  unfold primeCount zerofreeCount
  rw [count_succ, count_succ]
  by_cases hp : (c + 1).Prime
  · rw [if_pos hp] at hge ⊢
    by_cases hz : 0 ∉ Nat.digits b (c + 1)
    · rw [if_pos hz] at hge; omega
    · rw [if_neg hz] at hge ⊢
      exact ⟨hp, not_not.mp hz, by omega⟩
  · rw [if_neg hp] at hge
    split_ifs at hge <;> omega

end Zf324154

theorem OMA.solution : type_of% @OMA.S_oeis_a324154_c2.main :=
  fun b hb hex => Zf324154.key b hb hex
