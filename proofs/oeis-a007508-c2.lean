import OMAStatements.S_oeis_a007508_c2
import Mathlib

namespace PfA007508
open OMA.S_oeis_a007508_c2

lemma pi_succ (n : ℕ) : (Nat.primeCounting (n+1) : ℤ)
    = Nat.primeCounting n + if (n+1).Prime then 1 else 0 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ]; push_cast; rfl

lemma card_succ (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    (((Finset.Icc 1 (x+1)).filter P).card : ℤ) = ((Finset.Icc 1 x).filter P).card
      + if P (x+1) then 1 else 0 := by
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; rfl
  · simp

lemma gen (g x : ℕ) (hx : 1 ≤ x) :
      (pairsUpTo g x : ℤ) = qcc g x
        - ((x : ℤ) - Nat.primeCounting x - Nat.primeCounting (x + g)
            + (Nat.primeCounting (g + 1) - 1)) := by
  induction x, hx using Nat.le_induction with
  | base =>
    have h1 : pairsUpTo g 1 = 0 := by
      simp [pairsUpTo, Finset.filter_singleton, Nat.not_prime_one]
    have h2 : qcc g 1 = 0 := by
      simp [qcc, Finset.filter_singleton, Composite]
    have h3 : Nat.primeCounting 1 = 0 := by decide
    rw [h1, h2, h3, add_comm 1 g]; push_cast; ring
  | succ x hx ih =>
    unfold pairsUpTo qcc at *
    rw [card_succ, card_succ, pi_succ, show x+1+g = (x+g)+1 by ring, pi_succ, ih]
    have e1 : Composite (x+1) ↔ ¬ (x+1).Prime := by unfold Composite; constructor <;> intro h; exact h.2; exact ⟨by omega, h⟩
    have e2 : Composite (x+g+1) ↔ ¬ (x+g+1).Prime := by unfold Composite; constructor <;> intro h; exact h.2; exact ⟨by omega, h⟩
    simp only [e1, e2]
    by_cases h1 : (x+1).Prime <;> by_cases h2 : (x+g+1).Prime <;> simp [h1, h2] <;> ring

lemma below (g x : ℕ) : pairsBelow g x ≤ pairsUpTo g x := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at *
  exact ⟨⟨hp.2.1.one_lt.le, hp.1.le⟩, hp.2⟩

lemma a_eq (n : ℕ) (hn : 1 ≤ n) : a n = pairsUpTo 2 (10^n) := by
  unfold a pairsUpTo
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h2.one_lt.le, h1.le⟩, h2, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
    have h10 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have h9 : (10 ^ m) % 9 = 1 := by simp [Nat.pow_mod]
    have hp2 : p % 2 = 1 := by
      rcases h3.eq_two_or_odd with h | h
      · subst h; norm_num at h4
      · exact h
    have hk : p + 1 ≠ 10 ^ (m+1) := by
      intro h
      have h3' : 3 ∣ p := by rw [pow_succ] at h; omega
      have : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three h3).1 h3').symm
      rw [pow_succ] at h; omega
    rw [pow_succ] at *
    exact ⟨by omega, h3, h4, by omega⟩

end PfA007508

theorem OMA.solution : type_of% @OMA.S_oeis_a007508_c2.main := by
  refine ⟨fun n hn => ?_, fun g x _ hx => PfA007508.gen g x hx, fun g x _ hg hx => ?_, by decide +kernel, by decide +kernel⟩
  · have h := PfA007508.gen 2 (10^n) (Nat.one_le_pow _ _ (by norm_num))
    have h3 : Nat.primeCounting (2+1) = 2 := by decide
    rw [PfA007508.a_eq n hn, h, h3]; push_cast; ring
  · have h := PfA007508.gen g x hx
    have h5 : Nat.primeCounting 5 ≤ Nat.primeCounting (g+1) := Nat.monotone_primeCounting (by omega)
    have h5' : Nat.primeCounting 5 = 3 := by decide
    have hb := PfA007508.below g x
    constructor <;> intro hc <;> omega
