import OMAStatements.S_oeis_a085887_c2
import Mathlib

namespace A085887Proof
open OMA.S_oeis_a085887_c2

lemma tau_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ tau r := by
  unfold tau
  exact Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩

lemma tau_one : tau 1 = 1 := by simp [tau]

lemma two_le_tau {r : ℕ} (hr : 2 ≤ r) : 2 ≤ tau r := by
  unfold tau
  have h : ({1, r} : Finset ℕ) ⊆ r.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have := Finset.card_le_card h
  rwa [Finset.card_pair (by omega)] at this

lemma tau_eq_one {r : ℕ} (hr : 1 ≤ r) : tau r = 1 ↔ r = 1 := by
  constructor
  · intro h
    by_contra hne
    have := two_le_tau (r := r) (by omega)
    omega
  · rintro rfl; exact tau_one

lemma tau_prime {p : ℕ} (hp : p.Prime) : tau p = 2 := by
  unfold tau
  rw [Nat.Prime.divisors hp, Finset.card_pair hp.one_lt.ne]

lemma tau_eq_two {r : ℕ} (hr : 2 ≤ r) : tau r = 2 ↔ r.Prime := by
  refine ⟨fun h => ?_, tau_prime⟩
  by_contra hnp
  obtain ⟨d, hd, hd1, hdr⟩ := Nat.exists_dvd_of_not_prime hr hnp
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
  have hsub : ({1, d, r} : Finset ℕ) ⊆ r.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨hd, by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair hdr] at hc
  unfold tau at h
  omega

/-- The defining set. -/
def V (n : ℕ) : Set ℕ := {t : ℕ | ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ r + s = n ∧ t = tau r + tau s}

lemma a_eq (n : ℕ) : a n = sInf (V n) := rfl

lemma a_le {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (h : r + s = n) : a n ≤ tau r + tau s :=
  Nat.sInf_le ⟨r, s, hr, hs, h, rfl⟩

lemma a_mem {n : ℕ} (hn : 2 ≤ n) : ∃ r s : ℕ, 1 ≤ r ∧ 1 ≤ s ∧ r + s = n ∧ a n = tau r + tau s :=
  Nat.sInf_mem (s := V n) ⟨tau 1 + tau (n - 1), 1, n - 1, le_rfl, by omega, by omega, rfl⟩

lemma three_le {n : ℕ} (hn : 3 ≤ n) : 3 ≤ a n := by
  obtain ⟨r, s, hr, hs, h, e⟩ := a_mem (n := n) (by omega)
  rw [e]
  have h1 := tau_pos hr
  have h2 := tau_pos hs
  by_cases hr2 : 2 ≤ r
  · have := two_le_tau hr2; omega
  · have := two_le_tau (r := s) (by omega); omega

lemma a_eq_three {n : ℕ} (hn : 3 ≤ n) : a n = 3 ↔ (n - 1).Prime := by
  constructor
  · intro h3
    obtain ⟨r, s, hr, hs, h, e⟩ := a_mem (n := n) (by omega)
    have h1 := tau_pos hr
    have h2 := tau_pos hs
    by_cases hr2 : 2 ≤ r
    · have hr' := two_le_tau hr2
      by_cases hs2 : 2 ≤ s
      · have := two_le_tau hs2; omega
      · have hs1 : s = 1 := by omega
        subst hs1
        rw [tau_one] at e
        have : r = n - 1 := by omega
        subst this
        exact (tau_eq_two hr2).mp (by omega)
    · have hr1 : r = 1 := by omega
      subst hr1
      rw [tau_one] at e
      have : s = n - 1 := by omega
      subst this
      exact (tau_eq_two (by omega)).mp (by omega)
  · intro hp
    have := a_le (n := n) (r := 1) (s := n - 1) le_rfl (by omega) (by omega)
    rw [tau_one, tau_prime hp] at this
    have := three_le hn
    omega

lemma a_le_four {n : ℕ} (hn : 3 ≤ n) : a n ≤ 4 ↔
    ((n - 1).Prime ∨ tau (n - 1) = 3 ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) := by
  constructor
  · intro h4
    obtain ⟨r, s, hr, hs, h, e⟩ := a_mem (n := n) (by omega)
    have h1 := tau_pos hr
    have h2 := tau_pos hs
    by_cases hr2 : 2 ≤ r
    · have hr' := two_le_tau hr2
      by_cases hs2 : 2 ≤ s
      · have hs' := two_le_tau hs2
        right; right
        exact ⟨r, s, (tau_eq_two hr2).mp (by omega), (tau_eq_two hs2).mp (by omega), h⟩
      · have hs1 : s = 1 := by omega
        subst hs1
        rw [tau_one] at e
        have : r = n - 1 := by omega
        subst this
        by_cases h2' : tau (n - 1) = 2
        · exact Or.inl ((tau_eq_two hr2).mp h2')
        · right; left; omega
    · have hr1 : r = 1 := by omega
      subst hr1
      rw [tau_one] at e
      have : s = n - 1 := by omega
      subst this
      have hs' := two_le_tau (r := n - 1) (by omega)
      by_cases h2' : tau (n - 1) = 2
      · exact Or.inl ((tau_eq_two (by omega)).mp h2')
      · right; left; omega
  · rintro (hp | h3 | ⟨p, q, hp, hq, hpq⟩)
    · have := (a_eq_three hn).mpr hp; omega
    · have := a_le (n := n) (r := 1) (s := n - 1) le_rfl (by omega) (by omega)
      rw [tau_one, h3] at this
      exact this
    · have := a_le (n := n) hp.one_lt.le hq.one_lt.le hpq
      rw [tau_prime hp, tau_prime hq] at this
      exact this

lemma a_two : a 2 = 2 := by
  obtain ⟨r, s, hr, hs, h, e⟩ := a_mem (n := 2) le_rfl
  have hr1 : r = 1 := by omega
  have hs1 : s = 1 := by omega
  subst hr1 hs1
  rw [e, tau_one]

end A085887Proof

open A085887Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a085887_c2.main := by
  refine ⟨fun n hn => three_le hn, fun n hn => a_eq_three hn, fun n hn => a_le_four hn, a_two, ?_⟩
  exact (a_eq_three (n := 6) (by norm_num)).mpr (by norm_num)
