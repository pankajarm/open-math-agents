import OMAStatements.S_mse_698138_c2
import Mathlib

namespace W5tw
open OMA.S_mse_698138_c2

lemma split (m : ℕ) (hm : 2 ≤ m) (hp : ¬ m.Prime) : ∃ u v, 1 < u ∧ 1 < v ∧ u * v = m := by
  obtain ⟨u, v, hu, hv, huv⟩ := (Nat.not_prime_iff_exists_mul_eq hm).1 hp
  refine ⟨u, v, ?_, ?_, huv⟩
  · rcases Nat.lt_or_ge 1 u with h | h
    · exact h
    · interval_cases u <;> omega
  · rcases Nat.lt_or_ge 1 v with h | h
    · exact h
    · interval_cases v <;> omega

lemma res (u v : ℕ) (r : ℕ) (h : (u * v) % 6 = r) (hr : r = 1 ∨ r = 5) :
    (u % 6 = 1 ∧ v % 6 = 1 ∨ u % 6 = 5 ∧ v % 6 = 5) ∧ r = 1 ∨
    (u % 6 = 1 ∧ v % 6 = 5 ∨ u % 6 = 5 ∧ v % 6 = 1) ∧ r = 5 := by
  rw [Nat.mul_mod] at h
  have h1 : u % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h2 : v % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hu : u % 6 <;> interval_cases hv : v % 6 <;> omega

lemma crit (k : ℕ) (hk : 0 < k) : (Nat.Prime (6*k - 1) ∧ Nat.Prime (6*k + 1)) ↔ ¬ excluded k := by
  constructor
  · rintro ⟨h1, h2⟩ ⟨a, b, ha, hb, h | h | h | h⟩
    · apply Nat.not_prime_mul (a := 6*a+1) (b := 6*b+1) (by omega) (by omega)
      convert h2 using 1; subst h; ring
    · apply Nat.not_prime_mul (a := 6*a-1) (b := 6*b-1) (by omega) (by omega)
      convert h2 using 1
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have e1 : 6 * (a' + 1) - 1 = 6 * a' + 5 := by omega
      have e2 : 6 * (b' + 1) - 1 = 6 * b' + 5 := by omega
      rw [e1, e2]; ring_nf at h ⊢; omega
    · apply Nat.not_prime_mul (a := 6*a-1) (b := 6*b+1) (by omega) (by omega)
      convert h1 using 1
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have e1 : 6 * (a' + 1) - 1 = 6 * a' + 5 := by omega
      rw [e1]; ring_nf at h ⊢; omega
    · apply Nat.not_prime_mul (a := 6*a+1) (b := 6*b-1) (by omega) (by omega)
      convert h1 using 1
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have e2 : 6 * (b' + 1) - 1 = 6 * b' + 5 := by omega
      rw [e2]; ring_nf at h ⊢; omega
  · intro hne
    by_contra hc
    apply hne
    rcases not_and_or.1 hc with h | h
    · obtain ⟨u, v, hu, hv, huv⟩ := split _ (by omega) h
      rcases res u v 5 (by rw [huv]; omega) (by norm_num) with ⟨_, h5⟩ | ⟨hh, -⟩
      · omega
      rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨u / 6, v / 6 + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have eu : u = 6 * (u/6) + 1 := by omega
        have ev : v = 6 * (v/6) + 5 := by omega
        rw [eu, ev] at huv; ring_nf at huv ⊢; omega
      · refine ⟨v / 6, u / 6 + 1, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have eu : u = 6 * (u/6) + 5 := by omega
        have ev : v = 6 * (v/6) + 1 := by omega
        rw [eu, ev] at huv; ring_nf at huv ⊢; omega
    · obtain ⟨u, v, hu, hv, huv⟩ := split _ (by omega) h
      rcases res u v 1 (by rw [huv]; omega) (by norm_num) with ⟨hh, -⟩ | ⟨_, h5⟩
      · rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨u / 6, v / 6, by omega, by omega, Or.inl ?_⟩
          have eu : u = 6 * (u/6) + 1 := by omega
          have ev : v = 6 * (v/6) + 1 := by omega
          rw [eu, ev] at huv; ring_nf at huv ⊢; omega
        · refine ⟨u / 6 + 1, v / 6 + 1, by omega, by omega, Or.inr (Or.inl ?_)⟩
          have eu : u = 6 * (u/6) + 5 := by omega
          have ev : v = 6 * (v/6) + 5 := by omega
          rw [eu, ev] at huv; ring_nf at huv ⊢; omega
      · omega

lemma twin_form (p : ℕ) (hp : p.Prime) (hq : (p + 2).Prime) (h5 : 5 ≤ p) : p % 6 = 5 := by
  have h2 : p % 2 = 1 := by
    by_contra hc
    rcases hp.eq_one_or_self_of_dvd 2 (by omega) with h | h <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro hc
    rcases hp.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega
  have h3' : p % 3 ≠ 1 := by
    intro hc
    rcases hq.eq_one_or_self_of_dvd 3 (by omega) with h | h <;> omega
  omega

end W5tw

open OMA.S_mse_698138_c2 W5tw in
theorem OMA.solution : type_of% @OMA.S_mse_698138_c2.main := by
  refine ⟨crit, ?_, ?_⟩
  · have hinj : Set.InjOn (fun k : ℕ => 6 * k - 1) {k : ℕ | 0 < k ∧ ¬ excluded k} := by
      intro a ha b hb h; simp only at h; have := ha.1; have := hb.1; omega
    constructor
    · intro hS
      have hsub : {p : ℕ | p.Prime ∧ (p + 2).Prime} \ {2, 3} ⊆
          (fun k : ℕ => 6 * k - 1) '' {k : ℕ | 0 < k ∧ ¬ excluded k} := by
        rintro p ⟨⟨hp, hq⟩, hn⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
        have h5 : 5 ≤ p := by
          have := hp.two_le
          rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with h | h | h | h
          · exact absurd h hn.1
          · exact absurd h hn.2
          · subst h; norm_num at hp
          · exact h
        have h6 := twin_form p hp hq h5
        refine ⟨(p + 1) / 6, ⟨by omega, ?_⟩, by simp only; omega⟩
        rw [← crit _ (by omega)]
        have e1 : 6 * ((p + 1) / 6) - 1 = p := by omega
        have e2 : 6 * ((p + 1) / 6) + 1 = p + 2 := by omega
        rw [e1, e2]; exact ⟨hp, hq⟩
      exact Set.Infinite.of_image _ ((hS.sdiff (Set.toFinite _)).mono hsub)
    · intro hK
      refine ((Set.infinite_image_iff hinj).2 hK).mono ?_
      rintro _ ⟨k, ⟨hk, hne⟩, rfl⟩
      have := (crit k hk).2 hne
      refine ⟨this.1, ?_⟩
      have e : 6 * k - 1 + 2 = 6 * k + 1 := by omega
      simp only; rw [e]; exact this.2
  · intro p hp h5 k hd hlt
    have hk : 0 < k := by omega
    by_contra hne
    obtain ⟨h1, h2⟩ := (crit k hk).2 hne
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · rcases h1.eq_one_or_self_of_dvd p h with h | h <;> omega
    · rcases h2.eq_one_or_self_of_dvd p h with h | h <;> omega
