import OMAStatements.S_arxiv_2308_06563_c2
import Mathlib

namespace WG01A

theorem sorted (a b c : ℕ) (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (ha : a ∣ a + b + c) (hb : b ∣ a + b + c) :
    a + b + c ≤ 6 := by
  have ha' : a ∣ b + c := by
    have : a ∣ a + b + c - a := Nat.dvd_sub ha (dvd_refl a)
    have e : a + b + c - a = b + c := by omega
    rwa [e] at this
  obtain ⟨k, hk⟩ := ha'
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have hk2 : k ≤ 2 := by
    by_contra h
    push_neg at h
    have : a * 3 ≤ a * k := Nat.mul_le_mul_left a h
    omega
  interval_cases k
  · -- b + c = a
    have hb' : b ∣ 2 * c := by
      have e : a + b + c = b * 2 + 2 * c := by omega
      rw [e] at hb
      exact (Nat.dvd_add_right (dvd_mul_right b 2)).mp hb
    obtain ⟨m, hm⟩ := hb'
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · exact h
    have hm2 : m ≤ 2 := by
      by_contra h
      push_neg at h
      have : b * 3 ≤ b * m := Nat.mul_le_mul_left b h
      omega
    interval_cases m
    · have hb2 : b = 2 * c := by omega
      have ha2 : a = 3 * c := by omega
      subst hb2; subst ha2
      have : Nat.gcd (3 * c) (Nat.gcd (2 * c) c) = c := by
        rw [Nat.gcd_comm (2 * c) c, Nat.gcd_eq_left (dvd_mul_left c 2)]
        exact Nat.gcd_eq_right (dvd_mul_left c 3)
      omega
    · have hb2 : b = c := by omega
      have ha2 : a = 2 * c := by omega
      subst hb2; subst ha2
      have : Nat.gcd (2 * b) (Nat.gcd b b) = b := by
        rw [Nat.gcd_self]
        exact Nat.gcd_mul_left_left 2 b
      omega
  · have e1 : b = a := by omega
    have e2 : c = a := by omega
    subst e1; subst e2
    rw [Nat.gcd_self, Nat.gcd_self] at hg
    omega

def C (a b c : ℕ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.gcd a (Nat.gcd b c) = 1 ∧
  a ∣ a + b + c ∧ b ∣ a + b + c ∧ c ∣ a + b + c

theorem swapBC {a b c : ℕ} (h : C a b c) : C a c b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : a + c + b = a + b + c := by ring
  refine ⟨h1, h3, h2, ?_, ?_, ?_, ?_⟩
  · rw [Nat.gcd_comm c b]; exact h4
  all_goals rw [e]; assumption

theorem swapAB {a b c : ℕ} (h : C a b c) : C b a c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e : b + a + c = a + b + c := by ring
  refine ⟨h2, h1, h3, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.gcd_assoc, Nat.gcd_comm b a, Nat.gcd_assoc]; exact h4
  all_goals rw [e]; assumption

theorem sortedC {a b c : ℕ} (h : C a b c) (hcb : c ≤ b) (hba : b ≤ a) : a + b + c ≤ 6 := by
  obtain ⟨_, _, h3, h4, h5, h6, _⟩ := h
  exact sorted a b c h3 hcb hba h4 h5 h6

theorem gen {a b c : ℕ} (h : C a b c) : a + b + c ≤ 6 := by
  rcases le_total c b with h1 | h1 <;> rcases le_total b a with h2 | h2 <;>
    rcases le_total c a with h3 | h3
  all_goals first
    | exact sortedC h (by omega) (by omega)
    | exact (by have := sortedC (swapBC h) (by omega) (by omega); omega)
    | exact (by have := sortedC (swapAB h) (by omega) (by omega); omega)
    | exact (by have := sortedC (swapBC (swapAB h)) (by omega) (by omega); omega)
    | exact (by have := sortedC (swapAB (swapBC h)) (by omega) (by omega); omega)
    | exact (by have := sortedC (swapBC (swapAB (swapBC h))) (by omega) (by omega); omega)

end WG01A

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_06563_c2.main := by
  refine ⟨?_, ?_⟩
  · intro a b c ha hb hc hg hda hdb hdc
    exact WG01A.gen ⟨ha, hb, hc, hg, hda, hdb, hdc⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
