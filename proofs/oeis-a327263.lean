import OMAStatements.S_oeis_a327263
import Mathlib

namespace OMA.W261

open OMA.S_oeis_a327263

lemma U_ee (c d : ℕ) : U 3 (2*c) (2*d) = 6*c*d := by
  unfold U offset
  have h1 : 2*c/2 = c := by omega
  have h2 : 2*d/2 = d := by omega
  have h3 : 2*c%2 = 0 := by omega
  have h4 : 2*d%2 = 0 := by omega
  simp [h1, h2, h3, h4]

lemma U_eo (c d : ℕ) : U 3 (2*c) (2*d+1) = 6*c*d + 2*c := by
  unfold U offset
  have h1 : 2*c/2 = c := by omega
  have h2 : (2*d+1)/2 = d := by omega
  have h3 : 2*c%2 = 0 := by omega
  have h4 : (2*d+1)%2 = 1 := by omega
  simp [h1, h2, h3, h4]

lemma U_oe (c d : ℕ) : U 3 (2*c+1) (2*d) = 6*c*d + 2*d := by
  unfold U offset
  have h1 : (2*c+1)/2 = c := by omega
  have h2 : 2*d/2 = d := by omega
  have h3 : (2*c+1)%2 = 1 := by omega
  have h4 : 2*d%2 = 0 := by omega
  simp [h1, h2, h3, h4]

lemma U_oo (c d : ℕ) : U 3 (2*c+1) (2*d+1) = 6*c*d + 2*c + 2*d + 1 := by
  unfold U offset
  have h1 : (2*c+1)/2 = c := by omega
  have h2 : (2*d+1)/2 = d := by omega
  have h3 : (2*c+1)%2 = 1 := by omega
  have h4 : (2*d+1)%2 = 1 := by omega
  simp [h1, h2, h3, h4] <;> ring

lemma semi_even {x p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hx : x = p*q) (he : x % 2 = 0) :
    ∃ r, r.Prime ∧ x = 2 * r := by
  have h2 : 2 ∣ p * q := by omega
  rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h
    exact ⟨q, hq, by rw [hx, ← this]⟩
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h
    exact ⟨p, hp, by rw [hx, ← this, mul_comm]⟩

lemma key (r c d : ℕ) (hr : r.Prime) (h : r = c * (3*d+1)) (hd : 1 ≤ d) : c = 1 := by
  have hdv : c ∣ r := ⟨3*d+1, h⟩
  rcases (Nat.dvd_prime hr).1 hdv with h1 | h1
  · exact h1
  · exfalso
    have hr2 := hr.two_le
    subst h1
    have : c * 1 < c * (3*d+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

theorem aux : ∀ x : ℕ, 2 < x → x % 2 = 0 →
  (Row 3 x ↔ x % 6 = 4 ∧ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ x = p*q) := by
  intro x hx he
  constructor
  · rintro ⟨-, hno⟩
    have h6 : x % 6 = 4 := by
      by_contra hne
      have : x % 6 = 0 ∨ x % 6 = 2 := by omega
      rcases this with h | h
      · apply hno
        refine ⟨2*1, 2*(x/6), by norm_num, by omega, ?_⟩
        rw [U_ee]; omega
      · apply hno
        refine ⟨2*1, 2*((x-2)/6)+1, by norm_num, by omega, ?_⟩
        rw [U_eo]; omega
    refine ⟨h6, 2, x/2, Nat.prime_two, ?_, by omega⟩
    by_contra hnp
    have hy2 : 2 ≤ x/2 := by omega
    obtain ⟨m, ⟨n, hmn⟩, hm2, hmlt⟩ := (Nat.not_prime_iff_exists_dvd_lt hy2).1 hnp
    have hn2 : 2 ≤ n := by
      by_contra hn
      interval_cases n <;> omega
    have hy3 : (x/2) % 3 = 2 := by omega
    have hmod : (m % 3 = 1 ∧ n % 3 = 2) ∨ (m % 3 = 2 ∧ n % 3 = 1) := by
      have : (m*n) % 3 = 2 := by rw [← hmn]; exact hy3
      rw [Nat.mul_mod] at this
      have hm3 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hn3 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
      interval_cases (m % 3) <;> interval_cases (n % 3) <;> simp_all
    apply hno
    rcases hmod with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hx2 : x = 2*(m*n) := by omega
      obtain ⟨k, hk⟩ : ∃ k, m = 3*k+1 := ⟨m/3, by omega⟩
      subst hk
      refine ⟨2*n, 2*k+1, by omega, by omega, ?_⟩
      rw [U_eo, hx2]
      ring
    · have hx2 : x = 2*(m*n) := by omega
      obtain ⟨k, hk⟩ : ∃ k, n = 3*k+1 := ⟨n/3, by omega⟩
      subst hk
      refine ⟨2*m, 2*k+1, by omega, by omega, ?_⟩
      rw [U_eo, hx2]
      ring
  · rintro ⟨h6, p, q, hp, hq, hx2⟩
    obtain ⟨r, hr, hxr⟩ := semi_even hp hq hx2 he
    refine ⟨by omega, ?_⟩
    rintro ⟨a, b, ha, hb, hU⟩
    obtain ⟨c, rfl | rfl⟩ := Nat.even_or_odd' a <;>
      obtain ⟨d, rfl | rfl⟩ := Nat.even_or_odd' b
    · rw [U_ee] at hU
      have : x = 6*(c*d) := by rw [← hU]; ring
      omega
    · rw [U_eo] at hU
      have h1 : r = c * (3*d+1) := by
        have : 2 * r = 2 * (c * (3*d+1)) := by rw [← hxr, ← hU]; ring
        omega
      have := key r c d hr h1 (by omega)
      subst this
      omega
    · rw [U_oe] at hU
      have h1 : r = d * (3*c+1) := by
        have : 2 * r = 2 * (d * (3*c+1)) := by rw [← hxr, ← hU]; ring
        omega
      have := key r d c hr h1 (by omega)
      subst this
      omega
    · rw [U_oo] at hU
      have : x = 2*(3*(c*d)) + 2*c + 2*d + 1 := by rw [← hU]; ring
      omega

end OMA.W261

theorem OMA.solution : type_of% @OMA.S_oeis_a327263.main := OMA.W261.aux
