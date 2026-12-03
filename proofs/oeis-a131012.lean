import OMAStatements.S_oeis_a131012
import Mathlib

namespace OMA.W225

open OMA.S_oeis_a131012

lemma upperB (b : ℕ) (hb : 10 ≤ b) : ∀ (k : ℕ) (l : List ℕ), l.length = k + 1 →
    (∀ x ∈ l, x < 10) → Nat.ofDigits b l < 10 * b ^ k := by
  intro k
  induction k with
  | zero =>
    intro l hl hx
    match l, hl with
    | [d], _ =>
      have := hx d (by simp)
      simp [Nat.ofDigits]; omega
  | succ k ih =>
    intro l hl hx
    match l, hl with
    | d :: ds, hl =>
      have hds : ds.length = k + 1 := by simpa using hl
      have h1 := ih ds hds (fun x hxm => hx x (List.mem_cons_of_mem _ hxm))
      have hd := hx d (by simp)
      rw [Nat.ofDigits_cons, pow_succ]
      have : b * Nat.ofDigits b ds + b ≤ b * (10 * b ^ k) := by
        have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h1)
        rw [Nat.mul_succ] at this; exact this
      nlinarith

lemma digits_lt10 (m : ℕ) : ∀ x ∈ Nat.digits 10 m, x < 10 :=
  fun x hx => Nat.digits_lt_base (by norm_num) hx

lemma lowerB (m R g : ℕ) (hm : 2 ≤ m) (h : 10 ^ g ≤ R) : m ^ g ≤ readDecimal m R := by
  unfold readDecimal
  have hR : R ≠ 0 := by
    intro h0; rw [h0] at h; have : 0 < 10 ^ g := by positivity
    omega
  have hlen : g < (Nat.digits 10 R).length := by
    by_contra hc
    have h1 := Nat.lt_base_pow_length_digits (b := 10) (m := R) (by norm_num)
    have h2 : 10 ^ (Nat.digits 10 R).length ≤ 10 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨c, rfl⟩ : ∃ c, m = c + 2 := ⟨m - 2, by omega⟩
  have hne : Nat.digits 10 R ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hR
  have key := Nat.pow_length_le_mul_ofDigits (b := c) hne (Nat.getLast_digit_ne_zero 10 hR)
  have h3 : (c + 2) ^ (g + 1) ≤ (c + 2) ^ (Nat.digits 10 R).length :=
    Nat.pow_le_pow_right (by omega) hlen
  rw [pow_succ] at h3
  have h4 : (c + 2) ^ g * (c + 2) ≤ (c + 2) * Nat.ofDigits (c + 2) (Nat.digits 10 R) := le_trans h3 key
  rw [mul_comm] at h4
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

lemma stepL (n : ℕ) : descendingLeft (n + 1) = readDecimal (descendingLeft n) (n + 11) := rfl
lemma stepR (n : ℕ) : descendingRight (n + 1) = readDecimal (n + 11) (descendingRight n) := rfl

lemma L_ge (n : ℕ) : 10 ≤ descendingLeft n := by
  induction n with
  | zero => simp [descendingLeft]
  | succ n ih =>
    rw [stepL]
    have := lowerB (descendingLeft n) (n + 11) 1 (by omega) (by omega)
    rw [pow_one] at this; exact le_trans ih this

lemma lenD (m : ℕ) (hm : m ≠ 0) :
    10 ^ (Nat.digits 10 m).length ≤ 10 * m ∧ m < 10 ^ (Nat.digits 10 m).length :=
  ⟨Nat.base_pow_length_digits_le' 8 m hm, Nat.lt_base_pow_length_digits (by norm_num)⟩

lemma L_upper (b m e : ℕ) (hb : 10 ≤ b) (hm : m ≠ 0) (he : (Nat.digits 10 m).length = e + 1) :
    readDecimal b m < 10 * b ^ e :=
  upperB b hb e _ he (digits_lt10 m)

lemma base14 : descendingLeft 14 ≤ 10 ^ 4 ∧ 10 ^ 9 ≤ descendingRight 14 := by
  constructor
  · norm_num [descendingLeft, readDecimal, Nat.ofDigits]
  · norm_num [descendingRight, readDecimal, Nat.ofDigits]

lemma phase1 : ∀ t, t ≤ 75 →
    descendingLeft (14 + t) ≤ 10 ^ (4 + t) ∧ 10 ^ (9 + 2 * t) ≤ descendingRight (14 + t) := by
  intro t
  induction t with
  | zero => intro _; simpa using base14
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hm : (Nat.digits 10 (14 + t + 11)).length = 1 + 1 := by
      obtain ⟨a, b⟩ := lenD (14 + t + 11) (by omega)
      have hlo : 2 ≤ (Nat.digits 10 (14 + t + 11)).length := by
        by_contra hc
        have : 10 ^ (Nat.digits 10 (14 + t + 11)).length ≤ 10 ^ 1 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hhi : (Nat.digits 10 (14 + t + 11)).length ≤ 2 := by
        by_contra hc
        have : 10 ^ 3 ≤ 10 ^ (Nat.digits 10 (14 + t + 11)).length :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    constructor
    · rw [show 14 + (t + 1) = (14 + t) + 1 by ring, stepL]
      have := L_upper (descendingLeft (14 + t)) (14 + t + 11) 1 (L_ge _) (by omega) hm
      rw [pow_one] at this
      have h3 : 10 ^ (4 + (t + 1)) = 10 * 10 ^ (4 + t) := by ring
      rw [h3]
      have h4 := Nat.mul_le_mul_left 10 h1
      omega
    · rw [show 14 + (t + 1) = (14 + t) + 1 by ring, stepR]
      have h3 := lowerB (14 + t + 11) (descendingRight (14 + t)) (9 + 2 * t) (by omega) h2
      have h4 : 20 ^ (9 + 2 * t) ≤ (14 + t + 11) ^ (9 + 2 * t) := Nat.pow_le_pow_left (by omega) _
      have h5 : 10 ^ (9 + 2 * (t + 1)) ≤ 20 ^ (9 + 2 * t) := by
        have e1 : (20 : ℕ) ^ (9 + 2 * t) = 2 ^ (9 + 2 * t) * 10 ^ (9 + 2 * t) := by
          rw [← mul_pow]; norm_num
        have e2 : (10 : ℕ) ^ (9 + 2 * (t + 1)) = 100 * 10 ^ (9 + 2 * t) := by ring
        have e3 : 100 ≤ 2 ^ (9 + 2 * t) := by
          have : 2 ^ 9 ≤ 2 ^ (9 + 2 * t) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        rw [e1, e2]
        exact Nat.mul_le_mul_right _ e3
      omega

lemma phase2 : ∀ s, ∃ g, 10 * descendingLeft (89 + s) ≤ 10 ^ g ∧ 10 ^ g ≤ descendingRight (89 + s) := by
  intro s
  induction s with
  | zero =>
    obtain ⟨h1, h2⟩ := phase1 75 le_rfl
    refine ⟨80, ?_, ?_⟩
    · have : 10 * descendingLeft 89 ≤ 10 * 10 ^ 79 := Nat.mul_le_mul_left 10 h1
      simpa using this
    · have : 10 ^ 80 ≤ 10 ^ 159 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      simpa using le_trans this h2
  | succ s ih =>
    obtain ⟨g, h1, h2⟩ := ih
    set m := 89 + s + 11 with hmdef
    obtain ⟨ha, hb⟩ := lenD m (by omega)
    set D := (Nat.digits 10 m).length with hD
    have hD3 : 3 ≤ D := by
      by_contra hc
      have : 10 ^ D ≤ 10 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨e, he⟩ : ∃ e, D = e + 1 := ⟨D - 1, by omega⟩
    have he2 : 2 ≤ e := by omega
    have h10e : 10 ^ e ≤ m := by
      rw [he, pow_succ] at ha
      omega
    set L := descendingLeft (89 + s)
    set R := descendingRight (89 + s)
    have hL : 10 ≤ L := L_ge _
    refine ⟨e * g, ?_, ?_⟩
    · rw [show 89 + (s + 1) = (89 + s) + 1 by ring, stepL]
      have hup := L_upper L m e hL (by omega) he
      -- 10 * L' < 100 * L^e and 100 * L^e ≤ 10^(e*g)
      have hpow : (10 * L) ^ e ≤ (10 ^ g) ^ e := Nat.pow_le_pow_left h1 e
      rw [mul_pow, ← pow_mul] at hpow
      have h100 : 100 ≤ 10 ^ e := by
        have : 10 ^ 2 ≤ 10 ^ e := Nat.pow_le_pow_right (by norm_num) he2
        simpa using this
      have hk : 100 * (100 * L ^ e) ≤ 100 * 10 ^ (g * e) := by
        calc 100 * (100 * L ^ e) ≤ 10 ^ e * (100 * L ^ e) := Nat.mul_le_mul_right _ h100
          _ = 100 * (10 ^ e * L ^ e) := by ring
          _ ≤ 100 * 10 ^ (g * e) := Nat.mul_le_mul_left _ hpow
      have hk2 : 100 * L ^ e ≤ 10 ^ (e * g) := by
        rw [mul_comm e g]; omega
      have : 10 * readDecimal L m < 100 * L ^ e := by omega
      show 10 * readDecimal L m ≤ 10 ^ (e * g)
      omega
    · rw [show 89 + (s + 1) = (89 + s) + 1 by ring, stepR]
      have h3 := lowerB m R g (by omega) h2
      have h4 : (10 ^ e) ^ g ≤ m ^ g := Nat.pow_le_pow_left h10e g
      rw [← pow_mul] at h4
      exact le_trans h4 h3

theorem aux : ¬ (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 ≤ (descendingLeft n : ℤ) - descendingRight n) := by
  rintro ⟨N, hN⟩
  obtain ⟨g, h1, h2⟩ := phase2 N
  have hL := L_ge (89 + N)
  have := hN (89 + N) (by omega)
  omega

end OMA.W225

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131012.main) := OMA.W225.aux
