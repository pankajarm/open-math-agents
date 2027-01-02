import OMAStatements.S_oeis_a079291_c2
import Mathlib

/-! Part (i) is the proof on upstream main (shorter proof by @green87945, after PR #39118 by
@jacksundaynature and the first proof by @cclyles4), with the namespace renamed. The Pell identity
A(n)^2 - 2 P(n)^2 = (-1)^n from that proof gives the rest: from X^2 = 2Y + 1, a square Pell
number Y = P(m)^2 or Y + 1 = P(m)^2 makes X^2 equal to A(m)^2, or to A(m)^2 + 2, which is not a
square; and two positive squares never differ by 1. The closed formula is Binet's formula. -/

open OMA.S_oeis_a079291_c2

namespace A079291C2

theorem pell (n : ℕ) : ((A n : ℤ)) ^ 2 - 2 * ((P n : ℤ)) ^ 2 = (-1) ^ n := by
  let B i j := (↑(A i * A j) : ℤ) - 2 * ↑(P i * P j)
  have h n : B n n = (-1)^n ∧ B n (n+1) = B n n ∧ B (n+1) (n+1) = -B n n := by
    induction n with
    | zero => norm_num [B, A, P]
    | succ n ih =>
      simp [B, A, P, pow_succ] at *
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  have k := (h n).1
  simp only [B] at k
  push_cast at k
  linarith

theorem pell_even {n : ℕ} (hn : Even n) : A n ^ 2 = 2 * P n ^ 2 + 1 := by
  have := pell n
  rw [hn.neg_one_pow] at this
  have : ((A n ^ 2 : ℕ) : ℤ) = ((2 * P n ^ 2 + 1 : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast this

theorem pell_odd {n : ℕ} (hn : Odd n) : A n ^ 2 + 1 = 2 * P n ^ 2 := by
  have := pell n
  rw [hn.neg_one_pow] at this
  have : ((A n ^ 2 + 1 : ℕ) : ℤ) = ((2 * P n ^ 2 : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast this

theorem no_sq_add_two (x a : ℕ) : x ^ 2 ≠ a ^ 2 + 2 := by
  intro h
  rcases Nat.lt_or_ge a x with hx | hx
  · have : a + 1 ≤ x := hx
    have h2 : (a + 1) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left this 2
    have ha : a = 0 := by nlinarith
    subst ha
    have : x ≤ 1 := by nlinarith
    interval_cases x <;> simp_all
  · have : x ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hx 2
    omega

theorem no_sq_add_one (b a : ℕ) (ha : 0 < a) : b ^ 2 ≠ a ^ 2 + 1 := by
  intro h
  rcases Nat.lt_or_ge a b with hx | hx
  · have : a + 1 ≤ b := hx
    have h2 : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith
  · have : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hx 2
    omega

theorem sq_inj {x y : ℕ} (h : x ^ 2 = y ^ 2) : x = y := by
  exact (Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0)) h

theorem P_zero : P 0 = 0 := rfl
theorem P_one : P 1 = 1 := rfl

theorem P_pos : ∀ n, 0 < P (n + 1)
  | 0 => by simp [P]
  | n + 1 => by
    have := P_pos n
    show 0 < 2 * P (n + 1) + P n
    omega

/-- Forward direction with the exact form of Y. -/
theorem forward {X Y : ℕ} (hXY : X ^ 2 = 2 * Y + 1) {n : ℕ} (hX : X = A n) :
    (Even n → Y = P n ^ 2) ∧ (Odd n → Y + 1 = P n ^ 2) := by
  subst hX
  constructor
  · intro he
    have := pell_even he
    omega
  · intro ho
    have := pell_odd ho
    omega

end A079291C2

open A079291C2

theorem OMA.solution : type_of% @OMA.S_oeis_a079291_c2.main := by
  have hi : ∀ n : ℕ, 1 < n →
      (Even n → ∃ m, (A n ^ 2 - 1) / 2 = P m ^ 2) ∧ (Odd n → ∃ m, (A n ^ 2 + 1) / 2 = P m ^ 2) := by
    let B i j := (↑(A i * A j) : ℤ) - 2 * ↑(P i * P j)
    have h n : B n n = (-1)^n ∧ B n (n+1) = B n n ∧ B (n+1) (n+1) = -B n n := by
      induction n with
      | zero => norm_num [B, A, P]
      | succ n ih =>
        simp [B, A, P, pow_succ] at *
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    intro n _
    have k := (h n).1
    constructor <;> intro e <;> use n <;> rw [e.neg_one_pow] at k <;>
      simp only [B, pow_two] at * <;> omega
  -- the key equation of a triple
  have key : ∀ X Y : ℕ, X ^ 2 + Y ^ 2 = (Y + 1) ^ 2 → X ^ 2 = 2 * Y + 1 := by
    intro X Y h; nlinarith
  refine ⟨hi, ?_, ?_, ?_⟩
  · intro X Y hY h
    have hXY := key X Y h
    refine ⟨?_, ?_⟩
    · -- any common divisor divides X^2 - 2Y = 1
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd X Y ∣ X ^ 2 := Dvd.dvd.pow (Nat.gcd_dvd_left X Y) two_ne_zero
      have h2 : Nat.gcd X Y ∣ 2 * Y := Dvd.dvd.mul_left (Nat.gcd_dvd_right X Y) 2
      rw [hXY] at h1
      exact Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1)
    constructor
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · rcases Nat.even_or_odd m with he | ho
        · have hp := pell_even he
          refine ⟨m, ?_, sq_inj (by omega)⟩
          by_contra hlt
          interval_cases m
          · simp [P] at hm; omega
          · exact absurd he (by decide)
        · have hp := pell_odd ho
          exact absurd (show X ^ 2 = A m ^ 2 + 2 by omega) (no_sq_add_two _ _)
      · rcases Nat.even_or_odd m with he | ho
        · have hp := pell_even he
          exact absurd (show A m ^ 2 = X ^ 2 + 2 by omega) (no_sq_add_two _ _)
        · have hp := pell_odd ho
          refine ⟨m, ?_, sq_inj (by omega)⟩
          by_contra hlt
          interval_cases m
          · exact absurd ho (by decide)
          · simp [P] at hm; omega
    · rintro ⟨n, -, hn⟩
      have := forward hXY hn
      rcases Nat.even_or_odd n with he | ho
      · exact Or.inl ⟨n, this.1 he⟩
      · exact Or.inr ⟨n, this.2 ho⟩
  · intro n hn
    constructor
    · intro he
      have hp := pell_even he
      have hY : (A n ^ 2 - 1) / 2 = P n ^ 2 := by omega
      have hZ : (A n ^ 2 + 1) / 2 = P n ^ 2 + 1 := by omega
      refine ⟨hY, hZ, ?_⟩
      rintro ⟨m, hm⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have := P_pos k
      exact no_sq_add_one (P m) (P (k + 1)) this (by omega)
    · intro ho
      have hp := pell_odd ho
      have hY : (A n ^ 2 - 1) / 2 = P n ^ 2 - 1 := by omega
      have hZ : (A n ^ 2 + 1) / 2 = P n ^ 2 := by omega
      refine ⟨hY, hZ, ?_⟩
      rintro ⟨m, hm⟩
      -- Y = P n^2 - 1 = P m^2 with Y > 0 since n > 1
      have hY0 : 0 < P m ^ 2 := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
        have h1 := P_pos k
        have h2 : P (k + 2) = 2 * P (k + 1) + P k := rfl
        have : 2 ≤ P (k + 2) := by omega
        have : 4 ≤ P (k + 2) ^ 2 := by nlinarith
        omega
      have hm0 : 0 < P m := by
        rcases Nat.eq_zero_or_pos (P m) with h0 | h0
        · rw [h0] at hY0; simp at hY0
        · exact h0
      exact no_sq_add_one (P n) (P m) hm0 (by omega)
  · intro n
    set s : ℕ → ℝ := fun n => (1 - Real.sqrt 2) ^ n + (1 + Real.sqrt 2) ^ n with hs
    have hbinet : ∀ n, (A n : ℝ) = s n / 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        match n, ih with
        | 0, _ => simp [A, s]
        | 1, _ => simp [A, s]
        | k + 2, ih =>
          have e1 := ih (k + 1) (by omega)
          have e0 := ih k (by omega)
          simp only [A]
          push_cast
          rw [e1, e0]
          simp only [s, pow_succ]
          ring_nf
          rw [h2]
          ring
    have hAn := hbinet n
    refine ⟨hAn, ?_, ?_⟩
    · have hge : 1 ≤ A n ^ 2 := by
        rcases Nat.even_or_odd n with he | ho
        · have := pell_even he; omega
        · have := pell_odd ho; omega
      have hdiv : 2 ∣ A n ^ 2 - 1 := by
        rcases Nat.even_or_odd n with he | ho
        · have := pell_even he; omega
        · have := pell_odd ho; omega
      rw [Nat.cast_div hdiv (by norm_num), Nat.cast_sub hge]
      push_cast
      rw [hAn]
      ring
    · have hdiv : 2 ∣ A n ^ 2 + 1 := by
        rcases Nat.even_or_odd n with he | ho
        · have := pell_even he; omega
        · have := pell_odd ho; omega
      rw [Nat.cast_div hdiv (by norm_num)]
      push_cast
      rw [hAn]
      ring
