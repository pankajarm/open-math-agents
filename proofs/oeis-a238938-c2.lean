import OMAStatements.S_oeis_a238938_c2
import Mathlib

namespace L6A238938

/-- The exponents at most 127 whose power of two has no digit 0 (A007377). -/
def goodExp : Finset ℕ :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 18, 19, 24, 25, 27, 28, 31, 32, 33, 34, 35, 36,
   37, 39, 49, 51, 67, 72, 76, 77, 81, 86}

/-- The 36 terms of the b-file of A238938. -/
def terms : Finset ℕ :=
  {1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 8192, 16384, 32768, 65536, 262144, 524288,
   16777216, 33554432, 134217728, 268435456, 2147483648, 4294967296, 8589934592,
   17179869184, 34359738368, 68719476736, 137438953472, 549755813888, 562949953421312,
   2251799813685248, 147573952589676412928, 4722366482869645213696,
   75557863725914323419136, 151115727451828646838272, 2417851639229258349412352,
   77371252455336267181195264}

/-- The residues mod 100 ruled out by the last three decimal digits. -/
def badRes : Finset ℕ := {2, 3, 4, 5, 6, 10, 11, 12, 17, 22, 23, 42, 43, 62, 63, 79, 82, 83, 88}

set_option maxRecDepth 20000 in
private lemma classify : ∀ e ∈ Finset.range 128, ((0 ∉ Nat.digits 10 (2 ^ e)) ↔ e ∈ goodExp) := by
  decide +kernel

set_option maxRecDepth 20000 in
private lemma pow_mem : ∀ e ∈ goodExp, (2 : ℕ) ^ e ∈ terms := by decide +kernel

set_option maxRecDepth 20000 in
private lemma mem_terms : ∀ m ∈ terms, ∃ e ∈ goodExp, m = 2 ^ e := by decide +kernel

private lemma good_le : ∀ e ∈ goodExp, e ≤ 127 := by decide

private lemma part1 :
    {m : ℕ | (∃ e : ℕ, e ≤ 127 ∧ m = 2 ^ e) ∧ 0 ∉ Nat.digits 10 m} = (terms : Set ℕ) := by
  ext m
  rw [Set.mem_setOf_eq, Finset.mem_coe]
  constructor
  · rintro ⟨⟨e, hle, rfl⟩, hz⟩
    exact pow_mem e ((classify e (Finset.mem_range.2 (by omega))).mp hz)
  · intro hm
    obtain ⟨e, he, rfl⟩ := mem_terms m hm
    exact ⟨⟨e, good_le e he, rfl⟩, fun hz =>
      ((classify e (Finset.mem_range.2 (by have := good_le e he; omega))).mpr he) hz⟩

/-- 1000 divides 2^n (2^100 - 1) for n at least 3, so the last three digits have period 100. -/
private lemma per (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n + 100) % 1000 = 2 ^ n % 1000 := by
  have h8 : (8 : ℕ) ∣ 2 ^ n := by
    have h : (2 : ℕ) ^ 3 ∣ 2 ^ n := pow_dvd_pow 2 hn
    simpa using h
  have h125 : (125 : ℕ) ∣ 2 ^ 100 - 1 := by decide +kernel
  have c : Nat.Coprime 8 125 := by decide
  have key : (1000 : ℕ) ∣ 2 ^ n * (2 ^ 100 - 1) := by
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd c (h8.mul_right (2 ^ 100 - 1))
      (h125.mul_left (2 ^ n))
    simpa using h
  have h1 : (1 : ℕ) ≤ 2 ^ 100 := Nat.one_le_two_pow
  have hle : (2 : ℕ) ^ n ≤ 2 ^ n * 2 ^ 100 := Nat.le_mul_of_pos_right _ (by positivity)
  have e : 2 ^ (n + 100) = 2 ^ n * (2 ^ 100 - 1) + 2 ^ n := by
    rw [pow_add, Nat.mul_sub, mul_one]; omega
  obtain ⟨c2, hc2⟩ := key
  rw [e, hc2]
  omega

private lemma perk (k n : ℕ) (hn : 3 ≤ n) : 2 ^ (n + 100 * k) % 1000 = 2 ^ n % 1000 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h : n + 100 * (k + 1) = n + 100 * k + 100 := by ring
      rw [h, per _ (by omega), ih]

private lemma low (e : ℕ) (he : 10 ≤ e) : 2 ^ e % 1000 = 2 ^ (e % 100 + 100) % 1000 := by
  rcases lt_or_ge e 100 with h | h
  · rw [Nat.mod_eq_of_lt h, per e (by omega)]
  · have hd := Nat.div_add_mod e 100
    have hq : 1 ≤ e / 100 := (Nat.one_le_div_iff (by norm_num)).2 h
    have hre : e % 100 + 100 + 100 * (e / 100 - 1) = e := by omega
    calc 2 ^ e % 1000 = 2 ^ (e % 100 + 100 + 100 * (e / 100 - 1)) % 1000 := by rw [hre]
      _ = 2 ^ (e % 100 + 100) % 1000 := perk _ _ (by omega)

/-- A zero among the last three decimal digits is a zero digit of the number itself. -/
private lemma zero_of_low (m : ℕ) (hm : 1000 ≤ m)
    (h : m % 1000 % 10 = 0 ∨ m % 1000 / 10 % 10 = 0 ∨ m % 1000 / 100 % 10 = 0) :
    0 ∈ Nat.digits 10 m := by
  have d1 : Nat.digits 10 m = m % 10 :: Nat.digits 10 (m / 10) :=
    Nat.digits_def' (by norm_num) (by omega)
  have d2 : Nat.digits 10 (m / 10) = m / 10 % 10 :: Nat.digits 10 (m / 10 / 10) :=
    Nat.digits_def' (by norm_num) (by omega)
  have d3 : Nat.digits 10 (m / 10 / 10) = m / 10 / 10 % 10 :: Nat.digits 10 (m / 10 / 10 / 10) :=
    Nat.digits_def' (by norm_num) (by omega)
  rw [d1, d2, d3]
  simp only [List.mem_cons]
  rcases h with h | h | h
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))

set_option maxRecDepth 20000 in
private lemma badCheck : ∀ r ∈ badRes, 2 ^ (r + 100) % 1000 % 10 = 0 ∨
    2 ^ (r + 100) % 1000 / 10 % 10 = 0 ∨ 2 ^ (r + 100) % 1000 / 100 % 10 = 0 := by decide +kernel

private lemma part2 : ∀ e : ℕ, 10 ≤ e → e % 100 ∈ badRes → 0 ∈ Nat.digits 10 (2 ^ e) := by
  intro e he hr
  have hm : (1000 : ℕ) ≤ 2 ^ e :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) he)
  exact zero_of_low _ hm (by rw [low e he]; exact badCheck _ hr)

end L6A238938

theorem OMA.solution : type_of% @OMA.S_oeis_a238938_c2.main :=
  ⟨L6A238938.part1, L6A238938.part2⟩
