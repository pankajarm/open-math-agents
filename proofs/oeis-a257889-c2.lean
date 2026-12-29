import OMAStatements.S_oeis_a257889_c2
import Mathlib

namespace OMA.P_oeis_a257889_c2
open Finset

/-- The values a(0), ..., a(1536) modulo 5, packed as the digits of one number in base 65536. -/
def A : ℕ := 0x400030004000300040000000000030001000000000004000400030002000300040003000000000000000000020002000000000000000000000000000000000000000000000000000000000000000000040000000000020002000300030004000300000000000100030004000300010002000300010000000000020001000000000001000300040004000000000000000000000003000000000002000100010003000200000000000000000000000000000000000000000000000000010002000400000000000200030001000200020003000100000000000000000000000000000000000100020004000100000000000000000001000100000000000000000000000000000000000000020003000100020002000100010002000100030002000100040000000000000000000200040004000100010001000200000000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100030004000300010001000100040002000000000001000000000000000000000000000000000002000200020002000400010003000100020004000300040001000300030000000000010001000300040000000000000000000000000003000100010004000300020000000000000000000300010000000000040000000000000000000100040003000400030004000200000000000300030003000100010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100030001000100030004000000000000000000030003000100030001000200030003000100010003000000000002000400010004000400010002000100000000000200040003000400030003000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300010003000000000004000300010004000300040003000100040001000300030001000300030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400020004000300020001000200030003000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000300010004000300030000000000000000000000000000000000000000000000000000000000000000000000000000000400010001000000000000000000000000000000000000000300030000000000000000000300000000000200010001

/-- The i-th packed digit. -/
def x (i : ℕ) : ℕ := A / 65536 ^ i % 65536

/-- The n-th digit of the square of the packed number. -/
def c (n : ℕ) : ℕ := A * A / 65536 ^ n % 65536

theorem lt_pow (B : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < B) :
    ∀ N : ℕ, ∑ k ∈ range N, f k * B ^ k < B ^ N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : f N + 1 ≤ B := hf N
    have h2 : (f N + 1) * B ^ N ≤ B * B ^ N := Nat.mul_le_mul_right _ h1
    nlinarith

theorem digit (B : ℕ) (f : ℕ → ℕ) (hf : ∀ k, f k < B) :
    ∀ N n : ℕ, n < N → (∑ k ∈ range N, f k * B ^ k) / B ^ n % B = f n := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
  intro N
  induction N with
  | zero => intro n hn; omega
  | succ N ih =>
    intro n hn
    rw [sum_range_succ]
    rcases Nat.lt_or_ge n N with h | h
    · have e : f N * B ^ N = B ^ n * (B * (f N * B ^ (N - n - 1))) := by
        have hd : B ^ N = B ^ n * (B * B ^ (N - n - 1)) := by
          rw [← pow_succ', ← pow_add]
          congr 1
          omega
        rw [hd]
        ring
      rw [e, Nat.add_mul_div_left _ _ (pow_pos hB n), Nat.add_mul_mod_self_left]
      exact ih n h
    · have e : n = N := by omega
      subst e
      rw [Nat.add_mul_div_right _ _ (pow_pos hB n), Nat.div_eq_of_lt (lt_pow B f hf n), zero_add]
      exact Nat.mod_eq_of_lt (hf n)

theorem expand (B A : ℕ) : ∀ N : ℕ, ∑ i ∈ range N, (A / B ^ i % B) * B ^ i = A % B ^ N := by
  intro N
  induction N with
  | zero => simp [Nat.mod_one]
  | succ N ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]

/-- Digits of a square: no carries when the digits are at most 4 and the base exceeds 16 N. -/
theorem sq_digit (B A N : ℕ) (hA : A < B ^ N) (hx : ∀ i, A / B ^ i % B ≤ 4) (hN : 16 * N < B)
    (n : ℕ) (hn : n ≤ 2 * N) :
    A * A / B ^ n % B = ∑ i ∈ range (n + 1), (A / B ^ i % B) * (A / B ^ (n - i) % B) := by
  set y : ℕ → ℕ := fun i => A / B ^ i % B with hy
  have hB : 0 < B := by omega
  have yz : ∀ i, N ≤ i → y i = 0 := by
    intro i hi
    have : A / B ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hA (Nat.pow_le_pow_right hB hi))
    simp [hy, this]
  have hAe : A = ∑ i ∈ range N, y i * B ^ i := by
    rw [expand B A N, Nat.mod_eq_of_lt hA]
  set p : Polynomial ℕ := ∑ i ∈ range N, Polynomial.monomial i (y i) with hp
  have pc : ∀ k, p.coeff k = y k := by
    intro k
    rw [hp, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (range N) k]
    split_ifs with h
    · rfl
    · rw [mem_range, not_lt] at h
      exact (yz k h).symm
  have pe : p.eval B = A := by
    rw [hp, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
    exact hAe.symm
  set g : ℕ → ℕ := fun k => ∑ i ∈ range (k + 1), y i * y (k - i) with hg
  have qc : ∀ k, (p * p).coeff k = g k := by
    intro k
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [pc]
    rfl
  have gb : ∀ k, g k < B := by
    intro k
    have h1 : g k ≤ ∑ i ∈ range (k + 1), (if i < N then 16 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · have := hx i
        have := hx (k - i)
        show y i * y (k - i) ≤ 16
        nlinarith [hx i, hx (k - i), show y i ≤ 4 from hx i, show y (k - i) ≤ 4 from hx (k - i)]
      · rw [not_lt] at h
        show y i * y (k - i) ≤ 0
        rw [yz i h, zero_mul]
    have h2 : ∑ i ∈ range (k + 1), (if i < N then 16 else 0) ≤ ∑ i ∈ range N, 16 := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset
      intro i hi
      rw [mem_filter] at hi
      exact mem_range.2 hi.2
    rw [Finset.sum_const, card_range, smul_eq_mul] at h2
    omega
  have gz : ∀ k, 2 * N < k → g k = 0 := by
    intro k hk
    apply Finset.sum_eq_zero
    intro i _
    rcases Nat.lt_or_ge i N with h | h
    · rw [yz (k - i) (by omega), mul_zero]
    · rw [yz i h, zero_mul]
  have deg : (p * p).natDegree < 2 * N + 1 := by
    have : (p * p).natDegree ≤ 2 * N := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [qc, gz k hk]
    omega
  have hAA : A * A = ∑ k ∈ range (2 * N + 1), g k * B ^ k := by
    have h := Polynomial.eval_eq_sum_range' deg B
    rw [Polynomial.eval_mul, pe] at h
    rw [h]
    exact Finset.sum_congr rfl fun k _ => by rw [qc]
  rw [hAA, digit B g gb (2 * N + 1) n (by omega)]

theorem K1 : A < 65536 ^ 1537 := by decide +kernel

set_option maxRecDepth 100000 in
theorem K2 : ∀ i : ℕ, i < 1537 → x i ≤ 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem K3 : ∀ n : ℕ, n < 769 → x (2 * n) % 5 = (x n * c n) % 5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem K4 : ∀ n : ℕ, n < 768 → 1 ≤ n → x (2 * n + 1) % 5 = (x n * c (n + 1)) % 5 := by
  decide +kernel

theorem K5 : c 1536 % 5 = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem K6 : ∀ n : ℕ, n < 10 → x (3 * 2 ^ n - 1) % 5 ≠ 0 := by decide +kernel

theorem x0 : x 0 = 1 := by decide +kernel

theorem x1 : x 1 = 1 := by decide +kernel

theorem x3 : x 3 = 0 := by decide +kernel

theorem xle (i : ℕ) : x i ≤ 4 := by
  rcases Nat.lt_or_ge i 1537 with h | h
  · exact K2 i h
  · have : A / 65536 ^ i = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le K1 (Nat.pow_le_pow_right (by norm_num) h))
    simp [x, this]

theorem c_eq (n : ℕ) (hn : n ≤ 3074) : c n = ∑ i ∈ range (n + 1), x i * x (n - i) :=
  sq_digit 65536 A 1537 K1 xle (by norm_num) n (by omega)

theorem cast_eq (u v : ℕ) (h : u % 5 = v % 5) : ((u : ℕ) : ZMod 5) = ((v : ℕ) : ZMod 5) :=
  (ZMod.natCast_eq_natCast_iff' u v 5).2 h

section
variable (a b : ℕ → ℤ)

theorem bmod (be : ∀ n, b n = ∑ i ∈ range (n + 1), a i * a (n - i)) (n : ℕ) (hn : n ≤ 1536)
    (ih : ∀ i, i ≤ n → ((a i : ℤ) : ZMod 5) = ((x i : ℕ) : ZMod 5)) :
    ((b n : ℤ) : ZMod 5) = ((c n : ℕ) : ZMod 5) := by
  rw [be n, c_eq n (by omega)]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [ih i (by omega), ih (n - i) (by omega)]

theorem tab (h0 : a 0 = 1) (h1 : a 1 = 1)
    (be : ∀ n, b n = ∑ i ∈ range (n + 1), a i * a (n - i))
    (hrec : ∀ n : ℕ, 1 ≤ n → a (2 * n) = a n * b n ∧ a (2 * n + 1) = a n * b (n + 1)) :
    ∀ i, i ≤ 1536 → ((a i : ℤ) : ZMod 5) = ((x i : ℕ) : ZMod 5) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.lt_or_ge i 2 with h | h
    · interval_cases i
      · rw [h0, x0]; simp
      · rw [h1, x1]; simp
    · obtain ⟨n, hn | hn⟩ := Nat.even_or_odd' i
      · subst hn
        have hb := bmod a b be n (by omega) (fun j hj => ih j (by omega) (by omega))
        rw [(hrec n (by omega)).1]
        push_cast
        rw [ih n (by omega) (by omega), hb, cast_eq _ _ (K3 n (by omega))]
        push_cast
        rfl
      · subst hn
        have hb := bmod a b be (n + 1) (by omega) (fun j hj => ih j (by omega) (by omega))
        rw [(hrec n (by omega)).2]
        push_cast
        rw [ih n (by omega) (by omega), hb, cast_eq _ _ (K4 n (by omega) (by omega))]
        push_cast
        rfl

end

theorem final :
    ∀ (a b : ℕ → ℤ),
      a 0 = 1 →
      a 1 = 1 →
      (∀ n : ℕ, b n = PowerSeries.coeff n (PowerSeries.mk a ^ 2)) →
      (∀ n : ℕ, 1 ≤ n → a (2 * n) = a n * b n ∧ a (2 * n + 1) = a n * b (n + 1)) →
      (∀ n : ℕ, (5 : ℤ) ∣ a (3 * 2 ^ n)) ∧
      (∀ n : ℕ, n < 10 → ¬ (5 : ℤ) ∣ a (3 * 2 ^ n - 1)) ∧
      (∀ n : ℕ, 10 ≤ n → (5 : ℤ) ∣ a (3 * 2 ^ n - 1)) := by
  intro a b h0 h1 hb hrec
  have be : ∀ n, b n = ∑ i ∈ range (n + 1), a i * a (n - i) := by
    intro n
    rw [hb n, pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  have T := tab a b h0 h1 be hrec
  refine ⟨?_, ?_, ?_⟩
  · have a3 : (5 : ℤ) ∣ a 3 := by
      have h := T 3 (by norm_num)
      rw [x3] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 (by simpa using h)
    intro n
    induction n with
    | zero => simpa using a3
    | succ k ih =>
      have hk : 1 ≤ 3 * 2 ^ k := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [show 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) by ring, (hrec _ hk).1]
      exact ih.mul_right _
  · intro n hn hdvd
    have hp : 2 ^ n ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hle : 3 * 2 ^ n - 1 ≤ 1536 := by
      have : (2 : ℕ) ^ 9 = 512 := by norm_num
      omega
    have h := T _ hle
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 hdvd] at h
    have h5 : 5 ∣ x (3 * 2 ^ n - 1) := (ZMod.natCast_eq_zero_iff _ 5).1 h.symm
    exact K6 n hn (Nat.mod_eq_zero_of_dvd h5)
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hb1536 : (5 : ℤ) ∣ b 1536 := by
        have h := bmod a b be 1536 le_rfl (fun i hi => T i hi)
        rw [cast_eq (c 1536) 0 (by rw [K5])] at h
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 (by simpa using h)
      rw [show 3 * 2 ^ 10 - 1 = 2 * 1535 + 1 by norm_num, (hrec 1535 (by norm_num)).2]
      exact hb1536.mul_left _
    | succ k hk ih =>
      have hp : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have h2 : (2 : ℕ) ^ 10 = 1024 := by norm_num
      have e : 3 * 2 ^ (k + 1) - 1 = 2 * (3 * 2 ^ k - 1) + 1 := by
        rw [pow_succ]
        omega
      rw [e, (hrec _ (by omega)).2]
      exact ih.mul_right _

end OMA.P_oeis_a257889_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a257889_c2.main := OMA.P_oeis_a257889_c2.final
