import OMAStatements.S_oeis_a087734_c2
import Mathlib

/-!
Proof of the four formulas. Every n > 0 is written as n = t + 2^s (2^r - 1) with r ≥ 1 and
2 t < 2^s: a run of r ones, then s more binary digits forming t, the first of them 0 when s ≥ 1.
Then a(n) = t, L(n) = r + s - 1, B(n) = s and P(n) = [s = 0], which gives formulas 1 and 4 and the
earlier edition's recurrence (formula 3, re-proved here the same way). For the generating function,
1/(1-x) * x^q/(1+x^q) has coefficient floor(N/q) mod 2 at x^N, and 1/(1-x) * (1-x^q) * x^(q(2^k-1))
has coefficient 1 at x^N exactly when floor(N/q) + 1 = 2^k; so the coefficient of x^N of the right
side is the sum over j of 2^j (bit j of N minus [bit j lies in the leading run of ones]), which is
a(N) by the recurrence.
-/

namespace A087734c2

open OMA.S_oeis_a087734_c2

/-- `n` is a run of `r ≥ 1` ones, followed by `s` more binary digits forming `t`, whose first
digit is `0` (when `s ≥ 1`). -/
def Dec (n r s t : ℕ) : Prop := 1 ≤ r ∧ 2 * t < 2 ^ s ∧ n = t + 2 ^ s * (2 ^ r - 1)

lemma dec_exists : ∀ n, 0 < n → ∃ r s t, Dec n r s t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h2
    · exact ⟨1, 0, 0, by norm_num [Dec]⟩
    obtain ⟨r, s, t, hr, ht, hm⟩ := ih (n / 2) (by omega) (by omega)
    have hn2 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    have hb : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hR : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rcases s with _ | s
    · have t0 : t = 0 := by simp at ht; omega
      subst t0
      simp at hm
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hb0 | hb1
      · refine ⟨r, 1, 0, hr, by norm_num, ?_⟩
        omega
      · refine ⟨r + 1, 0, 0, by omega, by norm_num, ?_⟩
        rw [pow_succ]; simp; omega
    · refine ⟨r, s + 2, 2 * t + n % 2, hr, ?_, ?_⟩
      · rw [pow_succ] at ht ⊢
        have : 2 * t + 2 ≤ 2 ^ s * 2 := by
          rcases s with _ | s
          · simp at ht; omega
          · rw [pow_succ] at ht ⊢; omega
        omega
      · rw [pow_succ, hn2, hm]
        have : 2 * (2 ^ (s + 1) * (2 ^ r - 1)) = 2 ^ (s + 1) * 2 * (2 ^ r - 1) := by ring
        omega

lemma size_of (m k : ℕ) (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ (k + 1)) : Nat.size m = k + 1 :=
  le_antisymm (Nat.size_le.mpr h2) (Nat.lt_size.mpr h1)

lemma dec_bounds {n r s t : ℕ} (h : Dec n r s t) :
    2 ^ (r + s - 1) ≤ n ∧ n < 2 ^ (r + s) ∧ n + 2 ^ s = t + 2 ^ (r + s) := by
  obtain ⟨hr, ht, rfl⟩ := h
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have e1 : r + 1 + s - 1 = r + s := by omega
  rw [e1]
  have hR : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hS : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have e2 : 2 ^ (r + 1 + s) = 2 * 2 ^ r * 2 ^ s := by rw [pow_add, pow_succ]; ring
  have e3 : 2 ^ (r + s) = 2 ^ r * 2 ^ s := by rw [pow_add]
  have e4 : 2 ^ s * (2 ^ (r + 1) - 1) + 2 ^ s = 2 * 2 ^ r * 2 ^ s := by
    rw [pow_succ]
    have : 2 ^ r * 2 - 1 + 1 = 2 ^ r * 2 := by omega
    calc 2 ^ s * (2 ^ r * 2 - 1) + 2 ^ s = 2 ^ s * (2 ^ r * 2 - 1 + 1) := by ring
      _ = _ := by rw [this]; ring
  have e5 : 2 ^ r * 2 ^ s ≤ 2 ^ s * (2 ^ (r + 1) - 1) := by
    have : 2 ^ r * 2 ^ s ≤ 2 ^ r * 2 ^ s * 1 := by simp
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e3]; omega
  · rw [e2]; omega
  · rw [e2]; omega

lemma dec_a {n r s t : ℕ} (h : Dec n r s t) : a n = t := by
  obtain ⟨b1, b2, b3⟩ := dec_bounds h
  have hsz : Nat.size n = r + s := by
    have := size_of n (r + s - 1) b1 (by rwa [show r + s - 1 + 1 = r + s by have := h.1; omega])
    rw [this]; have := h.1; omega
  have hf : f n = 2 ^ s - 1 - t := by unfold f; rw [hsz]; omega
  obtain ⟨hr, ht, -⟩ := h
  unfold a; rw [hf]
  rcases s with _ | s
  · simp at ht; subst ht; simp [f]
  · have hs : Nat.size (2 ^ (s + 1) - 1 - t) = s + 1 := by
      apply size_of
      · rw [pow_succ] at ht ⊢; omega
      · omega
    unfold f; rw [hs]
    have : t < 2 ^ (s + 1) := by omega
    omega

lemma dec_L {n r s t : ℕ} (h : Dec n r s t) : L n = r + s - 1 := by
  obtain ⟨b1, b2, -⟩ := dec_bounds h
  exact Nat.log_eq_of_pow_le_of_lt_pow b1 (by rwa [show r + s - 1 + 1 = r + s by have := h.1; omega])

lemma dec_fr {n r s t : ℕ} (h : Dec n r s t) : fr n = if s = 0 then 1 else 0 := by
  obtain ⟨b1, b2, b3⟩ := dec_bounds h
  unfold fr
  rcases s with _ | s
  · have t0 : t = 0 := by have := h.2.1; simp at this; omega
    subst t0
    simp at b3
    rw [if_pos ⟨r, by have := Nat.lt_two_pow_self (n := r); omega, by omega⟩]; simp
  · rw [if_neg]; · simp
    rintro ⟨k, -, hk⟩
    have ht := h.2.1
    have hr := h.1
    have c1 : 2 ^ (r + (s + 1) - 1) < 2 ^ k := by
      rw [← hk]; rw [show r + (s + 1) - 1 = r + s by omega] at b1 ⊢
      rw [pow_succ] at ht
      have : 2 ^ (r + s) ≤ 2 ^ (r + (s + 1)) - 2 ^ s := by
        rw [show r + (s + 1) = (r + s) + 1 by omega, pow_succ]
        have : 2 ^ s ≤ 2 ^ (r + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    have c2 : 2 ^ k < 2 ^ (r + (s + 1)) := by
      rw [← hk]; rw [pow_succ] at ht
      have : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have d1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp c1
    have d2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp c2
    omega


lemma digits_ones (r : ℕ) : Nat.digits 2 (2 ^ r - 1) = List.replicate r 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [Nat.digits_def' (by norm_num) (by rw [pow_succ]; omega), List.replicate_succ]
    congr 1
    · rw [pow_succ]; omega
    · rw [← ih]; congr 1; rw [pow_succ]; omega

lemma drop_ones (r : ℕ) (l : List ℕ) :
    (List.replicate r 1 ++ l).dropWhile (fun d => d == 1) = l.dropWhile (fun d => d == 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.replicate_succ, List.cons_append, List.dropWhile_cons_of_pos (by simp), ih]

lemma dec_B {n r s t : ℕ} (h : Dec n r s t) : B n = s := by
  obtain ⟨hr, ht, rfl⟩ := h
  rcases s with _ | s
  · simp at ht; subst ht
    simp only [B, zero_add, pow_zero, one_mul, digits_ones, List.reverse_replicate]
    simp
  · have hlen : (Nat.digits 2 t).length ≤ s := by
      rw [Nat.digits_length_le_iff (by norm_num)]; rw [pow_succ] at ht; omega
    have hm : 0 < 2 ^ r - 1 := by
      have : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      omega
    have key := Nat.digits_append_zeroes_append_digits (b := 2) (k := s + 1 - (Nat.digits 2 t).length)
      (n := t) (by norm_num) hm
    rw [show (Nat.digits 2 t).length + (s + 1 - (Nat.digits 2 t).length) = s + 1 by omega] at key
    unfold B
    rw [← key, digits_ones]
    obtain ⟨k, hk⟩ : ∃ k, s + 1 - (Nat.digits 2 t).length = k + 1 := ⟨s - (Nat.digits 2 t).length, by omega⟩
    rw [hk]
    simp only [List.reverse_append, List.reverse_replicate, List.append_assoc]
    rw [drop_ones, List.replicate_succ, List.cons_append, List.dropWhile_cons_of_neg (by simp)]
    simp
    omega


lemma geo (s r : ℕ) : ∑ k ∈ Finset.Icc s (s + r), (2 : ℤ) ^ k = 2 ^ s * (2 ^ (r + 1) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show s + (r + 1) = s + r + 1 by omega, Finset.sum_Icc_succ_top (by omega), ih]
    ring

lemma form1 (n : ℕ) (hn : 0 < n) : (a n : ℤ) = n - ∑ k ∈ Finset.Icc (B n) (L n), (2 : ℤ) ^ k ∧
    (a n : ℤ) = n - 2 ^ (L n + 1) + 2 ^ B n := by
  obtain ⟨r, s, t, h⟩ := dec_exists n hn
  obtain ⟨-, -, b3⟩ := dec_bounds h
  rw [dec_a h, dec_L h, dec_B h]
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := h.1; omega⟩
  rw [show r + 1 + s - 1 = s + r by omega, geo, show s + r + 1 = r + 1 + s by omega]
  have hb : (n : ℤ) + 2 ^ s = t + 2 ^ (r + 1 + s) := by exact_mod_cast b3
  have : (2 : ℤ) ^ (r + 1 + s) = 2 ^ s * 2 ^ (r + 1) := by rw [pow_add]; ring
  constructor <;> linarith

lemma form4 (n : ℕ) (hn : 0 < n) : (a n : ℤ) =
    (1 - (fr (n - 1) : ℤ)) * (1 + (B n : ℤ) - (B (n - 1) : ℤ)) * (1 + (a (n - 1) : ℤ)) := by
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | h2
  · have : fr 0 = 1 := if_pos ⟨0, by norm_num, by norm_num⟩
    simp [this, a, f]
  obtain ⟨r, s, t, h⟩ := dec_exists (n - 1) (by omega)
  rw [dec_fr h]
  obtain ⟨hr, ht, hm⟩ := h
  rcases s with _ | s
  · simp at ht; subst ht
    have h' : Dec n 1 r 0 := ⟨le_rfl, by simp, by simp at hm ⊢; have := Nat.one_le_two_pow (n := r); omega⟩
    simp [dec_a h']
  · have hfr : (if s + 1 = 0 then 1 else 0) = 0 := by simp
    rw [hfr, dec_B ⟨hr, ht, hm⟩, dec_a ⟨hr, ht, hm⟩]
    rw [pow_succ] at ht
    rcases (by omega : 2 * (t + 1) < 2 ^ (s + 1) ∨ t + 1 = 2 ^ s) with hlt | heq
    · have h' : Dec n r (s + 1) (t + 1) := ⟨hr, hlt, by omega⟩
      rw [dec_a h', dec_B h']; push_cast; ring
    · have h' : Dec n (r + 1) s 0 := ⟨by omega, by simp, by
        have : 2 ^ (s + 1) * (2 ^ r - 1) + 2 ^ s = 2 ^ s * (2 ^ (r + 1) - 1) := by
          have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          obtain ⟨u, hu⟩ : ∃ u, 2 ^ r = u + 1 := ⟨2 ^ r - 1, by omega⟩
          rw [pow_succ, pow_succ, hu, show u + 1 - 1 = u by omega, show (u + 1) * 2 - 1 = 2 * u + 1 by omega]; ring
        omega⟩
      rw [dec_a h', dec_B h']; push_cast; ring


lemma rec3 (n : ℕ) (hn : 1 < n) :
    (a n : ℤ) = 2 * (a (n / 2) : ℤ) + ((n % 2 : ℕ) : ℤ) - (fr n : ℤ) := by
  obtain ⟨r, s, t, h⟩ := dec_exists (n / 2) (by omega)
  have hn2 : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
  rw [dec_a h]
  obtain ⟨hr, ht, hm⟩ := h
  rcases s with _ | s
  · simp at ht; subst ht
    simp at hm
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hb | hb
    · have h' : Dec n r 1 0 := ⟨hr, by norm_num, by omega⟩
      rw [dec_a h', dec_fr h', hb]; simp
    · have h' : Dec n (r + 1) 0 0 := ⟨by omega, by norm_num, by rw [pow_succ]; simp; omega⟩
      rw [dec_a h', dec_fr h', hb]; simp
  · have h' : Dec n r (s + 2) (2 * t + n % 2) := by
      refine ⟨hr, ?_, ?_⟩
      · rw [pow_succ] at ht ⊢
        have : 2 * t + 2 ≤ 2 ^ s * 2 := by
          rcases s with _ | s
          · simp at ht; omega
          · rw [pow_succ] at ht ⊢; omega
        omega
      · rw [pow_succ]
        have : 2 * (2 ^ (s + 1) * (2 ^ r - 1)) = 2 ^ (s + 1) * 2 * (2 ^ r - 1) := by ring
        omega
    rw [dec_a h', dec_fr h']; simp

/-- `hd x = x mod 2 - [x ≥ 1 and x + 1 is a power of 2]`. -/
def hd (x : ℕ) : ℚ := ((x % 2 : ℕ) : ℚ) - (if x = 0 then 0 else (fr x : ℚ))

lemma rec_all (n : ℕ) : (a n : ℚ) = 2 * (a (n / 2) : ℚ) + hd n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ 1 < n) with rfl | rfl | hn
  · simp [a, f, hd]
  · have : fr 1 = 1 := if_pos ⟨1, by norm_num, by norm_num⟩
    simp [a, f, hd, this]
  · have := rec3 n hn
    unfold hd; rw [if_neg (by omega)]
    have : ((a n : ℤ) : ℚ) = ((2 * (a (n / 2) : ℤ) + ((n % 2 : ℕ) : ℤ) - (fr n : ℤ) : ℤ) : ℚ) := by rw [this]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at this; linarith

lemma V_eq (M : ℕ) : ∀ N, N < 2 ^ M → ∑ j ∈ Finset.range M, (2 : ℚ) ^ j * hd (N / 2 ^ j) = a N := by
  induction M with
  | zero => intro N hN; simp at hN; subst hN; simp [a, f]
  | succ M ih =>
    intro N hN
    rw [Finset.sum_range_succ']
    have : ∀ j ∈ Finset.range M, (2 : ℚ) ^ (j + 1) * hd (N / 2 ^ (j + 1)) =
        2 * ((2 : ℚ) ^ j * hd ((N / 2) / 2 ^ j)) := by
      intro j _; rw [Nat.div_div_eq_div_mul, ← pow_succ']; ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ih (N / 2) (by rw [pow_succ] at hN; omega),
      rec_all N]
    simp


open PowerSeries

lemma ser_T (q : ℕ) (hq : 1 ≤ q) :
    (1 - X : PowerSeries ℚ)⁻¹ * (1 - X ^ q) = mk (fun n => if n < q then (1 : ℚ) else 0) := by
  have key : (1 - X : PowerSeries ℚ) * mk (fun n => if n < q then (1 : ℚ) else 0) = 1 - X ^ q := by
    ext n
    rw [sub_mul, one_mul, map_sub, map_sub, coeff_mk, coeff_X_pow, coeff_one]
    rcases n with _ | m
    · simp [show 0 < q by omega, show (0:ℕ) ≠ q by omega]
    · rw [coeff_succ_X_mul, coeff_mk]
      by_cases h1 : m + 1 < q
      · simp [h1, show m < q by omega, show m + 1 ≠ q by omega]
      · by_cases h2 : m + 1 = q
        · subst h2; simp
        · simp [h1, h2, show ¬ m < q by omega]
  rw [← key, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), one_mul]

lemma ser_S (q : ℕ) (hq : 1 ≤ q) :
    (1 - X : PowerSeries ℚ)⁻¹ * X ^ q = mk (fun n => if n < q then (0 : ℚ) else 1) := by
  have key : (1 - X : PowerSeries ℚ) * mk (fun n => if n < q then (0 : ℚ) else 1) = X ^ q := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_X_pow]
    rcases n with _ | m
    · simp [show 0 < q by omega, show (0:ℕ) ≠ q by omega]
    · rw [coeff_succ_X_mul, coeff_mk]
      by_cases h1 : m + 1 < q
      · simp [h1, show m < q by omega, show m + 1 ≠ q by omega]
      · by_cases h2 : m + 1 = q
        · subst h2; simp
        · simp [h1, h2, show ¬ m < q by omega]
  rw [← key, ← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), one_mul]

lemma ser_U (q : ℕ) (hq : 1 ≤ q) :
    (1 - X : PowerSeries ℚ)⁻¹ * (X ^ q * (1 + X ^ q)⁻¹) = mk (fun n => (((n / q) % 2 : ℕ) : ℚ)) := by
  have k1 : (1 + X ^ q : PowerSeries ℚ) * mk (fun n => (((n / q) % 2 : ℕ) : ℚ)) =
      mk (fun n => if n < q then (0 : ℚ) else 1) := by
    ext n
    rw [add_mul, one_mul, map_add, coeff_mk, coeff_X_pow_mul', coeff_mk, coeff_mk]
    by_cases h1 : n < q
    · simp [h1, Nat.div_eq_of_lt h1, show ¬ q ≤ n by omega]
    · have e := Nat.div_eq_sub_div (by omega : 0 < q) (by omega : q ≤ n)
      have : (n / q) % 2 + ((n - q) / q) % 2 = 1 := by omega
      simp only [h1, if_false, show q ≤ n by omega, if_true]
      exact_mod_cast this
  have hU : constantCoeff (1 + X ^ q : PowerSeries ℚ) ≠ 0 := by
    simp [show q ≠ 0 by omega]
  calc (1 - X : PowerSeries ℚ)⁻¹ * (X ^ q * (1 + X ^ q)⁻¹)
      = ((1 - X : PowerSeries ℚ)⁻¹ * X ^ q) * (1 + X ^ q)⁻¹ := by ring
    _ = mk (fun n => (((n / q) % 2 : ℕ) : ℚ)) * ((1 + X ^ q) * (1 + X ^ q)⁻¹) := by
          rw [ser_S q hq, ← k1]; ring
    _ = _ := by rw [PowerSeries.mul_inv_cancel _ hU, mul_one]



lemma count_pow (x M : ℕ) (hxM : x < M) :
    ∑ k ∈ Finset.Icc 1 M, (if x + 1 = 2 ^ k then (1 : ℚ) else 0) = if x = 0 then 0 else (fr x : ℚ) := by
  have inj := Nat.pow_right_injective (le_refl 2)
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [if_true]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [if_neg]
    intro h
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.1
    omega
  · rw [if_neg (by omega)]
    unfold fr
    by_cases hE : ∃ k < x + 2, x + 1 = 2 ^ k
    · obtain ⟨k0, hk0, hx0⟩ := hE
      rw [if_pos ⟨k0, hk0, hx0⟩]
      have k0pos : 1 ≤ k0 := by
        rcases k0 with _ | k0
        · simp at hx0; omega
        · omega
      rw [Finset.sum_eq_single_of_mem k0 (Finset.mem_Icc.mpr ⟨k0pos, by omega⟩)]
      · simp [hx0]
      · intro k _ hk
        rw [if_neg]
        intro h
        exact hk (inj (by simp only; omega))
    · rw [if_neg hE]
      push_cast
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      intro h
      exact hE ⟨k, by have := Nat.lt_two_pow_self (n := k); omega, h⟩

lemma form2 (N M : ℕ) (hNM : N < M) :
    coeff N (mk fun n => (a n : ℚ)) =
      coeff N ((1 - X)⁻¹ * ∑ j ∈ Finset.range M, (2 : PowerSeries ℚ) ^ j *
        (X ^ 2 ^ j * (1 + X ^ 2 ^ j)⁻¹ -
          (1 - X ^ 2 ^ j) * ∑ k ∈ Finset.Icc 1 M, X ^ (2 ^ j * (2 ^ k - 1)))) := by
  rw [coeff_mk, Finset.mul_sum, map_sum]
  rw [← V_eq M N (lt_trans hNM Nat.lt_two_pow_self)]
  apply Finset.sum_congr rfl
  intro j _
  have hq : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e : (1 - X : PowerSeries ℚ)⁻¹ * ((2 : PowerSeries ℚ) ^ j *
        (X ^ 2 ^ j * (1 + X ^ 2 ^ j)⁻¹ -
          (1 - X ^ 2 ^ j) * ∑ k ∈ Finset.Icc 1 M, X ^ (2 ^ j * (2 ^ k - 1)))) =
      C ((2 : ℚ) ^ j) * ((1 - X : PowerSeries ℚ)⁻¹ * (X ^ 2 ^ j * (1 + X ^ 2 ^ j)⁻¹) -
        ((1 - X : PowerSeries ℚ)⁻¹ * (1 - X ^ 2 ^ j)) *
          ∑ k ∈ Finset.Icc 1 M, X ^ (2 ^ j * (2 ^ k - 1))) := by
    rw [map_pow, map_ofNat]; ring
  rw [e, coeff_C_mul, ser_U _ hq, ser_T _ hq, map_sub, coeff_mk, Finset.mul_sum, map_sum]
  congr 1
  unfold hd
  congr 1
  rw [← count_pow (N / 2 ^ j) M (lt_of_le_of_lt (Nat.div_le_self _ _) hNM)]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_mul_X_pow', coeff_mk]
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have iff : (2 ^ j * (2 ^ k - 1) ≤ N ∧ N - 2 ^ j * (2 ^ k - 1) < 2 ^ j) ↔ N / 2 ^ j + 1 = 2 ^ k := by
    rw [show (N / 2 ^ j + 1 = 2 ^ k) ↔ N / 2 ^ j = 2 ^ k - 1 by omega, Nat.div_eq_iff (by omega)]
    rw [mul_comm (2 ^ k - 1)]
    omega
  by_cases c1 : 2 ^ j * (2 ^ k - 1) ≤ N
  · by_cases c2 : N - 2 ^ j * (2 ^ k - 1) < 2 ^ j
    · rw [if_pos c1, if_pos c2, if_pos (iff.mp ⟨c1, c2⟩)]
    · rw [if_pos c1, if_neg c2, if_neg (fun hh => c2 (iff.mpr hh).2)]
  · rw [if_neg c1, if_neg (fun hh => c1 (iff.mpr hh).1)]

end A087734c2

open OMA.S_oeis_a087734_c2 A087734c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087734_c2.main := by
  have a0 : a 0 = 0 := by simp [a, f]
  have a1 : a 1 = 0 := by simp [a, f]
  exact ⟨⟨a0, form1⟩, form2, ⟨a0, a1, rec3⟩, ⟨a0, form4⟩⟩
