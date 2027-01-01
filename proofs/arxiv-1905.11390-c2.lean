import OMAStatements.S_arxiv_1905_11390_c2
import Mathlib

namespace W24e
open OMA.S_arxiv_1905_11390_c2

variable {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fintype K] [Fact p.Prime] [CharP K p] in
lemma iter_fix {a : K} {Q : ℕ} (h : a ^ Q = a) (k : ℕ) : a ^ (Q ^ k) = a := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h]

omit [Fintype K] in
lemma add_Q (e s : ℕ) (a b : K) : (a + b) ^ ((p ^ e) ^ s) = a ^ ((p ^ e) ^ s) + b ^ ((p ^ e) ^ s) := by
  rw [← pow_mul]; exact add_pow_char_pow a b p (e * s)

omit [Fintype K] in
lemma sub_Q (e s : ℕ) (a b : K) : (a - b) ^ ((p ^ e) ^ s) = a ^ ((p ^ e) ^ s) - b ^ ((p ^ e) ^ s) := by
  rw [← pow_mul]; exact sub_pow_char_pow a b (e * s)

omit [Fintype K] [Fact p.Prime] [CharP K p] in
lemma fix_gcd (l : K) (q : ℕ) : ∀ a b, l ^ (q ^ a) = l → l ^ (q ^ b) = l → l ^ (q ^ (Nat.gcd a b)) = l := by
  intro a b
  induction a, b using Nat.gcd.induction with
  | H0 n => intro _ h; simpa using h
  | H1 m n _ ih =>
    intro ha hb
    rw [Nat.gcd_rec]
    refine ih ?_ ha
    have hm : (l ^ (q ^ (n % m))) ^ (q ^ m) = l ^ (q ^ (n % m)) := by
      rw [← pow_mul, mul_comm, pow_mul, ha]
    have e : q ^ n = q ^ (n % m) * (q ^ m) ^ (n / m) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [e, pow_mul, iter_fix hm] at hb
    exact hb

theorem scattered (e n s : ℕ) (hK : Fintype.card K = (p ^ e) ^ n) (hsn : Nat.Coprime s n) (δ : K)
    (hδ : δ ^ (((p ^ e) ^ n - 1) / (p ^ e - 1)) ≠ 1) :
    IsScatteredIndex (p ^ e) s (fun x => x + δ * x ^ ((p ^ e) ^ (2 * s))) := by
  set q := p ^ e with hq
  have hp := (Fact.out : p.Prime)
  have hcard2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, pow_zero] at hK; omega
    · exact h
  have hq1 : 2 ≤ q := by
    rcases Nat.lt_or_ge q 2 with h | h
    · interval_cases q
      · rw [zero_pow hn.ne'] at hK; omega
      · rw [one_pow] at hK; omega
    · exact h
  set Q := q ^ s with hQ
  have hQ2 : q ^ (2 * s) = Q * Q := by rw [hQ, ← pow_add, two_mul]
  -- the norm
  set E := (q ^ n - 1) / (q - 1) with hE
  have hEq : E * (q - 1) = q ^ n - 1 := Nat.div_mul_cancel (by simpa using Nat.sub_dvd_pow_sub_pow q 1 n)
  have hfixN : ∀ a : K, (a ^ E) ^ q = a ^ E := by
    intro a
    by_cases ha : a = 0
    · have hE0 : E ≠ 0 := by
        intro h
        have : q ^ n - 1 = 0 := by rw [← hEq, h, zero_mul]
        have : 2 ≤ q ^ n := hq1.trans (Nat.le_self_pow hn.ne' q)
        omega
      rw [ha, zero_pow hE0, zero_pow (by omega)]
    · have h1 : (a ^ E) ^ (q - 1) = 1 := by
        rw [← pow_mul, hEq, ← hK, FiniteField.pow_card_sub_one_eq_one a ha]
      calc (a ^ E) ^ q = (a ^ E) ^ (q - 1) * a ^ E := by
            rw [← pow_succ]; congr 1; omega
        _ = a ^ E := by rw [h1, one_mul]
  have hNQ : ∀ a : K, (a ^ Q) ^ E = a ^ E := by
    intro a
    rw [← pow_mul, mul_comm, pow_mul, iter_fix (hfixN a) s]
  have hEpos : 0 < E := by
    have : 2 ≤ q ^ n := hq1.trans (Nat.le_self_pow hn.ne' q)
    rcases Nat.eq_zero_or_pos E with h | h
    · rw [h, zero_mul] at hEq; omega
    · exact h
  -- fixed points
  have hfix : ∀ l : K, l ^ Q = l → l ^ q = l := by
    intro l hl
    have hall : l ^ (q ^ n) = l := by rw [← hK]; exact FiniteField.pow_card l
    have := fix_gcd l q s n hl hall
    rwa [hsn, pow_one] at this
  intro x y hx hy
  set l := y / x with hl
  have hyl : y = l * x := by rw [hl, div_mul_cancel₀ _ hx]
  have hl0 : l ≠ 0 := div_ne_zero hy hx
  have hxQ : x ^ Q ≠ 0 := pow_ne_zero _ hx
  have hyQ : y ^ Q ≠ 0 := pow_ne_zero _ hy
  simp only
  rw [hQ2, pow_mul, pow_mul, div_eq_div_iff hxQ hyQ]
  constructor
  · intro h
    by_contra hne
    have hμ : l - l ^ Q ≠ 0 := by
      intro h0
      exact hne (hfix l (by rw [sub_eq_zero] at h0; exact h0.symm))
    have key : (l - l ^ Q) * x = δ * ((l - l ^ Q) ^ Q * (x ^ Q) ^ Q) := by
      have h' : x ^ Q * (l ^ Q * x + l ^ Q * (δ * (x ^ Q) ^ Q)) =
          x ^ Q * (l * x + δ * ((l ^ Q) ^ Q * (x ^ Q) ^ Q)) := by
        rw [hyl] at h
        simp only [mul_pow] at h
        linear_combination h
      have h'' := mul_left_cancel₀ hxQ h'
      rw [hQ, sub_Q, ← hQ]
      linear_combination -h''
    have hN := congrArg (fun z => z ^ E) key
    simp only [mul_pow, hNQ] at hN
    have hnz : (l - l ^ Q) ^ E * x ^ E ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) (pow_ne_zero _ hx)
    apply hδ
    have : (l - l ^ Q) ^ E * x ^ E * 1 = (l - l ^ Q) ^ E * x ^ E * δ ^ E := by linear_combination hN
    exact (mul_left_cancel₀ hnz this).symm
  · intro h
    have h1 : l ^ Q = l := iter_fix h s
    simp only [hyl, mul_pow, h1]
    ring

end W24e

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_11390_c2.main := by
  intro K _ _ p _ _ e n s hK hsn δ hδ
  exact W24e.scattered e n s hK hsn δ hδ
