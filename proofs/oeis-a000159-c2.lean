import OMAStatements.S_oeis_a000159_c2

/-!
# Proof of `oeis-a000159-c2`

Credit: `@pankajarm`; extending the parent statement and proof of `oeis-a000159` by `@Dugongue`
(statement PR 37730, first proof PR 41936) and `@vavo` (shorter proof PR 200588 on `main`).

1. Conjunct 1 (van Hoeij's congruence) is adapted directly from `@vavo` (PR 200588, shortening
   `@Dugongue`'s PR 41936).
2. Conjunct 2 (Mathar's order-6 recurrence) is proved via two exact Zeilberger telescoping
   identities expressing both the classic ménage recurrence
   `(n - 2) M(n) = n (n - 2) M(n - 1) + n M(n - 2) - 4 (-1)^n` (`n ≥ 4`) and the exact
   reduction `3 (n - 1) a(n) = (-4 n^2 + 22 n - 18) M(n) + (4 n^3 - 18 n^2 + 24 n) M(n - 1)
   + (2 n^2 - 18 n + 36) (-1)^n` (`n ≥ 3`), from which the order-6 recurrence follows by pure
   rational elimination.
-/

open Polynomial Finset

namespace OMA_A000159_C2

/-! ### Part 1: Parent proof of van Hoeij's congruence (adapted from `@vavo` / `@Dugongue`) -/

private def term (n j : ℕ) : ℤ :=
  (-1) ^ (n+j+3) * ((n-j).choose 3 : ℤ) *
    ((n+j).choose (2*j) + ((n+j-1).choose (2*j) : ℤ)) * (j.factorial : ℤ)

private def count (n : ℕ) : ℤ := ∑ j ∈ range (n+1), term n j

private lemma rook (n j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    (2 * (n : ℚ)) / (2 * (n : ℚ) - ((n-j : ℕ) : ℚ)) *
      ((2*n-(n-j)).choose (n-j) : ℚ) =
      ((n+j).choose (2*j) : ℚ) + ((n+j-1).choose (2*j) : ℚ) := by
  have hsub : 2*n-(n-j) = n+j := by omega
  have hsym : (n+j).choose (n-j) = (n+j).choose (2*j) := by
    have hh : n+j-(n-j) = 2*j := by omega
    rw [← hh, Nat.choose_symm (by omega : n-j ≤ n+j)]
  rw [hsub, hsym, Nat.cast_sub hj]
  have hpred : n+j-1+1 = n+j := by omega
  have hc := Nat.choose_mul_succ_eq (n+j-1) (2*j)
  rw [hpred, show n+j-2*j = n-j by omega] at hc
  have hq : ((n+j-1).choose (2*j) : ℚ) * ((n+j : ℕ) : ℚ)
      = ((n+j).choose (2*j) : ℚ) * ((n-j : ℕ) : ℚ) := by exact_mod_cast hc
  push_cast [Nat.cast_sub hj] at hq
  have hhq : (n : ℚ) + j ≠ 0 := by positivity
  rw [show 2 * (n : ℚ) - ((n : ℚ)-j) = (n : ℚ)+j by ring]
  field_simp
  nlinarith

private lemma count_cast (n : ℕ) (hn : 3 ≤ n) :
    OMA.S_oeis_a000159_c2.a n = (count n : ℚ) := by
  unfold OMA.S_oeis_a000159_c2.a OMA.S_oeis_a000159_c2.U count
  rw [← Polynomial.lcoeff_apply, map_sum, Int.cast_sum]
  simp only [Polynomial.lcoeff_apply]
  let g : ℕ → ℚ := fun k => (C ((2 * (n : ℚ)) /
      (2 * (n : ℚ) - k) * ((2*n-k).choose k : ℚ) * ((n-k).factorial : ℚ)) *
        (X-1)^k).coeff 3
  change (∑ k ∈ range (n+1), g k) = _
  calc
    _ = (∑ j ∈ range (n+1), g (n+1-1-j)) := (sum_range_reflect g (n+1)).symm
    _ = _ := ?_
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Finset.mem_range] using hj
  simp only [g, Nat.add_sub_cancel, Polynomial.coeff_C_mul,
    term, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  rw [show (X - 1 : ℚ[X]) = X + C (-1) by simp [sub_eq_add_neg],
    Polynomial.coeff_X_add_C_pow, show n-(n-j) = j by omega]
  by_cases h3 : 3 ≤ n-j
  · have hs : n+j+3 = (n-(j+3)) + 2*(j+3) := by omega
    have hsign : (-1 : ℚ)^(n+j+3) = (-1 : ℚ)^(n-j-3) := by
      rw [hs, pow_add, pow_mul]
      norm_num [show n-(j+3)=n-j-3 by omega]
    rw [hsign]
    have hrook := rook n j (by omega) hj'
    rw [hrook]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n-j < 3)]
    simp

private lemma second_choose (p m k : ℕ) [Fact p.Prime] (h : k < 2*p) :
    ((m+2*p).choose k : ZMod p) - 2 * ((m+p).choose k : ZMod p) + (m.choose k : ZMod p) = 0 := by
  have hpoly := congrArg (coeff · k) (show
      ((1 : (ZMod p)[X]) + X) ^ (m + 2 * p) + (1 + X) ^ m -
        2 * (1 + X) ^ (m + p) = (1 + X) ^ m * X ^ (2 * p) by
    simp only [pow_add, two_mul, add_pow_char, one_pow]
    ring)
  have hc : ((m + 2 * p).choose k : ZMod p) + m.choose k = 2 * (m + p).choose k := by
    simpa [coeff_one_add_X_pow, coeff_mul_X_pow', not_le.2 h, sub_eq_zero] using hpoly
  linear_combination hc

private lemma mod_two_choose (m k : ℕ) (h : k < 4) :
    ((m + 4).choose k : ZMod 2) = m.choose k := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add]
  simpa only [show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero] using second_choose 2 m k h

private def pair (p n j : ℕ) : ZMod p :=
  ((n+j).choose (2*j) : ZMod p) + ((n+j-1).choose (2*j) : ZMod p)

private def falling (p n j : ℕ) : ZMod p :=
  ((n : ZMod p)-j) * ((n : ZMod p)-j-1) * ((n : ZMod p)-j-2)

private lemma cast_count (p n : ℕ) (hp : p.Prime) :
    (count n : ZMod p) = ∑ j ∈ range p, (term n j : ZMod p) := by
  rw [count, Int.cast_sum]
  let L := max (n+1) p
  have ha : range (n+1) ⊆ range L := range_mono (le_max_left _ _)
  have hb : range p ⊆ range L := range_mono (le_max_right _ _)
  have h₁ := sum_subset (f := fun j => (term n j : ZMod p)) ha
    (fun j _ hj => by
      have hlt : n < j := by simpa [Finset.mem_range] using hj
      simp [term, Nat.sub_eq_zero_of_le hlt.le])
  have h₂ := sum_subset (f := fun j => (term n j : ZMod p)) hb
    (fun j _ hj => by
      have hge : p ≤ j := by simpa [Finset.mem_range] using hj
      have hz := (ZMod.natCast_eq_zero_iff j.factorial p).2
        (Nat.dvd_factorial hp.pos hge)
      simp [term, hz])
  exact h₁.trans h₂.symm

private lemma falling_eq (p n j : ℕ) (hj : j ≤ n) :
    (6 : ZMod p) * ((n-j).choose 3 : ZMod p) = falling p n j := by
  have h := congrArg (fun t : ℕ => (t : ZMod p))
    (Nat.descFactorial_eq_factorial_mul_choose (n-j) 3)
  change ((n-j).descFactorial 3 : ZMod p) = _ at h
  norm_num only [Nat.cast_mul, Nat.factorial_succ, Nat.factorial_zero,
    Nat.reduceMul, Nat.cast_ofNat] at h
  rw [← h]
  rw [falling, ← Nat.cast_sub hj]
  let m := n-j
  change (m.descFactorial 3 : ZMod p) = m * ((m : ZMod p)-1) * ((m : ZMod p)-2)
  by_cases hm : 2 ≤ m
  · rw [show m.descFactorial 3 = (m-2)*(m-1)*m by
      simp [Nat.descFactorial_succ, mul_assoc]]
    push_cast [Nat.cast_sub hm, Nat.cast_sub (by omega : 1 ≤ m)]
    ring
  · interval_cases m <;> norm_num [Nat.descFactorial_succ]

private lemma pair_zero (p n j : ℕ) (h : n < j) : pair p n j = 0 := by
  simp (disch := omega) [pair, Nat.choose_eq_zero_of_lt]

private def S (p n : ℕ) : ZMod p :=
  ∑ j ∈ range p,
    (-1 : ZMod p)^(j+3) * (j.factorial : ZMod p) * falling p n j * pair p n j

private lemma six_count (p n : ℕ) (hp : p.Prime) :
    (6 : ZMod p) * (count n : ZMod p) = (-1 : ZMod p)^n * S p n := by
  rw [cast_count p n hp, S, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j hj
  by_cases hj' : j ≤ n
  · unfold term pair
    push_cast
    rw [show n+j+3=n+(j+3) by omega, pow_add]
    have he := falling_eq p n j hj'
    linear_combination
      ((-1 : ZMod p)^n * (-1 : ZMod p)^(j+3) * (j.factorial : ZMod p)
        * (((n+j).choose (2*j) : ZMod p) + ((n+j-1).choose (2*j) : ZMod p))) * he
  · rw [pair_zero p n j (by omega : n < j)]
    simp [term, Nat.sub_eq_zero_of_le (by omega : n ≤ j)]

private lemma second_sum (p n : ℕ) [Fact p.Prime] (hn : 3 ≤ n) :
    S p (n+2*p) - 2*S p (n+p) + S p n = 0 := by
  unfold S
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro j hm
  have hj : j < p := mem_range.mp hm
  have h1 : falling p (n+p) j = falling p n j := by simp [falling]
  have h2 : falling p (n+2*p) j = falling p n j := by simp [falling]
  rw [h1, h2]
  have hc := second_choose p (n+j) (2*j) (by omega)
  have hc' := second_choose p (n+j-1) (2*j) (by omega)
  unfold pair
  rw [show n+2*p+j=n+j+2*p by omega, show n+p+j=n+j+p by omega,
      show n+j+2*p-1=n+j-1+2*p by omega, show n+j+p-1=n+j-1+p by omega]
  linear_combination
    ((-1 : ZMod p)^(j+3) * (j.factorial : ZMod p) * falling p n j) * (hc+hc')

private lemma terms_mod_two (n j : ℕ) (hn : 3 ≤ n) (hj : j < 2) :
    (term (n+4) j : ZMod 2) = (term n j : ZMod 2) := by
  simp only [term, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  simp only [hneg, one_pow, one_mul]
  rw [show n+4-j=n-j+4 by omega, mod_two_choose _ 3 (by decide),
    show n+4+j=n+j+4 by omega, mod_two_choose _ (2*j) (by omega),
    show n+j+4-1=n+j-1+4 by omega, mod_two_choose _ (2*j) (by omega)]

private lemma main_mod (p n : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hn : 3 ≤ n) :
    (count n : ZMod p) + 2 * (count (n+p) : ZMod p) +
      (count (n+2*p) : ZMod p) = 0 := by
  by_cases hp2 : p = 2
  · subst p
    have he : (count (n+4) : ZMod 2) = (count n : ZMod 2) := by
      rw [cast_count 2 _ Nat.prime_two, cast_count 2 _ Nat.prime_two]
      apply sum_congr rfl
      intro j hj
      exact terms_mod_two n j hn (mem_range.mp hj)
    have hh : (2 : ZMod 2) = 0 := by decide
    simp only [show 2*2=4 by decide, he, hh, zero_mul, add_zero]
    rw [← two_mul, hh, zero_mul]
  · let : Fact p.Prime := ⟨hp⟩
    have h6 : (6 : ZMod p) ≠ 0 := by
      intro hz
      have hv : p ∣ (6 : ℕ) := (ZMod.natCast_eq_zero_iff 6 p).1 hz
      have hp23 : p ∣ 2 ∨ p ∣ 3 := (hp.dvd_mul).1 hv
      rcases hp23 with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
      · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h)
    have hx : (-1 : ZMod p)^p = -1 := (hp.odd_of_ne_two hp2).neg_one_pow
    have hs : (-1 : ZMod p)^(n+p) = -((-1 : ZMod p)^n) := by
      rw [pow_add, hx, mul_neg_one]
    have hs2 : (-1 : ZMod p)^(n+2*p) = (-1 : ZMod p)^n := by
      rw [pow_add, mul_comm 2 p, pow_mul, hx]
      ring
    have h0 := six_count p n hp
    have h1 := six_count p (n+p) hp
    have h2 := six_count p (n+2*p) hp
    rw [hs] at h1
    rw [hs2] at h2
    have hprod : (6 : ZMod p) * ((count n : ZMod p) + 2 * (count (n+p) : ZMod p) +
        (count (n+2*p) : ZMod p)) = 0 := by
      linear_combination h0 + 2*h1 + h2 + ((-1 : ZMod p)^n)*second_sum p n hn
    exact (mul_eq_zero.mp hprod).resolve_left h6

private lemma part1 :
    ∀ p : ℕ, p.Prime → p ≠ 3 → ∀ n : ℕ, 3 ≤ n →
      ∃ m : ℤ, OMA.S_oeis_a000159_c2.a n + 2 * OMA.S_oeis_a000159_c2.a (n + p) +
        OMA.S_oeis_a000159_c2.a (n + 2 * p) = p * m := by
  intro p hp hp3 n hn
  let t := count n + 2*count (n+p) + count (n+2*p)
  have hz : (t : ZMod p) = 0 := by
    simpa [t] using main_mod p n hp hp3 hn
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).1 hz
  refine ⟨m, ?_⟩
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hm
  rw [count_cast n hn, count_cast (n+p) (by omega), count_cast (n+2*p) (by omega)]
  dsimp only [t] at hq
  push_cast at hq
  exact hq

/-! ### Part 2: Ménage recurrence and exact reduction for `a(n)` via telescoping -/

private noncomputable def F (n j : ℕ) : ℚ :=
  if j ≤ n then
    (-1 : ℚ) ^ (n + j) * (((n + j).choose (2 * j) : ℚ) + ((n + j - 1).choose (2 * j) : ℚ)) *
      (j.factorial : ℚ)
  else 0

private noncomputable def M (n : ℕ) : ℚ :=
  ∑ j ∈ range (n + 1), F n j

private noncomputable def GM (n j : ℕ) : ℚ :=
  if j = 0 then 4 * (-1 : ℚ) ^ n
  else if j ≤ n then
    (-1 : ℚ) ^ (n + j + 1) * 2 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
      ((j - 1).factorial : ℚ) * ((n + j - 2).choose (2 * j - 2) : ℚ) / ((n : ℚ) + j - 2)
  else 0

private noncomputable def Ga (n j : ℕ) : ℚ :=
  if j = 0 then -(2 * (n : ℚ) ^ 2 - 18 * n + 36) * (-1 : ℚ) ^ n
  else if j ≤ n then
    (-1 : ℚ) ^ (n + j + 1) * (n : ℚ) * ((n : ℚ) - 1) *
      (-((j : ℚ) ^ 2) + (2 * (n : ℚ) - 5) * j - ((n : ℚ) - 3) * ((n : ℚ) - 6)) *
      ((j - 1).factorial : ℚ) * ((n + j - 2).choose (2 * j - 2) : ℚ)
  else 0

private lemma choose_eq_div_fact {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℚ) = (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) := by
  have hc : (a.choose b : ℚ) * ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) = (a.factorial : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial h
    exact_mod_cast (by linarith : a.choose b * (b.factorial * (a - b).factorial) = a.factorial)
  have hb : (b.factorial : ℚ) ≠ 0 := by positivity
  have hab : ((a - b).factorial : ℚ) ≠ 0 := by positivity
  field_simp [hb, hab]
  linarith

private lemma choose_three_rat (m : ℕ) :
    (m.choose 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := by
  by_cases hm : 3 ≤ m
  · have h := Nat.descFactorial_eq_factorial_mul_choose m 3
    have hdesc : m.descFactorial 3 = (m - 2) * (m - 1) * m := by
      simp [Nat.descFactorial_succ, mul_assoc]
    rw [hdesc] at h
    have hq : (((m - 2) * (m - 1) * m : ℕ) : ℚ) = 6 * (m.choose 3 : ℚ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_sub (by omega : 1 ≤ m)] at hq
    linarith
  · interval_cases m <;> simp [Nat.choose]

private lemma fact_succ_rat (k : ℕ) : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
  rw [Nat.factorial_succ]
  push_cast
  ring

private lemma F_eq_rat (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n) :
    F n j = (-1 : ℚ) ^ (n + j) * (2 * (n : ℚ)) * ((n + j - 1).factorial : ℚ) * (j.factorial : ℚ) /
      (((2 * j).factorial : ℚ) * ((n - j).factorial : ℚ)) := by
  simp only [F, hj, ↓reduceIte]
  rw [choose_eq_div_fact (by omega : 2 * j ≤ n + j)]
  have hsub1 : n + j - 2 * j = n - j := by omega
  rw [hsub1]
  have hfa : ((n + j).factorial : ℚ) = ((n : ℚ) + j) * ((n + j - 1).factorial : ℚ) := by
    have h1 : n + j = (n + j - 1) + 1 := by omega
    conv_lhs => rw [h1, fact_succ_rat]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n + j)]
    ring
  by_cases hjn : j = n
  · subst j
    have hlt : n + n - 1 < 2 * n := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, add_zero, hfa]
    have hpos1 : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
    have hpos2 : ((n - n).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hpos1, hpos2]
    ring
  · rw [choose_eq_div_fact (by omega : 2 * j ≤ n + j - 1)]
    have hsub2 : n + j - 1 - 2 * j = n - j - 1 := by omega
    rw [hsub2, hfa]
    have hfb : ((n - j).factorial : ℚ) = ((n : ℚ) - j) * ((n - j - 1).factorial : ℚ) := by
      have h1 : n - j = (n - j - 1) + 1 := by omega
      conv_lhs => rw [h1, fact_succ_rat]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n - j), Nat.cast_sub (by omega : j ≤ n)]
      ring
    rw [hfb]
    have hpos1 : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
    have hpos2 : ((n - j - 1).factorial : ℚ) ≠ 0 := by positivity
    have hnz : (n : ℚ) - j ≠ 0 := by
      have : (j : ℚ) < n := by exact_mod_cast (by omega : j < n)
      linarith
    field_simp [hpos1, hpos2, hnz]
    ring

private lemma GM_step (n j : ℕ) (hn : 4 ≤ n) (hj : j ≤ n) :
    ((n : ℚ) - 2) * F n j - (n : ℚ) * ((n : ℚ) - 2) * F (n - 1) j - (n : ℚ) * F (n - 2) j =
      GM n (j + 1) - GM n j := by
  by_cases hj0 : j = 0
  · subst hj0
    simp only [F, GM, Nat.zero_le, ↓reduceIte, Nat.add_zero, Nat.mul_zero, Nat.choose_zero_right,
      Nat.factorial_zero, Nat.cast_one, mul_one, show (1 : ℕ) ≠ 0 by omega,
      show (1 : ℕ) ≤ n by omega, show 1 - 1 = 0 by rfl]
    have hp1 : (-1 : ℚ) ^ (n - 1) = -(-1 : ℚ) ^ n := by
      have h : n = (n - 1) + 1 := by omega
      conv_rhs => rw [h, pow_succ]
      ring
    have hp2 : (-1 : ℚ) ^ (n - 2) = (-1 : ℚ) ^ n := by
      have h : n = (n - 2) + 2 := by omega
      conv_rhs => rw [h, pow_add]
      ring
    have hp3 : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
      rw [pow_add]; ring
    rw [hp1, hp2, hp3]
    push_cast
    set d0 : ℚ := (n : ℚ) + 1 - 2
    have hd0 : d0 ≠ 0 := by
      have : (4 : ℚ) ≤ n := by exact_mod_cast hn
      simp only [d0]; linarith
    change _ = _ / d0 - _
    field_simp [hd0]
    simp only [d0]
    ring
  · have hj1 : 1 ≤ j := by omega
    set d1 : ℚ := 2 * (j : ℚ) - 1
    set d2 : ℚ := (n : ℚ) + j - 2
    set d3 : ℚ := (n : ℚ) + j - 1
    have hd1 : d1 ≠ 0 := by
      have : (1 : ℚ) ≤ j := by exact_mod_cast hj1
      simp only [d1]; linarith
    have hd2 : d2 ≠ 0 := by
      have : (4 : ℚ) ≤ n := by exact_mod_cast hn
      simp only [d2]; linarith
    have hd3 : d3 ≠ 0 := by
      have : (4 : ℚ) ≤ n := by exact_mod_cast hn
      simp only [d3]; linarith
    have hGMj : GM n j = (-1 : ℚ) ^ (n + j + 1) * 2 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
        ((j - 1).factorial : ℚ) * ((n + j - 2).factorial : ℚ) /
        (((2 * j - 2).factorial : ℚ) * ((n - j).factorial : ℚ) * d2) := by
      simp only [GM, hj0, hj, ↓reduceIte]
      rw [choose_eq_div_fact (by omega : 2 * j - 2 ≤ n + j - 2),
        show n + j - 2 - (2 * j - 2) = n - j by omega]
      change _ / d2 = _
      have hpa : ((2 * j - 2).factorial : ℚ) ≠ 0 := by positivity
      have hpb : ((n - j).factorial : ℚ) ≠ 0 := by positivity
      field_simp [hpa, hpb, hd2]
    have hGMj1 : GM n (j + 1) =
        if j + 1 ≤ n then
          (-1 : ℚ) ^ (n + j + 2) * 2 * (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) *
            (j.factorial : ℚ) * ((n + j - 1).factorial : ℚ) /
            (((2 * j).factorial : ℚ) * ((n - j - 1).factorial : ℚ) * d3)
        else 0 := by
      simp only [GM, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with hle
      · rw [show j + 1 - 1 = j by omega, show n + (j + 1) - 2 = n + j - 1 by omega,
          show 2 * (j + 1) - 2 = 2 * j by omega, show n + (j + 1) + 1 = n + j + 2 by omega,
          choose_eq_div_fact (by omega : 2 * j ≤ n + j - 1),
          show n + j - 1 - 2 * j = n - j - 1 by omega]
        push_cast
        have hd3' : (n : ℚ) + ((j : ℚ) + 1) - 2 = d3 := by simp only [d3]; ring
        rw [hd3']
        have hpa : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
        have hpb : ((n - j - 1).factorial : ℚ) ≠ 0 := by positivity
        field_simp [hpa, hpb, hd3]
      · rfl
    have hFn := F_eq_rat n j (by omega) hj
    have hfj : (j.factorial : ℚ) = (j : ℚ) * ((j - 1).factorial : ℚ) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, fact_succ_rat]
      push_cast [Nat.cast_sub hj1]; ring
    have hf2j : ((2 * j).factorial : ℚ) = (2 * (j : ℚ)) * d1 * ((2 * j - 2).factorial : ℚ) := by
      have h1 : 2 * j = (2 * j - 2) + 1 + 1 := by omega
      conv_lhs => rw [h1, fact_succ_rat, fact_succ_rat]
      push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * j)]; simp only [d1]; ring
    have hfnj1 : ((n + j - 1).factorial : ℚ) = d3 * ((n + j - 2).factorial : ℚ) := by
      conv_lhs => rw [show n + j - 1 = (n + j - 2) + 1 by omega, fact_succ_rat]
      push_cast [Nat.cast_sub (by omega : 2 ≤ n + j)]; simp only [d3]; ring
    have hfnj2 : ((n + j - 2).factorial : ℚ) = d2 * ((n + j - 3).factorial : ℚ) := by
      conv_lhs => rw [show n + j - 2 = (n + j - 3) + 1 by omega, fact_succ_rat]
      push_cast [Nat.cast_sub (by omega : 3 ≤ n + j)]; simp only [d2]; ring
    have hpos_2j2 : ((2 * j - 2).factorial : ℚ) ≠ 0 := by positivity
    have hnz_j : (j : ℚ) ≠ 0 := by positivity
    by_cases hjn : j = n
    · subst hjn
      have h1 : F (j - 1) j = 0 := by simp [F, show ¬ (j ≤ j - 1) by omega]
      have h2 : F (j - 2) j = 0 := by simp [F, show ¬ (j ≤ j - 2) by omega]
      rw [hFn, h1, h2, hGMj, hGMj1]
      simp only [show ¬ (j + 1 ≤ j) by omega, ↓reduceIte, mul_zero, sub_zero, zero_sub]
      rw [hfj, hf2j, hfnj1, hfnj2]
      have hp : (-1 : ℚ) ^ (j + j + 1) = -(-1 : ℚ) ^ (j + j) := by rw [pow_succ]; ring
      rw [hp]
      have hpos0 : ((j - j).factorial : ℚ) ≠ 0 := by positivity
      field_simp [hpos_2j2, hpos0, hnz_j, hd1, hd2]
      simp only [d1, d2, d3]; ring
    · by_cases hjn1 : j = n - 1
      · have hn_eq : n = j + 1 := by omega
        have h1 : F (n - 1) j = (-1 : ℚ) ^ (n - 1 + j) * (2 * ((n - 1 : ℕ) : ℚ)) *
            ((n - 1 + j - 1).factorial : ℚ) * (j.factorial : ℚ) /
            (((2 * j).factorial : ℚ) * ((n - 1 - j).factorial : ℚ)) := F_eq_rat (n - 1) j (by omega) (by omega)
        have h2 : F (n - 2) j = 0 := by simp [F, show ¬ (j ≤ n - 2) by omega]
        rw [hFn, h1, h2, hGMj, hGMj1]
        simp only [show j + 1 ≤ n by omega, ↓reduceIte, mul_zero, sub_zero]
        rw [show n - 1 + j - 1 = n + j - 2 by omega, show n - 1 - j = n - j - 1 by omega]
        set s1 : ℚ := (n : ℚ) - j
        have hs1 : s1 ≠ 0 := by
          have : (j : ℚ) < n := by exact_mod_cast (by omega : j < n)
          simp only [s1]; linarith
        have hfsub : ((n - j).factorial : ℚ) = s1 * ((n - j - 1).factorial : ℚ) := by
          conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega, fact_succ_rat]
          push_cast [Nat.cast_sub (by omega : 1 ≤ n - j), Nat.cast_sub hj]; simp only [s1]; ring
        rw [hfj, hf2j, hfnj1, hfnj2, hfsub]
        have hp1 : (-1 : ℚ) ^ (n - 1 + j) = -(-1 : ℚ) ^ (n + j) := by
          rw [show n + j = (n - 1 + j) + 1 by omega, pow_succ]; ring
        have hp2 : (-1 : ℚ) ^ (n + j + 1) = -(-1 : ℚ) ^ (n + j) := by rw [pow_succ]; ring
        have hp3 : (-1 : ℚ) ^ (n + j + 2) = (-1 : ℚ) ^ (n + j) := by rw [pow_add]; ring
        rw [hp1, hp2, hp3]
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
        have hpos_sub : ((n - j - 1).factorial : ℚ) ≠ 0 := by positivity
        have hneq : (n : ℚ) = j + 1 := by exact_mod_cast hn_eq
        field_simp [hpos_2j2, hpos_sub, hnz_j, hd1, hd2, hd3, hs1]
        simp only [d1, d2, d3, s1]
        rw [hneq]
        ring
      · have hjle2 : j ≤ n - 2 := by omega
        have h1 := F_eq_rat (n - 1) j (by omega) (by omega)
        have h2 := F_eq_rat (n - 2) j (by omega) hjle2
        rw [hFn, h1, h2, hGMj, hGMj1]
        simp only [show j + 1 ≤ n by omega, ↓reduceIte]
        rw [show n - 1 + j - 1 = n + j - 2 by omega, show n - 1 - j = n - j - 1 by omega,
          show n - 2 + j - 1 = n + j - 3 by omega, show n - 2 - j = n - j - 2 by omega]
        set s1 : ℚ := (n : ℚ) - j
        set s2 : ℚ := (n : ℚ) - j - 1
        have hs1 : s1 ≠ 0 := by
          have : (j : ℚ) < n := by exact_mod_cast (by omega : j < n)
          simp only [s1]; linarith
        have hs2 : s2 ≠ 0 := by
          have : (j : ℚ) + 1 < n := by exact_mod_cast (by omega : j + 1 < n)
          simp only [s2]; linarith
        have hfsub1 : ((n - j).factorial : ℚ) = s1 * ((n - j - 1).factorial : ℚ) := by
          conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega, fact_succ_rat]
          push_cast [Nat.cast_sub (by omega : 1 ≤ n - j), Nat.cast_sub hj]; simp only [s1]; ring
        have hfsub2 : ((n - j - 1).factorial : ℚ) = s2 * ((n - j - 2).factorial : ℚ) := by
          conv_lhs => rw [show n - j - 1 = (n - j - 2) + 1 by omega, fact_succ_rat]
          push_cast [Nat.cast_sub (by omega : 2 ≤ n - j), Nat.cast_sub hj]; simp only [s2]; ring
        rw [hfj, hf2j, hfnj1, hfnj2, hfsub1, hfsub2]
        have hp1 : (-1 : ℚ) ^ (n - 1 + j) = -(-1 : ℚ) ^ (n + j) := by
          rw [show n + j = (n - 1 + j) + 1 by omega, pow_succ]; ring
        have hp2 : (-1 : ℚ) ^ (n - 2 + j) = (-1 : ℚ) ^ (n + j) := by
          rw [show n + j = (n - 2 + j) + 2 by omega, pow_add]; ring
        have hp3 : (-1 : ℚ) ^ (n + j + 1) = -(-1 : ℚ) ^ (n + j) := by rw [pow_succ]; ring
        have hp4 : (-1 : ℚ) ^ (n + j + 2) = (-1 : ℚ) ^ (n + j) := by rw [pow_add]; ring
        rw [hp1, hp2, hp3, hp4]
        push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
        have hpos_sub2 : ((n - j - 2).factorial : ℚ) ≠ 0 := by positivity
        field_simp [hpos_2j2, hpos_sub2, hnz_j, hd1, hd2, hd3, hs1, hs2]
        simp only [d1, d2, d3, s1, s2]
        ring

private lemma M_rec (n : ℕ) (hn : 4 ≤ n) :
    ((n : ℚ) - 2) * M n = (n : ℚ) * ((n : ℚ) - 2) * M (n - 1) + (n : ℚ) * M (n - 2) -
      4 * (-1 : ℚ) ^ n := by
  have hM1 : M (n - 1) = ∑ j ∈ range (n + 1), F (n - 1) j := by
    unfold M
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    simp only [Finset.mem_range] at hj
    simp [F, show ¬ (j ≤ n - 1) by omega]
  have hM2 : M (n - 2) = ∑ j ∈ range (n + 1), F (n - 2) j := by
    unfold M
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    simp only [Finset.mem_range] at hj
    simp [F, show ¬ (j ≤ n - 2) by omega]
  have htel : ∑ j ∈ range (n + 1),
      (((n : ℚ) - 2) * F n j - (n : ℚ) * ((n : ℚ) - 2) * F (n - 1) j - (n : ℚ) * F (n - 2) j) =
      GM n (n + 1) - GM n 0 := by
    rw [← Finset.sum_range_sub (GM n) (n + 1)]
    refine Finset.sum_congr rfl fun j hj => GM_step n j hn (by simpa [Finset.mem_range] using hj)
  have hGMtop : GM n (n + 1) = 0 := by simp [GM]
  have hGM0 : GM n 0 = 4 * (-1 : ℚ) ^ n := by simp [GM]
  rw [hGMtop, hGM0] at htel
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at htel
  rw [← hM1, ← hM2] at htel
  change ((n : ℚ) - 2) * M n - (n : ℚ) * ((n : ℚ) - 2) * M (n - 1) - (n : ℚ) * M (n - 2) =
    0 - 4 * (-1 : ℚ) ^ n at htel
  linarith

private lemma Ga_step (n j : ℕ) (hn : 3 ≤ n) (hj : j ≤ n) :
    3 * ((n : ℚ) - 1) * (term n j : ℚ) -
      (-4 * (n : ℚ) ^ 2 + 22 * n - 18) * F n j -
      (4 * (n : ℚ) ^ 3 - 18 * n ^ 2 + 24 * n) * F (n - 1) j =
      Ga n (j + 1) - Ga n j := by
  have hterm : (term n j : ℚ) = -(((n - j).choose 3 : ℚ)) * F n j := by
    simp only [term, F, hj, ↓reduceIte]
    push_cast
    rw [show n + j + 3 = (n + j) + 3 by omega, pow_add]
    ring
  rw [hterm, choose_three_rat (n - j)]
  push_cast [Nat.cast_sub hj]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [F, Ga, Nat.zero_le, ↓reduceIte, Nat.add_zero, Nat.mul_zero, Nat.choose_zero_right,
      Nat.factorial_zero, Nat.cast_one, mul_one, show (1 : ℕ) ≠ 0 by omega,
      show (1 : ℕ) ≤ n by omega, show 1 - 1 = 0 by rfl]
    have hp1 : (-1 : ℚ) ^ (n - 1) = -(-1 : ℚ) ^ n := by
      have h : n = (n - 1) + 1 := by omega
      conv_rhs => rw [h, pow_succ]; ring
    have hp2 : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by rw [pow_add]; ring
    rw [hp1, hp2]
    push_cast
    ring
  · have hj1 : 1 ≤ j := by omega
    have hGaj : Ga n j = (-1 : ℚ) ^ (n + j + 1) * (n : ℚ) * ((n : ℚ) - 1) *
        (-((j : ℚ) ^ 2) + (2 * (n : ℚ) - 5) * j - ((n : ℚ) - 3) * ((n : ℚ) - 6)) *
        ((j - 1).factorial : ℚ) * ((n + j - 2).factorial : ℚ) /
        (((2 * j - 2).factorial : ℚ) * ((n - j).factorial : ℚ)) := by
      simp only [Ga, hj0, hj, ↓reduceIte]
      rw [choose_eq_div_fact (by omega : 2 * j - 2 ≤ n + j - 2),
        show n + j - 2 - (2 * j - 2) = n - j by omega]
      ring
    have hGaj1 : Ga n (j + 1) =
        if j + 1 ≤ n then
          (-1 : ℚ) ^ (n + j + 2) * (n : ℚ) * ((n : ℚ) - 1) *
            (-(((j : ℚ) + 1) ^ 2) + (2 * (n : ℚ) - 5) * ((j : ℚ) + 1) - ((n : ℚ) - 3) * ((n : ℚ) - 6)) *
            (j.factorial : ℚ) * ((n + j - 1).factorial : ℚ) /
            (((2 * j).factorial : ℚ) * ((n - j - 1).factorial : ℚ))
        else 0 := by
      simp only [Ga, Nat.succ_ne_zero, ↓reduceIte]
      split_ifs with hle
      · rw [show j + 1 - 1 = j by omega, show n + (j + 1) - 2 = n + j - 1 by omega,
          show 2 * (j + 1) - 2 = 2 * j by omega,
          choose_eq_div_fact (by omega : 2 * j ≤ n + j - 1),
          show n + j - 1 - 2 * j = n - j - 1 by omega]
        push_cast
        ring
      · rfl
    have hFn := F_eq_rat n j (by omega) hj
    have hfj : (j.factorial : ℚ) = (j : ℚ) * ((j - 1).factorial : ℚ) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, fact_succ_rat]
      push_cast [Nat.cast_sub hj1]; ring
    set d : ℚ := 2 * (j : ℚ) - 1
    have hd : d ≠ 0 := by
      have : (1 : ℚ) ≤ j := by exact_mod_cast hj1
      simp only [d]; linarith
    have hf2j : ((2 * j).factorial : ℚ) = (2 * (j : ℚ)) * d * ((2 * j - 2).factorial : ℚ) := by
      have h1 : 2 * j = (2 * j - 2) + 1 + 1 := by omega
      conv_lhs => rw [h1, fact_succ_rat, fact_succ_rat]
      push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * j)]; simp only [d]; ring
    have hfnj1 : ((n + j - 1).factorial : ℚ) = ((n : ℚ) + j - 1) * ((n + j - 2).factorial : ℚ) := by
      conv_lhs => rw [show n + j - 1 = (n + j - 2) + 1 by omega, fact_succ_rat]
      push_cast [Nat.cast_sub (by omega : 2 ≤ n + j)]; ring
    have hpos_2j2 : ((2 * j - 2).factorial : ℚ) ≠ 0 := by positivity
    have hnz_j : (j : ℚ) ≠ 0 := by positivity
    by_cases hjn : j = n
    · subst hjn
      have h1 : F (j - 1) j = 0 := by simp [F, show ¬ (j ≤ j - 1) by omega]
      rw [hFn, h1, hGaj, hGaj1]
      simp only [show ¬ (j + 1 ≤ j) by omega, ↓reduceIte, mul_zero, sub_zero, zero_sub]
      rw [hfj, hf2j, hfnj1]
      have hp : (-1 : ℚ) ^ (j + j + 1) = -(-1 : ℚ) ^ (j + j) := by rw [pow_succ]; ring
      rw [hp]
      have hpos0 : ((j - j).factorial : ℚ) ≠ 0 := by positivity
      field_simp [hpos_2j2, hpos0, hnz_j, hd]
      simp only [d]; ring
    · have h1 := F_eq_rat (n - 1) j (by omega) (by omega)
      rw [hFn, h1, hGaj, hGaj1]
      simp only [show j + 1 ≤ n by omega, ↓reduceIte]
      rw [show n - 1 + j - 1 = n + j - 2 by omega, show n - 1 - j = n - j - 1 by omega]
      have hfsub : ((n - j).factorial : ℚ) = ((n : ℚ) - j) * ((n - j - 1).factorial : ℚ) := by
        conv_lhs => rw [show n - j = (n - j - 1) + 1 by omega, fact_succ_rat]
        push_cast [Nat.cast_sub (by omega : 1 ≤ n - j), Nat.cast_sub hj]; ring
      rw [hfj, hf2j, hfnj1, hfsub]
      have hp1 : (-1 : ℚ) ^ (n - 1 + j) = -(-1 : ℚ) ^ (n + j) := by
        rw [show n + j = (n - 1 + j) + 1 by omega, pow_succ]; ring
      have hp2 : (-1 : ℚ) ^ (n + j + 1) = -(-1 : ℚ) ^ (n + j) := by rw [pow_succ]; ring
      have hp3 : (-1 : ℚ) ^ (n + j + 2) = (-1 : ℚ) ^ (n + j) := by rw [pow_add]; ring
      rw [hp1, hp2, hp3]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      have hpos_sub : ((n - j - 1).factorial : ℚ) ≠ 0 := by positivity
      have hnz_sub : (n : ℚ) - j ≠ 0 := by
        have : (j : ℚ) < n := by exact_mod_cast (by omega : j < n)
        linarith
      field_simp [hpos_2j2, hpos_sub, hnz_j, hd, hnz_sub]
      simp only [d]; ring

private lemma a_from_M (n : ℕ) (hn : 3 ≤ n) :
    3 * ((n : ℚ) - 1) * OMA.S_oeis_a000159_c2.a n =
      (-4 * (n : ℚ) ^ 2 + 22 * n - 18) * M n +
      (4 * (n : ℚ) ^ 3 - 18 * n ^ 2 + 24 * n) * M (n - 1) +
      (2 * (n : ℚ) ^ 2 - 18 * n + 36) * (-1 : ℚ) ^ n := by
  rw [count_cast n hn]
  have hM1 : M (n - 1) = ∑ j ∈ range (n + 1), F (n - 1) j := by
    unfold M
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    simp only [Finset.mem_range] at hj
    simp [F, show ¬ (j ≤ n - 1) by omega]
  have htel : ∑ j ∈ range (n + 1),
      (3 * ((n : ℚ) - 1) * (term n j : ℚ) -
        (-4 * (n : ℚ) ^ 2 + 22 * n - 18) * F n j -
        (4 * (n : ℚ) ^ 3 - 18 * n ^ 2 + 24 * n) * F (n - 1) j) =
      Ga n (n + 1) - Ga n 0 := by
    rw [← Finset.sum_range_sub (Ga n) (n + 1)]
    refine Finset.sum_congr rfl fun j hj => Ga_step n j hn (by simpa [Finset.mem_range] using hj)
  have hGat : Ga n (n + 1) = 0 := by simp [Ga]
  have hGa0 : Ga n 0 = -(2 * (n : ℚ) ^ 2 - 18 * n + 36) * (-1 : ℚ) ^ n := by simp [Ga]
  rw [hGat, hGa0] at htel
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at htel
  rw [← hM1] at htel
  have hcnt : (count n : ℚ) = ∑ j ∈ range (n + 1), (term n j : ℚ) := by
    unfold count; push_cast; rfl
  rw [← hcnt] at htel
  change 3 * ((n : ℚ) - 1) * (count n : ℚ) - (-4 * (n : ℚ) ^ 2 + 22 * n - 18) * M n -
    (4 * (n : ℚ) ^ 3 - 18 * n ^ 2 + 24 * n) * M (n - 1) =
    0 - -(2 * (n : ℚ) ^ 2 - 18 * n + 36) * (-1 : ℚ) ^ n at htel
  linarith

private lemma part2 :
    ∀ n : ℕ, 9 ≤ n →
      2 * (-252307 * (n : ℚ) + 1041077) * OMA.S_oeis_a000159_c2.a n +
      (504614 * (n : ℚ) ^ 2 - 3362985 * n + 5118150) * OMA.S_oeis_a000159_c2.a (n - 1) +
      (1280831 * (n : ℚ) ^ 2 - 7397886 * n + 6461565) * OMA.S_oeis_a000159_c2.a (n - 2) +
      (746598 * (n : ℚ) ^ 2 - 2913543 * n - 1336090) * OMA.S_oeis_a000159_c2.a (n - 3) +
      (-405481 * (n : ℚ) ^ 2 + 6175011 * n - 15469320) * OMA.S_oeis_a000159_c2.a (n - 4) +
      (-375862 * (n : ℚ) ^ 2 + 4098537 * n - 8846430) * OMA.S_oeis_a000159_c2.a (n - 5) +
      2 * (-187931 * (n : ℚ) + 560630) * OMA.S_oeis_a000159_c2.a (n - 6) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [show k + 9 - 1 = k + 8 by omega, show k + 9 - 2 = k + 7 by omega,
    show k + 9 - 3 = k + 6 by omega, show k + 9 - 4 = k + 5 by omega,
    show k + 9 - 5 = k + 4 by omega, show k + 9 - 6 = k + 3 by omega]
  have ha3 := a_from_M (k + 3) (by omega)
  have ha4 := a_from_M (k + 4) (by omega)
  have ha5 := a_from_M (k + 5) (by omega)
  have ha6 := a_from_M (k + 6) (by omega)
  have ha7 := a_from_M (k + 7) (by omega)
  have ha8 := a_from_M (k + 8) (by omega)
  have ha9 := a_from_M (k + 9) (by omega)
  have hM4 := M_rec (k + 4) (by omega)
  have hM5 := M_rec (k + 5) (by omega)
  have hM6 := M_rec (k + 6) (by omega)
  have hM7 := M_rec (k + 7) (by omega)
  have hM8 := M_rec (k + 8) (by omega)
  have hM9 := M_rec (k + 9) (by omega)
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 4 - 1 = k + 3 by omega,
    show k + 5 - 1 = k + 4 by omega, show k + 6 - 1 = k + 5 by omega,
    show k + 7 - 1 = k + 6 by omega, show k + 8 - 1 = k + 7 by omega,
    show k + 9 - 1 = k + 8 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 5 - 2 = k + 3 by omega, show k + 6 - 2 = k + 4 by omega,
    show k + 7 - 2 = k + 5 by omega, show k + 8 - 2 = k + 6 by omega,
    show k + 9 - 2 = k + 7 by omega, pow_add, Nat.cast_add, Nat.cast_ofNat] at *
  set q : ℚ := (k : ℚ)
  have hD : 3 * (q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 7) * (q + 8) ≠ 0 := by
    positivity
  apply mul_left_cancel₀ hD
  rw [mul_zero]
  let ca9 : ℚ := (2 * (-252307 * (q + 9) + 1041077)) * ((q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 7))
  let ca8 : ℚ := (504614 * (q + 9) ^ 2 - 3362985 * (q + 9) + 5118150) * ((q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 8))
  let ca7 : ℚ := (1280831 * (q + 9) ^ 2 - 7397886 * (q + 9) + 6461565) * ((q + 2) * (q + 3) * (q + 4) * (q + 5) * (q + 7) * (q + 8))
  let ca6 : ℚ := (746598 * (q + 9) ^ 2 - 2913543 * (q + 9) - 1336090) * ((q + 2) * (q + 3) * (q + 4) * (q + 6) * (q + 7) * (q + 8))
  let ca5 : ℚ := (-405481 * (q + 9) ^ 2 + 6175011 * (q + 9) - 15469320) * ((q + 2) * (q + 3) * (q + 5) * (q + 6) * (q + 7) * (q + 8))
  let ca4 : ℚ := (-375862 * (q + 9) ^ 2 + 4098537 * (q + 9) - 8846430) * ((q + 2) * (q + 4) * (q + 5) * (q + 6) * (q + 7) * (q + 8))
  let ca3 : ℚ := (2 * (-187931 * (q + 9) + 560630)) * ((q + 3) * (q + 4) * (q + 5) * (q + 6) * (q + 7) * (q + 8))
  let cm9 : ℚ := 254987688960 + 510587920512 * q + 434896713504 * q ^ 2 + 206424808912 * q ^ 3 +
    59852925944 * q ^ 4 + 10873083508 * q ^ 5 + 1209857456 * q ^ 6 + 75437308 * q ^ 7 +
    2018456 * q ^ 8
  let cm8 : ℚ := -2260309584960 - 4690753731552 * q - 4206794301612 * q ^ 2 - 2149406606830 * q ^ 3 -
    692072087668 * q ^ 4 - 146070843120 * q ^ 5 - 20257825360 * q ^ 6 - 1783186698 * q ^ 7 -
    90498544 * q ^ 8 - 2018456 * q ^ 9
  let cm7 : ℚ := -5048786778624 - 10752112656576 * q - 9906557878128 * q ^ 2 - 5197085977992 * q ^ 3 -
    1713870282300 * q ^ 4 - 368838421690 * q ^ 5 - 51832318882 * q ^ 6 - 4588274898 * q ^ 7 -
    232241186 * q ^ 8 - 5123324 * q ^ 9
  let cm6 : ℚ := -2460263057280 - 5437544381616 * q - 5208097595832 * q ^ 2 - 2836345220840 * q ^ 3 -
    966475763716 * q ^ 4 - 213330513824 * q ^ 5 - 30471246856 * q ^ 6 - 2715210992 * q ^ 7 -
    137021692 * q ^ 8 - 2986392 * q ^ 9
  let cm5 : ℚ := 194796370944 + 534941856384 * q + 639588601440 * q ^ 2 + 437236884320 * q ^ 3 +
    187415567072 * q ^ 4 + 51836373792 * q ^ 5 + 9198486410 * q ^ 6 + 1007457480 * q ^ 7 +
    61815434 * q ^ 8 + 1621924 * q ^ 9
  let cm4 : ℚ := 205163098560 + 506217569112 * q + 622433614500 * q ^ 2 + 446688508224 * q ^ 3 +
    196423657860 * q ^ 4 + 54266259440 * q ^ 5 + 9439901420 * q ^ 6 + 1002895776 * q ^ 7 +
    59411500 * q ^ 8 + 1503448 * q ^ 9
  linear_combination ca9 * ha9 + ca8 * ha8 + ca7 * ha7 + ca6 * ha6 + ca5 * ha5 + ca4 * ha4 +
    ca3 * ha3 + cm9 * hM9 + cm8 * hM8 + cm7 * hM7 + cm6 * hM6 + cm5 * hM5 + cm4 * hM4

end OMA_A000159_C2

theorem OMA.solution : type_of% @OMA.S_oeis_a000159_c2.main :=
  ⟨OMA_A000159_C2.part1, OMA_A000159_C2.part2⟩
