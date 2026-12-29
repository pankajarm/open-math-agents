import OMAStatements.S_oeis_a392059_c2

/-!
Proof. Write f_j(z) = z(z-1)...(z-j+1) and D_j(x) = f_j(x + k i) - f_j(x).

Every period is a multiple of 2 a(n). Since f_{j+1}(z+1) - f_{j+1}(z) = (j+1) f_j(z), a period
for n is a period for every j ≤ n, and at x = 0 this gives j! (1+i) | f_j(k i) = k i times the
product of (k i - t), 1 ≤ t < j. For a prime p = 3 mod 4 and j = p^(e+1) ≤ n with p^e | k: each
t < j is p^v t' with v ≤ e and p not dividing t', so t' (k i - t) = t u_t with u_t = (k/p^v) i
- t' not divisible by p; multiplying over t and cancelling (j-1)! leaves j (1+i) | k i U with
p not dividing U (p is prime in the Gaussian integers), so p^(e+1) | k. For 2 and j = 2^e ≤ n
with 2^e | k the same cofactors have re + im odd, such elements are closed under products and
are not multiples of 1 + i, and cancelling 2^e leaves 1 + i | (k/2^e) i U, so k/2^e is even.

Every positive multiple of 2 a(n) is a period. By induction on j and on x (both directions)
it is enough that j! (1+i) | f_j(k i) for 1 ≤ j ≤ n. Split each t ≤ j as g_t h_t, g_t made of
2 and the primes 3 mod 4, h_t of the primes 1 mod 4. Then g_t | a(n) | k, so g_t | k i - t for
t < j and g_j (1+i) | k i, which gives the product of the g_t times 1 + i. For H, the product
of the h_t, there is N with H | N^2 + 1 (a square root of -1 modulo p lifted by p-th powers,
and simultaneous congruences for coprime moduli), so H | (i - N)(i - N'), N' = N (H - 1). Modulo i - N the
value f_j(k i) is f_j(k N), a multiple of j!, so gcd(H, i - N) divides f_j(k i), likewise
gcd(H, i - N'); the two gcds are coprime because a common divisor divides 2 and H, and their
product is a multiple of H. Finally H is coprime to the first part.
-/

namespace OMA.S_oeis_a392059_c2

open Finset


/-- Short name for the Gaussian integer `i` of the statement. -/
abbrev ι : GaussianInt := imaginaryUnit

lemma hι : ι * ι = (-1 : GaussianInt) := by
  ext <;> simp [imaginaryUnit]

lemma falling_succ (z : GaussianInt) (n : ℕ) : falling z (n + 1) = falling z n * (z - n) := by
  unfold falling
  rw [prod_range_succ]

lemma falling_shift (z : GaussianInt) (n : ℕ) : falling (z + 1) (n + 1) = (z + 1) * falling z n := by
  unfold falling
  rw [prod_range_succ', mul_comm]
  congr 1
  · push_cast; ring
  · exact prod_congr rfl fun j _ => by push_cast; ring

lemma falling_diff (z : GaussianInt) (n : ℕ) :
    falling (z + 1) (n + 1) - falling z (n + 1) = (n + 1) * falling z n := by
  rw [falling_shift, falling_succ]; ring

lemma falling_zero (j : ℕ) (hj : 1 ≤ j) : falling (0 : GaussianInt) j = 0 := by
  unfold falling
  exact prod_eq_zero (mem_range.mpr hj) (by simp)

/-- The difference whose divisibility defines a period. -/
def D (k : ℕ) (n : ℕ) (x : ℤ) : GaussianInt := falling ((x : GaussianInt) + (k : GaussianInt) * ι) n - falling (x : GaussianInt) n

lemma D_diff (k n : ℕ) (x : ℤ) : D k (n + 1) (x + 1) - D k (n + 1) x = (n + 1) * D k n x := by
  unfold D
  have h1 := falling_diff ((x : GaussianInt) + (k : GaussianInt) * ι) n
  have h2 := falling_diff (x : GaussianInt) n
  push_cast
  rw [show (x : GaussianInt) + 1 + (k : GaussianInt) * ι = (x : GaussianInt) + (k : GaussianInt) * ι + 1 by ring]
  linear_combination h1 - h2

lemma period_pred (n k : ℕ) (h : IsPeriod (n + 1) k) : IsPeriod n k := by
  refine ⟨h.1, fun x => ?_⟩
  have h1 := h.2 (x + 1)
  have h2 := h.2 x
  have h3 := dvd_sub h1 h2
  have e := D_diff k n x
  unfold D at e
  rw [e, Nat.factorial_succ] at h3
  have hne : ((n : GaussianInt) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast at h3
  rw [mul_assoc] at h3
  exact (mul_dvd_mul_iff_left hne).mp h3

lemma period_le (n k : ℕ) (h : IsPeriod n k) : ∀ j, j ≤ n → IsPeriod j k := by
  induction n with
  | zero => intro j hj; rw [Nat.le_zero.mp hj]; exact h
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with h' | h'
    · exact ih (period_pred n k h) j (by omega)
    · rw [le_antisymm hj h']; exact h

lemma period_at_zero (n k j : ℕ) (h : IsPeriod n k) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (j.factorial : GaussianInt) * (1 + ι) ∣ falling ((k : GaussianInt) * ι) j := by
  have h1 := (period_le n k h j hjn).2 0
  simpa [falling_zero j hj1] using h1

/-! ### Necessity -/

lemma natCast_dvd_re (p : ℕ) (u : GaussianInt) (h : (p : GaussianInt) ∣ u) : (p : ℤ) ∣ u.re := by
  have h' : ((p : ℤ) : GaussianInt) ∣ u := by exact_mod_cast h
  exact ((Zsqrtd.intCast_dvd _ _).mp h').1

lemma natCast_dvd_natCast (m k : ℕ) (h : (m : GaussianInt) ∣ (k : GaussianInt)) : m ∣ k := by
  have h' : ((m : ℤ) : GaussianInt) ∣ ((k : ℤ) : GaussianInt) := by simpa using h
  exact Int.natCast_dvd_natCast.mp ((Zsqrtd.intCast_dvd_intCast _ _).mp h')

/-- From divisibility of the falling factorial at `k i` by `j! (1 + i)` to a statement
without the factorial, given cofactors for the terms `1 ≤ t < j`. -/
lemma strip (k j : ℕ) (hj : 1 ≤ j) (w : ℕ → ℕ) (u : ℕ → GaussianInt)
    (hw : ∀ t ∈ Ico 1 j, (w t : GaussianInt) * ((k : GaussianInt) * ι - t) = t * u t)
    (h : (j.factorial : GaussianInt) * (1 + ι) ∣ falling ((k : GaussianInt) * ι) j) :
    (j : GaussianInt) * (1 + ι) ∣ (k : GaussianInt) * (ι * ∏ t ∈ Ico 1 j, u t) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hf : falling ((k : GaussianInt) * ι) (m + 1)
      = (k : GaussianInt) * ι * ∏ t ∈ Ico 1 (m + 1), ((k : GaussianInt) * ι - t) := by
    unfold falling
    rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot (Nat.succ_pos m)]
    simp
  have hfac : ((m + 1).factorial : GaussianInt) = ((m + 1 : ℕ) : GaussianInt) * ∏ t ∈ Ico 1 (m + 1), (t : GaussianInt) := by
    rw [Nat.factorial_succ, ← prod_Ico_id_eq_factorial m]
    push_cast
    ring
  have hprod : (∏ t ∈ Ico 1 (m + 1), (w t : GaussianInt)) * ∏ t ∈ Ico 1 (m + 1), ((k : GaussianInt) * ι - t)
      = (∏ t ∈ Ico 1 (m + 1), (t : GaussianInt)) * ∏ t ∈ Ico 1 (m + 1), u t := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl hw
  have h1 : ((m + 1).factorial : GaussianInt) * (1 + ι) ∣
      (∏ t ∈ Ico 1 (m + 1), (w t : GaussianInt)) * falling ((k : GaussianInt) * ι) (m + 1) :=
    Dvd.dvd.mul_left h _
  have e : (∏ t ∈ Ico 1 (m + 1), (w t : GaussianInt)) * falling ((k : GaussianInt) * ι) (m + 1)
      = (∏ t ∈ Ico 1 (m + 1), (t : GaussianInt)) * ((k : GaussianInt) * (ι * ∏ t ∈ Ico 1 (m + 1), u t)) := by
    rw [hf]
    linear_combination ((k : GaussianInt) * ι) * hprod
  rw [e, hfac] at h1
  have hne : (∏ t ∈ Ico 1 (m + 1), (t : GaussianInt)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro t ht
    have : 1 ≤ t := (mem_Ico.mp ht).1
    exact_mod_cast (by omega : t ≠ 0)
  have h2 : (∏ t ∈ Ico 1 (m + 1), (t : GaussianInt)) * (((m + 1 : ℕ) : GaussianInt) * (1 + ι)) ∣
      (∏ t ∈ Ico 1 (m + 1), (t : GaussianInt)) * ((k : GaussianInt) * (ι * ∏ t ∈ Ico 1 (m + 1), u t)) := by
    convert h1 using 1
    ring
  exact (mul_dvd_mul_iff_left hne).mp h2

lemma not_dvd_iota_mul (q u : GaussianInt) (h : ¬ q ∣ u) : ¬ q ∣ ι * u := by
  intro h'
  apply h
  have : u = -ι * (ι * u) := by linear_combination u * hι
  rw [this]
  exact Dvd.dvd.mul_left h' _

/-- Inert primes: every power of `p` up to `n` divides a period. -/
lemma inert_dvd (n k p : ℕ) (hp : p.Prime) (hp3 : p % 4 = 3) (h : IsPeriod n k) :
    ∀ e, p ^ e ≤ n → p ^ e ∣ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hpr : Prime (p : GaussianInt) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
  intro e
  induction e with
  | zero => intro _; simp
  | succ e ih =>
    intro he
    have hpe : p ^ e ∣ k := ih (le_trans (Nat.pow_le_pow_right hp.pos (Nat.le_succ e)) he)
    have hj1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    have key : ∀ t : ℕ, ∃ w : ℕ, ∃ u : GaussianInt, t ∈ Ico 1 (p ^ (e + 1)) →
        ((w : GaussianInt) * ((k : GaussianInt) * ι - t) = t * u ∧ ¬ (p : GaussianInt) ∣ u) := by
      intro t
      by_cases ht : t ∈ Ico 1 (p ^ (e + 1))
      · obtain ⟨ht1, ht2⟩ := mem_Ico.mp ht
        obtain ⟨v, t', ht', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : t ≠ 0) p hp.ne_one
        have ht'0 : 0 < t' := Nat.pos_of_ne_zero (by rintro rfl; simp at ht')
        have hv : v ≤ e := by
          by_contra hc
          have : p ^ (e + 1) ≤ p ^ v := Nat.pow_le_pow_right hp.pos (by omega)
          have : p ^ v ≤ p ^ v * t' := Nat.le_mul_of_pos_right _ ht'0
          omega
        obtain ⟨c, hc⟩ : p ^ v ∣ k := (pow_dvd_pow p hv).trans hpe
        refine ⟨t', ⟨-(t' : ℤ), (c : ℤ)⟩, fun _ => ⟨?_, ?_⟩⟩
        · rw [hc]
          ext <;> simp [imaginaryUnit] <;> ring
        · intro hd
          have := natCast_dvd_re p _ hd
          simp only [dvd_neg] at this
          exact ht' (Int.natCast_dvd_natCast.mp this)
      · exact ⟨0, 0, fun h' => absurd h' ht⟩
    choose w u hwu using key
    have hs := strip k (p ^ (e + 1)) hj1 w u (fun t ht => (hwu t ht).1)
      (period_at_zero n k _ h hj1 he)
    have hU : ¬ (p : GaussianInt) ∣ ι * ∏ t ∈ Ico 1 (p ^ (e + 1)), u t := by
      apply not_dvd_iota_mul
      intro hd
      obtain ⟨t, ht, hdt⟩ := hpr.exists_mem_finset_dvd hd
      exact (hwu t ht).2 hdt
    have h3 : (p : GaussianInt) ^ (e + 1) ∣ (k : GaussianInt) * (ι * ∏ t ∈ Ico 1 (p ^ (e + 1)), u t) := by
      refine dvd_trans ?_ hs
      push_cast
      exact dvd_mul_right _ _
    have h4 := hpr.pow_dvd_of_dvd_mul_right (e + 1) hU h3
    exact natCast_dvd_natCast _ _ (by exact_mod_cast h4)

/-- Gaussian integers with odd `re + im`; those divisible by `1 + i` have it even. -/
def od (z : GaussianInt) : Prop := Odd (z.re + z.im)

lemma od_mul (z w : GaussianInt) (hz : od z) (hw : od w) : od (z * w) := by
  unfold od at *
  have e : (z * w).re + (z * w).im = (z.re + z.im) * (w.re + w.im) - 2 * (z.im * w.im) := by
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  rw [e]
  exact (hz.mul hw).sub_even (even_two_mul _)

lemma od_one : od 1 := by unfold od; simp

lemma od_prod (s : Finset ℕ) (u : ℕ → GaussianInt) (h : ∀ t ∈ s, od (u t)) :
    od (∏ t ∈ s, u t) :=
  Finset.prod_induction u od od_mul od_one h

lemma even_of_dvd (z : GaussianInt) (h : (1 + ι) ∣ z) : Even (z.re + z.im) := by
  obtain ⟨c, rfl⟩ := h
  have e : ((1 + ι) * c).re + ((1 + ι) * c).im = 2 * c.re := by
    simp [imaginaryUnit]
    ring
  rw [e]
  exact even_two_mul _

lemma cof_re_im (c t : ℕ) :
    ((c : GaussianInt) * ι - (t : GaussianInt)).re + ((c : GaussianInt) * ι - (t : GaussianInt)).im
      = -(t : ℤ) + (c : ℤ) := by
  simp [imaginaryUnit]

/-- The prime 2: one more power of 2 divides a period. -/
lemma two_dvd (n k e : ℕ) (h : IsPeriod n k) (he : 2 ^ e ≤ n) (hk : 2 ^ e ∣ k) :
    2 ^ (e + 1) ∣ k := by
  obtain ⟨k', rfl⟩ := hk
  have hj1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have key : ∀ t : ℕ, ∃ w : ℕ, ∃ u : GaussianInt, t ∈ Ico 1 (2 ^ e) →
      ((w : GaussianInt) * (((2 ^ e * k' : ℕ) : GaussianInt) * ι - t) = t * u ∧ od u) := by
    intro t
    by_cases ht : t ∈ Ico 1 (2 ^ e)
    · obtain ⟨ht1, ht2⟩ := mem_Ico.mp ht
      obtain ⟨v, t', ht', rfl⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (by omega : t ≠ 0) 2 (by norm_num)
      have ht'0 : 0 < t' := Nat.pos_of_ne_zero (by rintro rfl; simp at ht')
      have hv : v < e := by
        by_contra hc
        have : 2 ^ e ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ v ≤ 2 ^ v * t' := Nat.le_mul_of_pos_right _ ht'0
        omega
      obtain ⟨d, rfl⟩ : ∃ d, e = v + (d + 1) := ⟨e - v - 1, by omega⟩
      refine ⟨t', ((2 * (2 ^ d * k') : ℕ) : GaussianInt) * ι - (t' : GaussianInt),
        fun _ => ⟨?_, ?_⟩⟩
      · push_cast
        ring
      · unfold od
        rw [cof_re_im]
        have ho : Odd (t' : ℤ) := by
          have : Odd t' := Nat.odd_iff.mpr (by omega)
          exact_mod_cast this
        have hev : Even (((2 * (2 ^ d * k') : ℕ) : ℤ)) := by
          push_cast; exact even_two_mul _
        exact ho.neg.add_even hev
    · exact ⟨0, 0, fun h' => absurd h' ht⟩
  choose w u hwu using key
  have hs := strip (2 ^ e * k') (2 ^ e) hj1 w u (fun t ht => (hwu t ht).1)
    (period_at_zero n _ _ h hj1 he)
  have hne : ((2 ^ e : ℕ) : GaussianInt) ≠ 0 := by exact_mod_cast (by positivity : 2 ^ e ≠ 0)
  have h2 : ((2 ^ e : ℕ) : GaussianInt) * (1 + ι) ∣
      ((2 ^ e : ℕ) : GaussianInt) * ((k' : GaussianInt) * (ι * ∏ t ∈ Ico 1 (2 ^ e), u t)) := by
    convert hs using 1
    push_cast
    ring
  have h3 := even_of_dvd _ ((mul_dvd_mul_iff_left hne).mp h2)
  have hU : od (ι * ∏ t ∈ Ico 1 (2 ^ e), u t) :=
    od_mul _ _ (by unfold od; simp [imaginaryUnit]) (od_prod _ _ fun t ht => (hwu t ht).2)
  have hk' : Even k' := by
    by_contra hc
    have hodd : od (k' : GaussianInt) := by
      unfold od
      have : Odd k' := Nat.not_even_iff_odd.mp hc
      simpa using (by exact_mod_cast this : Odd (k' : ℤ))
    have := od_mul _ _ hodd hU
    unfold od at this
    exact (Int.not_even_iff_odd.mpr this) h3
  obtain ⟨c, rfl⟩ := hk'
  exact ⟨c, by ring⟩

lemma two_all (n k : ℕ) (h : IsPeriod n k) : ∀ e, 2 ^ e ≤ n → 2 ^ (e + 1) ∣ k := by
  intro e
  induction e with
  | zero => intro he; exact two_dvd n k 0 h he (by simp)
  | succ e ih =>
    intro he
    exact two_dvd n k (e + 1) h he
      (ih (le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ e)) he))

/-- The primes that enter `a n`. -/
lemma mem_S (n p : ℕ) :
    p ∈ n.primesLE.filter (fun p => p = 2 ∨ p % 4 = 3) ↔
      p ≤ n ∧ p.Prime ∧ (p = 2 ∨ p % 4 = 3) := by
  simp [Nat.primesLE, Nat.primesBelow, and_assoc]

lemma a_split (n : ℕ) :
    a n = 2 ^ Nat.log 2 n *
      ∏ p ∈ (n.primesLE.filter (fun p => p = 2 ∨ p % 4 = 3)).erase 2, p ^ Nat.log p n := by
  unfold a
  by_cases h2 : 2 ∈ n.primesLE.filter (fun p => p = 2 ∨ p % 4 = 3)
  · rw [Finset.mul_prod_erase _ (fun p => p ^ Nat.log p n) h2]
  · rw [Finset.erase_eq_of_notMem h2]
    have hn : n < 2 := by
      by_contra hc
      exact h2 ((mem_S n 2).mpr ⟨by omega, Nat.prime_two, Or.inl rfl⟩)
    rw [Nat.log_of_lt hn]
    simp

lemma prod_pp_dvd (k : ℕ) (e : ℕ → ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (h : ∀ p ∈ T, p ^ e p ∣ k) : ∏ p ∈ T, p ^ e p ∣ k := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    rw [Finset.prod_insert hq]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (h q (Finset.mem_insert_self q T))
      (ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
        (fun p hp => h p (Finset.mem_insert_of_mem hp)))
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact Nat.coprime_pow_primes _ _ (hT q (Finset.mem_insert_self q T))
      (hT p (Finset.mem_insert_of_mem hp)) (fun hqp => hq (hqp ▸ hp))

lemma two_a_eq (n : ℕ) :
    2 * a n = 2 ^ (Nat.log 2 n + 1) *
      ∏ p ∈ (n.primesLE.filter (fun p => p = 2 ∨ p % 4 = 3)).erase 2, p ^ Nat.log p n := by
  rw [a_split]; ring

lemma two_a_dvd (n k : ℕ) (hn : 0 < n) (h : IsPeriod n k) : 2 * a n ∣ k := by
  rw [two_a_eq]
  have hmem : ∀ p ∈ (n.primesLE.filter (fun p => p = 2 ∨ p % 4 = 3)).erase 2,
      p ≤ n ∧ p.Prime ∧ p % 4 = 3 := by
    intro p hp
    obtain ⟨hne, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨h1, h2, h3⟩ := (mem_S n p).mp hp'
    exact ⟨h1, h2, h3.resolve_left hne⟩
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (two_all n k h _ (Nat.pow_log_le_self 2 hn.ne'))
    (prod_pp_dvd k (fun p => Nat.log p n) _ (fun p hp => (hmem p hp).2.1) fun p hp => ?_)
  · refine Nat.Coprime.prod_right fun p hp => ?_
    exact Nat.coprime_pow_primes _ _ Nat.prime_two (hmem p hp).2.1
      (fun h2 => by have := (hmem p hp).2.2; omega)
  · exact inert_dvd n k p (hmem p hp).2.1 (hmem p hp).2.2 h _ (Nat.pow_log_le_self p hn.ne')

/-! ### Sufficiency -/

lemma falling_congr (d z w : GaussianInt) (h : d ∣ z - w) (j : ℕ) :
    d ∣ falling z j - falling w j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    rw [falling_succ, falling_succ]
    have e : falling z j * (z - j) - falling w j * (w - j)
        = (falling z j - falling w j) * (z - j) + falling w j * (z - w) := by ring
    rw [e]
    exact dvd_add (Dvd.dvd.mul_right ih _) (Dvd.dvd.mul_left h _)

lemma fact_dvd_falling_nat (M j : ℕ) : (j.factorial : GaussianInt) ∣ falling (M : GaussianInt) j := by
  have e : falling (M : GaussianInt) j = ((M.descFactorial j : ℕ) : GaussianInt) := by
    unfold falling
    rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]
  rw [e]
  exact Nat.cast_dvd_cast (Nat.factorial_dvd_descFactorial M j)

lemma sq_add_one_pp (p e : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) (he : 0 < e) :
    ∃ N : ℕ, p ^ e ∣ N ^ 2 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have h0 : ((y.val ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, pow_two, ← hy]
    exact neg_add_cancel 1
  have h1 : p ∣ y.val ^ 2 + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h0
  have h2 : ((p : ℕ) : ℤ) ∣ (y.val : ℤ) ^ 2 - (-1) := by
    have h' : (p : ℤ) ∣ ((y.val ^ 2 + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr h1
    convert h' using 1
    push_cast
    ring
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  have h3 := dvd_sub_pow_of_dvd_sub (R := ℤ) h2 m
  have hodd : Odd (p ^ m) := (hp.odd_of_ne_two (by rintro rfl; omega)).pow
  rw [hodd.neg_one_pow] at h3
  refine ⟨y.val ^ p ^ m, ?_⟩
  have h4 : ((p ^ (m + 1) : ℕ) : ℤ) ∣ (((y.val ^ p ^ m) ^ 2 + 1 : ℕ) : ℤ) := by
    have e : (((y.val ^ p ^ m) ^ 2 + 1 : ℕ) : ℤ) = ((y.val : ℤ) ^ 2) ^ p ^ m - -1 := by
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm, sub_neg_eq_add]
    rw [e]
    exact_mod_cast h3
  exact Int.natCast_dvd_natCast.mp h4

lemma exists_sq_add_one (m : ℕ) :
    (∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1) → ∃ N : ℕ, m ∣ N ^ 2 + 1 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro h
    exact sq_add_one_pp p e hp (h p hp (dvd_pow_self p he.ne')) he
  | zero =>
    intro h
    have := h 2 Nat.prime_two (dvd_zero 2)
    omega
  | one => intro _; exact ⟨0, one_dvd _⟩
  | coprime a b ha hb hab iha ihb =>
    intro h
    obtain ⟨Na, hNa⟩ := iha fun p hp hd => h p hp (hd.mul_right b)
    obtain ⟨Nb, hNb⟩ := ihb fun p hp hd => h p hp (hd.mul_left a)
    obtain ⟨N, hN1, hN2⟩ := Nat.chineseRemainder hab Na Nb
    refine ⟨N, Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ?_ ?_⟩
    · exact (((hN1.pow 2).add_right 1).dvd_iff dvd_rfl).mpr hNa
    · exact (((hN2.pow 2).add_right 1).dvd_iff dvd_rfl).mpr hNb

/-- The part of `t` made of the prime 2 and the primes congruent to 3 modulo 4. -/
def g (t : ℕ) : ℕ :=
  ∏ p ∈ t.primeFactors.filter (fun p => p = 2 ∨ p % 4 = 3), p ^ t.factorization p

/-- The part of `t` made of the primes congruent to 1 modulo 4. -/
def h (t : ℕ) : ℕ :=
  ∏ p ∈ t.primeFactors.filter (fun p => ¬ (p = 2 ∨ p % 4 = 3)), p ^ t.factorization p

lemma g_mul_h (t : ℕ) (ht : t ≠ 0) : g t * h t = t := by
  unfold g h
  rw [Finset.prod_filter_mul_prod_filter_not,
    ← Nat.prod_factorization_eq_prod_primeFactors (fun p e => p ^ e)]
  exact Nat.prod_factorization_pow_eq_self ht

lemma g_dvd_a (t n : ℕ) (ht : 1 ≤ t) (htn : t ≤ n) : g t ∣ a n := by
  unfold g a
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ Nat.log p n) fun p hp => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_)
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    exact pow_dvd_pow p (Nat.le_log_of_pow_le hpp.one_lt
      (le_trans (Nat.ordProj_le p (by omega)) htn))
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors h1
    have hle : p ≤ t := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h1)
    exact (mem_S n p).mpr ⟨by omega, hpp, h2⟩

lemma h_primes (t p : ℕ) (hp : p.Prime) (hd : p ∣ h t) : p % 4 = 1 := by
  unfold h at hd
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hd
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors h1
  have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
  subst this
  rcases hp.eq_two_or_odd with h3 | h3
  · exact absurd (Or.inl h3) h2
  · have : p % 4 ≠ 3 := fun h4 => h2 (Or.inr h4)
    omega

lemma g_primes (t p : ℕ) (hp : p.Prime) (hd : p ∣ g t) : p = 2 ∨ p % 4 = 3 := by
  unfold g at hd
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hd
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors h1
  have : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
  subst this
  exact h2

lemma H_primes (j p : ℕ) (hp : p.Prime) (hd : p ∣ ∏ t ∈ range j, h (t + 1)) : p % 4 = 1 := by
  obtain ⟨t, _, ht⟩ := hp.prime.exists_mem_finset_dvd hd
  exact h_primes _ p hp ht

lemma G_primes (j p : ℕ) (hp : p.Prime) (hd : p ∣ ∏ t ∈ range j, g (t + 1)) :
    p = 2 ∨ p % 4 = 3 := by
  obtain ⟨t, _, ht⟩ := hp.prime.exists_mem_finset_dvd hd
  exact g_primes _ p hp ht

lemma GH_fact (j : ℕ) :
    (∏ t ∈ range j, g (t + 1)) * (∏ t ∈ range j, h (t + 1)) = j.factorial := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_range_add_one_eq_factorial]
  exact Finset.prod_congr rfl fun t _ => g_mul_h (t + 1) (Nat.succ_ne_zero t)

/-- A divisor of `j!` all of whose prime factors are congruent to 1 modulo 4 divides the
falling factorial at `k i`. -/
lemma split_dvd (Hn k j : ℕ) (hH : ∀ p : ℕ, p.Prime → p ∣ Hn → p % 4 = 1)
    (hHj : Hn ∣ j.factorial) : (Hn : GaussianInt) ∣ falling ((k : GaussianInt) * ι) j := by
  obtain ⟨N, hN⟩ := exists_sq_add_one Hn hH
  have hH0 : Hn ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hHj
    exact Nat.factorial_ne_zero j hHj
  obtain ⟨H', rfl⟩ : ∃ H', Hn = H' + 1 := ⟨Hn - 1, by omega⟩
  have hc2 : Nat.Coprime 2 (H' + 1) := by
    by_contra hc
    obtain ⟨p, hp, hp2, hpH⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have h1 := hH p hp hpH
    have h2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    omega
  have hAB : ((H' + 1 : ℕ) : GaussianInt) ∣ (ι - (N : GaussianInt)) * (ι - ((N * H' : ℕ) : GaussianInt)) := by
    have e : (ι - (N : GaussianInt)) * (ι - ((N * H' : ℕ) : GaussianInt))
        = ((H' + 1 : ℕ) : GaussianInt) * ((N : GaussianInt) ^ 2 - N * ι) - ((N ^ 2 + 1 : ℕ) : GaussianInt) := by
      push_cast
      linear_combination hι
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) (Nat.cast_dvd_cast hN)
  have hfac : ((H' + 1 : ℕ) : GaussianInt) ∣ (j.factorial : GaussianInt) := Nat.cast_dvd_cast hHj
  have side : ∀ M : ℕ, ∀ α : GaussianInt, α ∣ ((H' + 1 : ℕ) : GaussianInt) →
      α ∣ ι - (M : GaussianInt) → α ∣ falling ((k : GaussianInt) * ι) j := by
    intro M α h1 h2
    have h3 : α ∣ falling ((k : GaussianInt) * ι) j - falling ((k * M : ℕ) : GaussianInt) j := by
      apply falling_congr
      have e : (k : GaussianInt) * ι - ((k * M : ℕ) : GaussianInt) = k * (ι - M) := by
        push_cast; ring
      rw [e]
      exact Dvd.dvd.mul_left h2 _
    have h4 : α ∣ falling ((k * M : ℕ) : GaussianInt) j :=
      (h1.trans hfac).trans (fact_dvd_falling_nat _ j)
    have := dvd_add h3 h4
    simpa using this
  set A : GaussianInt := ι - (N : GaussianInt) with hA
  set B : GaussianInt := ι - ((N * H' : ℕ) : GaussianInt) with hB
  set α := EuclideanDomain.gcd ((H' + 1 : ℕ) : GaussianInt) A with hα
  set β := EuclideanDomain.gcd ((H' + 1 : ℕ) : GaussianInt) B with hβ
  have hα1 : α ∣ falling ((k : GaussianInt) * ι) j :=
    side N α (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have hβ1 : β ∣ falling ((k : GaussianInt) * ι) j :=
    side (N * H') β (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _)
  have hHab : ((H' + 1 : ℕ) : GaussianInt) ∣ α * β := by
    rw [hα, hβ, EuclideanDomain.gcd_eq_gcd_ab, EuclideanDomain.gcd_eq_gcd_ab]
    generalize EuclideanDomain.gcdA ((H' + 1 : ℕ) : GaussianInt) A = x
    generalize EuclideanDomain.gcdB ((H' + 1 : ℕ) : GaussianInt) A = y
    generalize EuclideanDomain.gcdA ((H' + 1 : ℕ) : GaussianInt) B = x'
    generalize EuclideanDomain.gcdB ((H' + 1 : ℕ) : GaussianInt) B = y'
    have e : (((H' + 1 : ℕ) : GaussianInt) * x + A * y) * (((H' + 1 : ℕ) : GaussianInt) * x' + B * y')
        = ((H' + 1 : ℕ) : GaussianInt) * (x * (((H' + 1 : ℕ) : GaussianInt) * x' + B * y') + A * y * x')
          + A * B * (y * y') := by ring
    rw [e]
    exact dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right hAB _)
  have hcop : IsCoprime α β := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    apply isUnit_of_dvd_one
    set d := EuclideanDomain.gcd α β with hd
    have dα : d ∣ α := EuclideanDomain.gcd_dvd_left _ _
    have dβ : d ∣ β := EuclideanDomain.gcd_dvd_right _ _
    have dH : d ∣ ((H' + 1 : ℕ) : GaussianInt) := dα.trans (EuclideanDomain.gcd_dvd_left _ _)
    have dA : d ∣ A := dα.trans (EuclideanDomain.gcd_dvd_right _ _)
    have dB : d ∣ B := dβ.trans (EuclideanDomain.gcd_dvd_right _ _)
    have d2 : d ∣ (2 : GaussianInt) := by
      have e : (2 : GaussianInt) = -ι * (A + B) + (-ι * (N : GaussianInt)) * ((H' + 1 : ℕ) : GaussianInt) := by
        rw [hA, hB]
        push_cast
        linear_combination (2 : GaussianInt) * hι
      rw [e]
      exact dvd_add (Dvd.dvd.mul_left (dvd_add dA dB) _) (Dvd.dvd.mul_left dH _)
    have hc : IsCoprime (2 : GaussianInt) ((H' + 1 : ℕ) : GaussianInt) := by
      have := (Nat.isCoprime_iff_coprime.mpr hc2).map (Int.castRingHom GaussianInt)
      simpa using this
    obtain ⟨u, v, huv⟩ := hc
    rw [← huv]
    exact dvd_add (Dvd.dvd.mul_left d2 _) (Dvd.dvd.mul_left dH _)
  exact hHab.trans (hcop.mul_dvd hα1 hβ1)

/-- The part of `j!` at 2 and the primes congruent to 3 modulo 4, times `1 + i`, divides the
falling factorial at `k i`, term by term. -/
lemma ram_dvd (n k j : ℕ) (hk : 2 * a n ∣ k) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ((∏ t ∈ range j, g (t + 1) : ℕ) : GaussianInt) * (1 + ι) ∣ falling ((k : GaussianInt) * ι) j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have hf : falling ((k : GaussianInt) * ι) (m + 1)
      = (∏ t ∈ range m, ((k : GaussianInt) * ι - ((t + 1 : ℕ) : GaussianInt))) * ((k : GaussianInt) * ι) := by
    unfold falling
    rw [prod_range_succ']
    simp
  have hG : ((∏ t ∈ range (m + 1), g (t + 1) : ℕ) : GaussianInt) * (1 + ι)
      = (∏ t ∈ range m, (g (t + 1) : GaussianInt)) * ((g (m + 1) : GaussianInt) * (1 + ι)) := by
    rw [prod_range_succ]
    push_cast
    ring
  rw [hf, hG]
  have hak : a n ∣ k := (Dvd.intro_left 2 rfl).trans hk
  refine mul_dvd_mul (Finset.prod_dvd_prod_of_dvd _ _ fun t ht => ?_) ?_
  · have ht' : t + 1 ≤ n := by have := mem_range.mp ht; omega
    have h1 : g (t + 1) ∣ t + 1 := Dvd.intro _ (g_mul_h (t + 1) (Nat.succ_ne_zero t))
    have h2 : g (t + 1) ∣ k := (g_dvd_a (t + 1) n (by omega) ht').trans hak
    exact dvd_sub (Dvd.dvd.mul_right (Nat.cast_dvd_cast h2) _) (Nat.cast_dvd_cast h1)
  · have h2 : 2 * g (m + 1) ∣ k :=
      (Nat.mul_dvd_mul_left 2 (g_dvd_a (m + 1) n (by omega) hjn)).trans hk
    obtain ⟨c, rfl⟩ := h2
    refine ⟨(1 - ι) * c * ι, ?_⟩
    push_cast
    linear_combination ((g (m + 1) : GaussianInt) * c * ι) * hι

lemma core (n k j : ℕ) (hk : 2 * a n ∣ k) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (j.factorial : GaussianInt) * (1 + ι) ∣ falling ((k : GaussianInt) * ι) j := by
  set G := ∏ t ∈ range j, g (t + 1) with hG
  set H := ∏ t ∈ range j, h (t + 1) with hH
  have hGH : G * H = j.factorial := GH_fact j
  have h1 := ram_dvd n k j hk hj1 hjn
  have h2 : (H : GaussianInt) ∣ falling ((k : GaussianInt) * ι) j :=
    split_dvd H k j (fun p hp hd => H_primes j p hp hd) (Dvd.intro_left G hGH)
  have hc2 : Nat.Coprime 2 H := by
    by_contra hc
    obtain ⟨p, hp, hp2, hpH⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have h3 := H_primes j p hp hpH
    have h4 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    omega
  have hcGH : Nat.Coprime G H := by
    by_contra hc
    obtain ⟨p, hp, hpG, hpH⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have h3 := H_primes j p hp hpH
    have h4 := G_primes j p hp hpG
    omega
  have c1 : IsCoprime (G : GaussianInt) (H : GaussianInt) := by
    have := (Nat.isCoprime_iff_coprime.mpr hcGH).map (Int.castRingHom GaussianInt)
    simpa using this
  have c2 : IsCoprime (1 + ι) (H : GaussianInt) := by
    have h5 : IsCoprime (2 : GaussianInt) (H : GaussianInt) := by
      have := (Nat.isCoprime_iff_coprime.mpr hc2).map (Int.castRingHom GaussianInt)
      simpa using this
    have e : (2 : GaussianInt) = (1 + ι) * (1 - ι) := by linear_combination hι
    rw [e] at h5
    exact h5.of_mul_left_left
  have h3 := (c1.mul_left c2).mul_dvd h1 h2
  have e : (j.factorial : GaussianInt) * (1 + ι) = (G : GaussianInt) * (1 + ι) * (H : GaussianInt) := by
    rw [← hGH]
    push_cast
    ring
  rw [e]
  exact h3

lemma period_of_dvd (n k : ℕ) (hk0 : 0 < k) (hk : 2 * a n ∣ k) : IsPeriod n k := by
  refine ⟨hk0, ?_⟩
  have key : ∀ j, j ≤ n → ∀ x : ℤ, (j.factorial : GaussianInt) * (1 + ι) ∣ D k j x := by
    intro j
    induction j with
    | zero => intro _ x; simp [D, falling]
    | succ j ih =>
      intro hj x
      have hstep : ∀ y : ℤ, ((j + 1).factorial : GaussianInt) * (1 + ι) ∣
          D k (j + 1) (y + 1) - D k (j + 1) y := by
        intro y
        rw [D_diff, Nat.factorial_succ]
        push_cast
        rw [mul_assoc]
        exact mul_dvd_mul_left _ (ih (by omega) y)
      have hbase : ((j + 1).factorial : GaussianInt) * (1 + ι) ∣ D k (j + 1) 0 := by
        have := core n k (j + 1) hk (by omega) hj
        simpa [D, falling_zero (j + 1) (by omega)] using this
      induction x using Int.induction_on with
      | zero => exact hbase
      | succ i ihx =>
        have := dvd_add (hstep i) ihx
        simpa using this
      | pred i ihx =>
        have h1 := hstep (-(i : ℤ) - 1)
        have h2 := dvd_sub ihx h1
        have e : D k (j + 1) (-(i : ℤ)) - (D k (j + 1) (-(i : ℤ) - 1 + 1) - D k (j + 1) (-(i : ℤ) - 1))
            = D k (j + 1) (-(i : ℤ) - 1) := by
          rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring]; ring
        rw [e] at h2
        exact h2
  exact fun x => key n le_rfl x

lemma a_pos (n : ℕ) : 0 < a n := by
  unfold a
  refine Finset.prod_pos fun p hp => ?_
  exact pow_pos (((mem_S n p).mp hp).2.1.pos) _

end OMA.S_oeis_a392059_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a392059_c2.main := by
  intro n hn
  have hiff : ∀ k : ℕ, OMA.S_oeis_a392059_c2.IsPeriod n k ↔ 0 < k ∧ 2 * OMA.S_oeis_a392059_c2.a n ∣ k :=
    fun k => ⟨fun h => ⟨h.1, OMA.S_oeis_a392059_c2.two_a_dvd n k hn h⟩,
      fun h => OMA.S_oeis_a392059_c2.period_of_dvd n k h.1 h.2⟩
  refine ⟨hiff, ?_, ?_⟩
  · exact (hiff _).mpr ⟨Nat.mul_pos (by norm_num) (OMA.S_oeis_a392059_c2.a_pos n), dvd_rfl⟩
  · intro k hk
    have h := (hiff k).mp hk
    exact Nat.le_of_dvd h.1 h.2
