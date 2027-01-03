import OMAStatements.S_oeis_a002104_c2

/-!
# Proof of `oeis-a002104-c2`

Credit: `@pankajarm`; extending the parent statement and proof of `oeis-a002104` by `@divmxnd0x`
(statement PR 19314), `@caa1982` (first proof PR 25001), `@BulletproofXXII` (shorter proof
PR 77903), and `@siddsg7` (shorter proof PR 125527 on `main`).

1. Conjunct 1 (Mathar's recurrence) is adapted from `@siddsg7` (PR 125527, building on `@caa1982`
   and `@BulletproofXXII`).
2. Conjunct 2 (Munarini's e.g.f. `A(x) = -exp(x) * log(1 - x)`, both ODEs, and Forberg's
   recurrence) is proved directly by formal power series coefficient extraction.
3. Conjunct 3 (Gladkovskii's continued fraction conjecture for the o.g.f.) is proved via the
   monic Laguerre polynomials `p_k(t)` and the moment functional `φ(t^m) = m!`: defining
   `B 0 = 1` and `B (k + 1) = ∑_{n ≥ 0} (φ(p_k(t) (t + 1)^{n + k}) / (k!)^2) X^n`, Laguerre
   orthogonality and the 3-term recurrence give `B k = (1 - 2(k+1)X) B(k+1) - (k+1)^2 X^2 B(k+2)`
   with `B 1 = ∑ c(n) X^n`, yielding `T k = (1 - 2(k+1)X) B(k+1) / B k` as the unique solution to
   `IsGladkovskiiCF` with `ogf * (1 - 2X) * (1 - X) = T 0 * X`.
-/

namespace OMA_A002104_C2

open OMA.S_oeis_a002104_c2 Finset Nat PowerSeries

/-! ### Part 1: Auxiliary sequence `c(n)` and Mathar's / Forberg's recurrences -/

private def c (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), (n.descFactorial k : ℤ)

private lemma ha_succ (n : ℕ) : a (n + 1) = a n + c n := by
  have shifted (j : ℕ) : a j = ∑ k ∈ range j, (j.choose (k + 1) : ℤ) * k.factorial := by
    rw [a, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    simp [Nat.add_comm 1]
  simp only [shifted, choose_succ_succ, cast_add, add_mul, sum_add_distrib]
  rw [sum_range_succ (fun k => (n.choose (k + 1) : ℤ) * k.factorial)]
  simp [c, descFactorial_eq_factorial_mul_choose, mul_comm, add_comm]

private lemma hc_succ (n : ℕ) : c (n + 1) = (n + 1) * c n + 1 := by
  rw [c, c, sum_range_succ']
  simp only [descFactorial_zero, succ_descFactorial_succ, cast_mul, cast_one, cast_add, ← mul_sum]

private lemma part1 :
    ∀ n : ℕ, 3 ≤ n →
      a n + (-(n : ℤ) - 1) * a (n - 1) + 2 * ((n : ℤ) - 1) * a (n - 2) +
        (-(n : ℤ) + 2) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    Nat.add_sub_cancel, ha_succ, hc_succ, cast_add, cast_ofNat]
  ring

private lemma forberg_rec :
    ∀ n : ℕ, 2 ≤ n → a n = (n : ℤ) * a (n - 1) - ((n : ℤ) - 1) * a (n - 2) + 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, ha_succ, hc_succ,
    cast_add, cast_ofNat]
  ring

/-! ### Part 2: Munarini's e.g.f. and differential equations -/

private lemma egf_eq : egf = PowerSeries.exp ℚ * negLogOneSub := by
  rw [mul_comm]
  ext n
  rw [egf, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h0 : a 0 = 0 := by decide
  rcases n with _ | m
  · simp [negLogOneSub, h0]
  · rw [Finset.sum_range_succ']
    simp only [PowerSeries.coeff_exp, negLogOneSub, PowerSeries.coeff_mk,
      Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero]
    rw [a, ← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_comm 1, Int.cast_sum, Int.cast_natCast, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := by simpa [Finset.mem_range] using hk
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub]
    have hc : (((m + 1).choose (k + 1) : ℕ) : ℚ) * (((k + 1).factorial : ℚ) * ((m - k).factorial : ℚ)) =
        ((m + 1).factorial : ℚ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ m + 1 by omega)
      rw [hsub] at hnat
      exact_mod_cast (by linarith : (m + 1).choose (k + 1) * ((k + 1).factorial * (m - k).factorial) = (m + 1).factorial)
    have hfk : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpos1 : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    have hpos2 : ((m - k).factorial : ℚ) ≠ 0 := by positivity
    have hpos3 : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hpos4 : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_mul, show k + 1 - 1 = k by omega, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
    push_cast
    field_simp [hpos1, hpos2, hpos3, hpos4]
    rw [hfk] at hc
    linarith

private lemma negLogOneSub_ode :
    (1 - PowerSeries.X) * PowerSeries.derivative ℚ negLogOneSub = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  rcases n with _ | m
  · simp [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_derivative, negLogOneSub]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, negLogOneSub, PowerSeries.coeff_mk]
    have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℚ) + 2 ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
    ring

private lemma negLogOneSub_const : PowerSeries.constantCoeff negLogOneSub = 0 := by
  simp [negLogOneSub]

private lemma egf_ode1 :
    (1 - PowerSeries.X) * PowerSeries.derivative ℚ egf - (1 - PowerSeries.X) * egf =
      PowerSeries.exp ℚ := by
  rw [egf_eq, Derivation.leibniz, PowerSeries.derivative_exp]
  simp only [smul_eq_mul]
  have h := negLogOneSub_ode
  linear_combination PowerSeries.exp ℚ * h

private lemma egf_ode2 :
    (1 - PowerSeries.X) * PowerSeries.derivative ℚ (PowerSeries.derivative ℚ egf) -
      (3 - 2 * PowerSeries.X) * PowerSeries.derivative ℚ egf +
      (2 - PowerSeries.X) * egf = 0 := by
  have h1 := egf_ode1
  have hd := congrArg (PowerSeries.derivative ℚ) h1
  simp only [map_sub, Derivation.leibniz, Derivation.map_one_eq_zero, PowerSeries.derivative_X,
    PowerSeries.derivative_exp, smul_eq_mul] at hd
  linear_combination hd - h1

/-! ### Part 3: Gladkovskii's continued fraction via monic Laguerre polynomials -/

private lemma alt_choose_shift (k : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ range (k + 2), (-1 : ℚ) ^ (k + 1 + j) * ((k + 1).choose j : ℚ) * f j =
      ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * (f (j + 1) - f j) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_zero]
  have hrec : ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + 1 + (j + 1)) * ((k + 1).choose (j + 1) : ℚ) * f (j + 1) =
      ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * f (j + 1) +
      ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose (j + 1) : ℚ) * f (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, show k + 1 + (j + 1) = (k + j) + 2 by omega, pow_add]
    ring
  have htail : ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose (j + 1) : ℚ) * f (j + 1) +
      (-1 : ℚ) ^ (k + 1) * f 0 =
      - ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * f j := by
    rw [Finset.sum_range_succ' (fun j => (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * f j)]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_zero]
    have htop : (k.choose (k + 1) : ℚ) = 0 := by simp
    rw [Finset.sum_range_succ (fun j => (-1 : ℚ) ^ (k + j) * (k.choose (j + 1) : ℚ) * f (j + 1)),
      htop, mul_zero, zero_mul, add_zero]
    have hneg : ∀ j, (-1 : ℚ) ^ (k + (j + 1)) = -(-1 : ℚ) ^ (k + j) := fun j => by
      rw [show k + (j + 1) = (k + j) + 1 by omega, pow_succ]; ring
    simp only [hneg, neg_mul, Finset.sum_neg_distrib, Nat.add_zero]
    ring
  rw [hrec]
  have hsub : ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * (f (j + 1) - f j) =
      ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * f (j + 1) -
      ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * f j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

private lemma alt_choose_sum_falling (k m s : ℕ) (hm : m ≤ k) :
    ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * ((j + s).descFactorial m : ℚ) =
      if m = k then (k.factorial : ℚ) else 0 := by
  induction k generalizing m s with
  | zero =>
    have : m = 0 := by omega
    subst this; simp
  | succ k ih =>
    rw [alt_choose_shift]
    rcases m with _ | m
    · simp
    · have hdiff : ∀ j, (((j + 1 + s).descFactorial (m + 1) : ℕ) : ℚ) -
          (((j + s).descFactorial (m + 1) : ℕ) : ℚ) =
          ((m : ℚ) + 1) * (((j + s).descFactorial m : ℕ) : ℚ) := by
        intro j
        have h1 : (j + 1 + s).descFactorial (m + 1) = (j + s + 1) * (j + s).descFactorial m := by
          rw [show j + 1 + s = (j + s) + 1 by omega, Nat.succ_descFactorial_succ]
        have h2 : (j + s).descFactorial (m + 1) = (j + s).descFactorial m * (j + s - m) := by
          rw [Nat.descFactorial_succ, mul_comm]
        by_cases hle : m ≤ j + s
        · rw [h1, h2]
          push_cast [Nat.cast_sub hle]
          ring
        · have hz1 : (j + s).descFactorial m = 0 := by
            exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          have hz2 : (j + s).descFactorial (m + 1) = 0 := by
            exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          rw [h1, hz1, hz2]; simp
      have hfactor : ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) *
            ((((j + 1 + s).descFactorial (m + 1) : ℕ) : ℚ) -
              (((j + s).descFactorial (m + 1) : ℕ) : ℚ)) =
          ((m : ℚ) + 1) * ∑ j ∈ range (k + 1), (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) *
            (((j + s).descFactorial m : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [hdiff j]; ring
      rw [hfactor, ih m s (by omega)]
      split_ifs with h1 h2
      · subst h1; rw [Nat.factorial_succ]; push_cast; ring
      · omega
      · omega
      · ring

/-- Linear moment functional `φ(t^m) = m!` on `ℚ[X]`. -/
private noncomputable def phi (p : Polynomial ℚ) : ℚ :=
  ∑ m ∈ p.support, p.coeff m * (m.factorial : ℚ)

private lemma phi_eq_sum_range (p : Polynomial ℚ) (N : ℕ) (hN : p.natDegree < N) :
    phi p = ∑ m ∈ range N, p.coeff m * (m.factorial : ℚ) := by
  unfold phi
  refine Finset.sum_subset ?_ fun m _ hm => ?_
  · intro m hm
    rw [Finset.mem_range]
    have hle := Polynomial.le_natDegree_of_mem_supp m hm
    omega
  · simp [Polynomial.notMem_support_iff.mp hm]

private lemma phi_add (p q : Polynomial ℚ) : phi (p + q) = phi p + phi q := by
  let N := max (max p.natDegree q.natDegree) (p + q).natDegree + 1
  rw [phi_eq_sum_range (p + q) N (by omega), phi_eq_sum_range p N (by omega),
    phi_eq_sum_range q N (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_add]; ring

private lemma phi_sub (p q : Polynomial ℚ) : phi (p - q) = phi p - phi q := by
  let N := max (max p.natDegree q.natDegree) (p - q).natDegree + 1
  rw [phi_eq_sum_range (p - q) N (by omega), phi_eq_sum_range p N (by omega),
    phi_eq_sum_range q N (by omega), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_sub]; ring

private lemma phi_C_mul (a : ℚ) (p : Polynomial ℚ) : phi (Polynomial.C a * p) = a * phi p := by
  let N := max p.natDegree (Polynomial.C a * p).natDegree + 1
  rw [phi_eq_sum_range (Polynomial.C a * p) N (by omega), phi_eq_sum_range p N (by omega),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_C_mul]; ring

private lemma phi_monomial (m : ℕ) (a : ℚ) : phi (Polynomial.monomial m a) = a * (m.factorial : ℚ) := by
  rw [phi_eq_sum_range _ (m + 1) (lt_of_le_of_lt (Polynomial.natDegree_monomial_le a) (by omega))]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hb; simp [Polynomial.coeff_monomial, hb.symm]
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm

private lemma phi_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    phi (∑ i ∈ s, f i) = ∑ i ∈ s, phi (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [phi]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, phi_add, ih, Finset.sum_insert ha]

private lemma phi_X_add_one_pow (n : ℕ) : phi ((Polynomial.X + 1 : Polynomial ℚ) ^ n) = (c n : ℚ) := by
  rw [add_pow]
  simp only [one_pow, mul_one]
  rw [phi_sum]
  have hterm : ∀ k ∈ range (n + 1),
      phi (Polynomial.X ^ k * ((n.choose k : ℕ) : Polynomial ℚ)) =
        ((n.descFactorial k : ℕ) : ℚ) := by
    intro k hk
    have hkn : k ≤ n := by simpa [Finset.mem_range] using hk
    rw [show Polynomial.X ^ k * ((n.choose k : ℕ) : Polynomial ℚ) =
      Polynomial.monomial k ((n.choose k : ℕ) : ℚ) by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm, map_natCast]]
    rw [phi_monomial]
    have h := Nat.descFactorial_eq_factorial_mul_choose n k
    have hq : ((n.descFactorial k : ℕ) : ℚ) = (k.factorial : ℚ) * (n.choose k : ℚ) := by
      exact_mod_cast h
    linarith
  rw [Finset.sum_congr rfl hterm, c]
  push_cast
  rfl

/-- Monic Laguerre polynomial `p_k(t) = ∑_{j=0}^k (-1)^{k+j} C(k, j) (k! / j!) t^j`. -/
private noncomputable def lagP (k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ range (k + 1),
    Polynomial.monomial j ((-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * (k.factorial : ℚ) / (j.factorial : ℚ))

private lemma lagP_coeff (k j : ℕ) :
    (lagP k).coeff j =
      if j ≤ k then (-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * (k.factorial : ℚ) / (j.factorial : ℚ)
      else 0 := by
  unfold lagP
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with hle
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hbk : b ≤ k := by simpa [Finset.mem_range] using hb
    simp [show b ≠ j by omega]

private lemma lagP_zero : lagP 0 = 1 := by
  ext j
  rw [lagP_coeff]
  rcases j with _ | j <;> simp [Polynomial.coeff_one]

private lemma lagP_one : lagP 1 = Polynomial.X - 1 := by
  ext j
  rw [lagP_coeff]
  rcases j with _ | _ | j <;> simp [Polynomial.coeff_X, Polynomial.coeff_one]

private lemma lagP_rec (k : ℕ) :
    lagP (k + 2) = (Polynomial.X - Polynomial.C (2 * (k : ℚ) + 3)) * lagP (k + 1) -
      Polynomial.C (((k : ℚ) + 1) ^ 2) * lagP k := by
  ext j
  rw [Polynomial.coeff_sub, sub_mul, Polynomial.coeff_sub,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  rw [lagP_coeff (k + 2) j, lagP_coeff (k + 1) j, lagP_coeff k j]
  rcases j with _ | j
  · simp only [Polynomial.coeff_X_mul_zero, Nat.zero_le, ↓reduceIte, Nat.choose_zero_right,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, Nat.add_zero]
    rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast
    rw [show k + 2 = k + 1 + 1 by rfl, pow_succ, pow_succ]
    ring
  · rw [Polynomial.coeff_X_mul, lagP_coeff (k + 1) j]
    by_cases hgt : k + 2 < j + 1
    · simp [show ¬ (j + 1 ≤ k + 2) by omega, show ¬ (j ≤ k + 1) by omega,
        show ¬ (j + 1 ≤ k + 1) by omega, show ¬ (j + 1 ≤ k) by omega]
    · have hle2 : j + 1 ≤ k + 2 := by omega
      have hle1 : j ≤ k + 1 := by omega
      simp only [hle2, hle1, ↓reduceIte]
      have hchoose : ∀ a b : ℕ, b ≤ a →
          (a.choose b : ℚ) = (a.factorial : ℚ) / ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) := by
        intro a b hba
        have hc : (a.choose b : ℚ) * ((b.factorial : ℚ) * ((a - b).factorial : ℚ)) = (a.factorial : ℚ) := by
          have hnat := Nat.choose_mul_factorial_mul_factorial hba
          exact_mod_cast (by linarith : a.choose b * (b.factorial * (a - b).factorial) = a.factorial)
        have h1 : (b.factorial : ℚ) ≠ 0 := by positivity
        have h2 : ((a - b).factorial : ℚ) ≠ 0 := by positivity
        field_simp [h1, h2]; linarith
      have hf_k2 : ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hf_k1 : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf_j1 : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * (j.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hp1 : (-1 : ℚ) ^ (k + 2 + (j + 1)) = -(-1 : ℚ) ^ (k + j) := by
        rw [show k + 2 + (j + 1) = (k + j) + 3 by omega, pow_add]; ring
      have hp2 : (-1 : ℚ) ^ (k + 1 + j) = -(-1 : ℚ) ^ (k + j) := by
        rw [show k + 1 + j = (k + j) + 1 by omega, pow_succ]; ring
      have hp3 : (-1 : ℚ) ^ (k + 1 + (j + 1)) = (-1 : ℚ) ^ (k + j) := by
        rw [show k + 1 + (j + 1) = (k + j) + 2 by omega, pow_add]; ring
      have hp4 : (-1 : ℚ) ^ (k + (j + 1)) = -(-1 : ℚ) ^ (k + j) := by
        rw [show k + (j + 1) = (k + j) + 1 by omega, pow_succ]; ring
      have hpos_j : (j.factorial : ℚ) ≠ 0 := by positivity
      have hpos_j1 : ((j : ℚ) + 1) ≠ 0 := by positivity
      by_cases hj1 : j + 1 = k + 2
      · have : j = k + 1 := by omega
        subst this
        simp only [show ¬ (k + 2 ≤ k + 1) by omega, show ¬ (k + 2 ≤ k) by omega, ↓reduceIte,
          mul_zero, sub_zero, Nat.choose_self, Nat.cast_one, mul_one]
        have hpos_k2 : ((k + 2).factorial : ℚ) ≠ 0 := by positivity
        have hpos_k1 : ((k + 1).factorial : ℚ) ≠ 0 := by positivity
        rw [hp1, hp2]
        field_simp [hpos_k2, hpos_k1]
      · by_cases hj2 : j + 1 = k + 1
        · have hj_eq : j = k := by omega
          subst j
          simp only [le_refl, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte, mul_zero, sub_zero,
            Nat.choose_self, Nat.cast_one, mul_one]
          rw [hchoose (k + 2) (k + 1) (by omega), show k + 2 - (k + 1) = 1 by omega,
            hchoose (k + 1) k (by omega), show k + 1 - k = 1 by omega,
            Nat.factorial_one, Nat.cast_one, mul_one, hf_k2, hf_k1, hp1, hp2, hp3]
          have hpos_k : (k.factorial : ℚ) ≠ 0 := by positivity
          have hpos_k1 : ((k : ℚ) + 1) ≠ 0 := by positivity
          field_simp [hpos_k, hpos_k1]
          ring
        · have hjk : j + 1 ≤ k := by omega
          simp only [show j + 1 ≤ k + 1 by omega, hjk, ↓reduceIte]
          rw [hchoose (k + 2) (j + 1) hle2, show k + 2 - (j + 1) = k - j + 1 by omega,
            hchoose (k + 1) j hle1, show k + 1 - j = k - j + 1 by omega,
            hchoose (k + 1) (j + 1) (by omega), show k + 1 - (j + 1) = k - j by omega,
            hchoose k (j + 1) hjk, show k - (j + 1) = k - j - 1 by omega]
          have hfkj1 : ((k - j + 1).factorial : ℚ) = ((k : ℚ) - j + 1) * ((k - j).factorial : ℚ) := by
            rw [Nat.factorial_succ]; push_cast [Nat.cast_sub (by omega : j ≤ k)]; ring
          have hfkj0 : ((k - j).factorial : ℚ) = ((k : ℚ) - j) * ((k - j - 1).factorial : ℚ) := by
            conv_lhs => rw [show k - j = (k - j - 1) + 1 by omega, Nat.factorial_succ]
            push_cast [Nat.cast_sub (by omega : 1 ≤ k - j), Nat.cast_sub (by omega : j ≤ k)]; ring
          rw [hfkj1, hfkj0, hf_k2, hf_k1, hf_j1, hp1, hp2, hp3, hp4]
          set s1 : ℚ := (k : ℚ) - j + 1
          set s0 : ℚ := (k : ℚ) - j
          have hs1 : s1 ≠ 0 := by
            have : (j : ℚ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
            simp only [s1]; linarith
          have hs0 : s0 ≠ 0 := by
            have : (j : ℚ) < k := by exact_mod_cast (by omega : j < k)
            simp only [s0]; linarith
          have hpos_kj : ((k - j - 1).factorial : ℚ) ≠ 0 := by positivity
          field_simp [hpos_j, hpos_j1, hpos_kj, hs1, hs0]
          simp only [s1, s0]
          ring

private lemma phi_lagP_mul_X_pow (k m : ℕ) (hm : m ≤ k) :
    phi (lagP k * Polynomial.X ^ m) = if m = k then (k.factorial : ℚ) ^ 2 else 0 := by
  unfold lagP
  rw [Finset.sum_mul, phi_sum]
  have hterm : ∀ j ∈ range (k + 1),
      phi (Polynomial.monomial j ((-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * (k.factorial : ℚ) / (j.factorial : ℚ)) *
        Polynomial.X ^ m) =
      (k.factorial : ℚ) * ((-1 : ℚ) ^ (k + j) * (k.choose j : ℚ) * (((j + m).descFactorial m : ℕ) : ℚ)) := by
    intro j _
    rw [Polynomial.monomial_mul_X_pow, phi_monomial]
    have hdf : (((j + m).descFactorial m : ℕ) : ℚ) * (j.factorial : ℚ) = ((j + m).factorial : ℚ) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (j + m) m
      have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ j + m by omega)
      rw [show j + m - m = j by omega] at h2
      have hnat : (j + m).descFactorial m * j.factorial = (j + m).factorial := by
        rw [h1]; linarith [h2]
      exact_mod_cast hnat
    have hpos : (j.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hpos]
    rw [← hdf]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alt_choose_sum_falling k m m hm]
  split_ifs <;> ring

private lemma phi_lagP_mul_X_add_one_pow (k m : ℕ) (hm : m ≤ k) :
    phi (lagP k * (Polynomial.X + 1 : Polynomial ℚ) ^ m) =
      if m = k then (k.factorial : ℚ) ^ 2 else 0 := by
  rw [add_pow]
  simp only [one_pow, mul_one, Finset.mul_sum, phi_sum]
  have hterm : ∀ r ∈ range (m + 1),
      phi (lagP k * (Polynomial.X ^ r * ((m.choose r : ℕ) : Polynomial ℚ))) =
        (m.choose r : ℚ) * phi (lagP k * Polynomial.X ^ r) := by
    intro r _
    rw [show lagP k * (Polynomial.X ^ r * ((m.choose r : ℕ) : Polynomial ℚ)) =
      Polynomial.C (m.choose r : ℚ) * (lagP k * Polynomial.X ^ r) by
        rw [map_natCast]; ring, phi_C_mul]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with heq
  · subst heq
    rw [Finset.sum_eq_single m]
    · rw [phi_lagP_mul_X_pow m m le_rfl]
      simp
    · intro r hr hne
      have hrm : r < m := by
        have := Finset.mem_range.mp hr; omega
      rw [phi_lagP_mul_X_pow m r (by omega), if_neg (by omega), mul_zero]
    · intro hm'; exact absurd (Finset.mem_range.mpr (by omega)) hm'
  · refine Finset.sum_eq_zero fun r hr => ?_
    have hrk : r < k := by
      have := Finset.mem_range.mp hr; omega
    rw [phi_lagP_mul_X_pow k r (by omega), if_neg (by omega), mul_zero]

/-- Power series `B 0 = 1`, `B (k + 1) = ∑_n (φ(p_k(t) (t + 1)^{n+k}) / (k!)^2) X^n`. -/
private noncomputable def B : ℕ → PowerSeries ℚ
  | 0 => 1
  | k + 1 => PowerSeries.mk fun n =>
      phi (lagP k * (Polynomial.X + 1 : Polynomial ℚ) ^ (n + k)) / ((k.factorial : ℚ) ^ 2)

private lemma B_const (k : ℕ) : PowerSeries.constantCoeff (B k) = 1 := by
  rcases k with _ | k
  · simp [B]
  · simp only [B, PowerSeries.constantCoeff_mk, zero_add]
    rw [phi_lagP_mul_X_add_one_pow k k le_rfl, if_pos rfl]
    have hpos : (k.factorial : ℚ) ^ 2 ≠ 0 := by positivity
    exact div_self hpos

private lemma B_one_eq : B 1 = PowerSeries.mk fun n => (c n : ℚ) := by
  ext n
  simp [B, lagP_zero, phi_X_add_one_pow]

private lemma B_rec (k : ℕ) :
    B k = (1 - 2 * PowerSeries.C ((k : ℚ) + 1) * PowerSeries.X) * B (k + 1) -
      PowerSeries.C (((k : ℚ) + 1) ^ 2) * PowerSeries.X ^ 2 * B (k + 2) := by
  have hrec_poly (m : ℕ) :
      phi (lagP (k + 1) * (Polynomial.X + 1 : Polynomial ℚ) ^ m) =
        phi (lagP k * (Polynomial.X + 1 : Polynomial ℚ) ^ (m + 1)) -
        (2 * (k : ℚ) + 2) * phi (lagP k * (Polynomial.X + 1 : Polynomial ℚ) ^ m) -
        (k : ℚ) ^ 2 * (if k = 0 then 0 else phi (lagP (k - 1) * (Polynomial.X + 1 : Polynomial ℚ) ^ m)) := by
    rcases k with _ | k
    · simp only [Nat.cast_zero, mul_zero, zero_add, zero_pow (show 2 ≠ 0 by decide),
        ↓reduceIte, sub_zero]
      have h : lagP 1 * (Polynomial.X + 1 : Polynomial ℚ) ^ m =
          lagP 0 * (Polynomial.X + 1 : Polynomial ℚ) ^ (m + 1) -
          Polynomial.C 2 * (lagP 0 * (Polynomial.X + 1 : Polynomial ℚ) ^ m) := by
        rw [lagP_one, lagP_zero, pow_succ]; simp only [map_ofNat]; ring
      rw [h, phi_sub, phi_C_mul]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h : lagP (k + 2) * (Polynomial.X + 1 : Polynomial ℚ) ^ m =
          lagP (k + 1) * (Polynomial.X + 1 : Polynomial ℚ) ^ (m + 1) -
          Polynomial.C (2 * ((k + 1 : ℕ) : ℚ) + 2) * (lagP (k + 1) * (Polynomial.X + 1 : Polynomial ℚ) ^ m) -
          Polynomial.C (((k + 1 : ℕ) : ℚ) ^ 2) * (lagP k * (Polynomial.X + 1 : Polynomial ℚ) ^ m) := by
        rw [lagP_rec k, pow_succ]
        push_cast
        simp only [map_add, map_mul, map_ofNat, map_one, map_pow]
        ring
      rw [h, phi_sub, phi_sub, phi_C_mul, phi_C_mul]
  have hc2 : (2 : PowerSeries ℚ) * PowerSeries.C ((k : ℚ) + 1) = PowerSeries.C (2 * ((k : ℚ) + 1)) := by
    rw [map_mul, map_ofNat]
  rw [hc2]
  ext n
  rw [map_sub, sub_mul, one_mul, map_sub, mul_assoc (PowerSeries.C (2 * ((k : ℚ) + 1))),
    mul_assoc (PowerSeries.C (((k : ℚ) + 1) ^ 2)), PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  rcases n with _ | _ | n
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, B_const, PowerSeries.coeff_zero_X_mul,
      pow_two, mul_assoc, mul_zero, sub_zero]
  · simp only [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      mul_zero, sub_zero]
    have hconst : PowerSeries.coeff 0 (B (k + 1)) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, B_const]
    rw [hconst, mul_one]
    have hp := hrec_poly k
    rw [phi_lagP_mul_X_add_one_pow (k + 1) k (by omega), if_neg (by omega),
      phi_lagP_mul_X_add_one_pow k k le_rfl, if_pos rfl] at hp
    rcases k with _ | k
    · simp only [B, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        PowerSeries.coeff_mk, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
        one_pow, div_one] at hp ⊢
      linarith
    · simp only [B, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hp ⊢
      have hfk : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpos1 : (k.factorial : ℚ) ≠ 0 := by positivity
      have hpos2 : ((k : ℚ) + 1) ≠ 0 := by positivity
      rw [show 1 + (k + 1) = k + 1 + 1 by omega, show 1 + k = k + 1 by omega]
      rw [hfk] at hp ⊢
      push_cast at hp ⊢
      field_simp [hpos1, hpos2]
      linarith
  · simp only [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
    have hp := hrec_poly (n + 1 + k)
    rw [show n + 1 + k + 1 = n + 2 + k by omega] at hp
    rcases k with _ | k
    · simp only [B, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_mk,
        Nat.add_zero, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, one_pow, div_one, zero_pow (show 2 ≠ 0 by decide), mul_zero, sub_zero] at hp ⊢
      rw [show n + 1 = n + 1 by rfl]
      linarith
    · simp only [B, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hp ⊢
      have hfk1 : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfk2 : ((k + 2).factorial : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hpos0 : (k.factorial : ℚ) ≠ 0 := by positivity
      have hpos1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      have hpos2 : ((k : ℚ) + 2) ≠ 0 := by positivity
      rw [show n + 1 + 1 + k = n + 1 + (k + 1) by omega,
        show n + 1 + 1 + (k + 1) = n + 2 + (k + 1) by omega,
        show n + (k + 2) = n + 1 + (k + 1) by omega]
      rw [hfk1, hfk2]
      push_cast at hp ⊢
      field_simp [hpos0, hpos1, hpos2]
      linear_combination (((k : ℚ) + 2) ^ 2) * hp

private lemma isUnit_B (k : ℕ) : IsUnit (B k) :=
  (PowerSeries.isUnit_iff_constantCoeff).mpr (by rw [B_const]; exact isUnit_one)

private noncomputable def Binv (k : ℕ) : PowerSeries ℚ :=
  ↑((isUnit_B k).unit⁻¹)

private lemma B_mul_Binv (k : ℕ) : B k * Binv k = 1 :=
  (isUnit_B k).mul_val_inv

private noncomputable def T_sol (k : ℕ) : PowerSeries ℚ :=
  (1 - 2 * PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) * (B (k + 1) * Binv k)

private lemma T_sol_isCF : IsGladkovskiiCF T_sol := by
  intro k
  have hBk : B k * Binv k = 1 := B_mul_Binv k
  have hBk1 : B (k + 1) * Binv (k + 1) = 1 := B_mul_Binv (k + 1)
  have hrec := B_rec k
  unfold T_sol
  have hstep : 1 - (1 - 2 * PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) * (B (k + 1) * Binv k) =
      -(PowerSeries.C (((k : ℚ) + 1) ^ 2) * PowerSeries.X ^ 2 * B (k + 2) * Binv k) := by
    linear_combination hrec * Binv k - hBk
  rw [hstep]
  have hC12 : PowerSeries.C (((k + 1 : ℕ) : ℚ) + 1) = PowerSeries.C ((k : ℚ) + 2) := by
    congr 1; push_cast; ring
  rw [hC12]
  linear_combination
    - PowerSeries.X ^ 2 * PowerSeries.C (((k : ℚ) + 1) ^ 2) * (1 - 2 * PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) *
      (1 - 2 * PowerSeries.X * PowerSeries.C ((k : ℚ) + 2)) * B (k + 2) * Binv k * hBk1 -
    PowerSeries.X ^ 2 * PowerSeries.C (((k : ℚ) + 1) ^ 2) * (1 - 2 * PowerSeries.X * PowerSeries.C ((k : ℚ) + 2)) *
      B (k + 2) * Binv (k + 1) * (hrec * Binv k - hBk)

private lemma isCF_unique (T1 T2 : ℕ → PowerSeries ℚ)
    (h1 : IsGladkovskiiCF T1) (h2 : IsGladkovskiiCF T2) : T1 = T2 := by
  have hcoeff : ∀ n k, PowerSeries.coeff n (T1 k) = PowerSeries.coeff n (T2 k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k
      have e1 := h1 k
      have e2 := h2 k
      set Bk : PowerSeries ℚ := (1 - 2 * PowerSeries.X * PowerSeries.C ((k : ℚ) + 1)) *
        (1 - 2 * PowerSeries.X * PowerSeries.C ((k : ℚ) + 2))
      have hdiff : Bk * (T1 k - T2 k) =
          PowerSeries.X ^ 2 * PowerSeries.C (((k : ℚ) + 1) ^ 2) * (T1 k * T1 (k + 1) - T2 k * T2 (k + 1)) := by
        linear_combination e1 - e2
      have hBk0 : PowerSeries.coeff 0 Bk = 1 := by
        simp [Bk, PowerSeries.coeff_zero_eq_constantCoeff]
      have hLHS : PowerSeries.coeff n (Bk * (T1 k - T2 k)) = PowerSeries.coeff n (T1 k - T2 k) := by
        rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_eq_single 0]
        · simp [hBk0]
        · intro i hi hne
          have hlt : n - i < n := by
            have := Finset.mem_range.mp hi; omega
          have hzero : PowerSeries.coeff (n - i) (T1 k - T2 k) = 0 := by
            rw [map_sub, ih (n - i) hlt k, sub_self]
          rw [hzero, mul_zero]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
      have hRHS : PowerSeries.coeff n
          (PowerSeries.X ^ 2 * PowerSeries.C (((k : ℚ) + 1) ^ 2) * (T1 k * T1 (k + 1) - T2 k * T2 (k + 1))) = 0 := by
        rw [show PowerSeries.X ^ 2 * PowerSeries.C (((k : ℚ) + 1) ^ 2) * (T1 k * T1 (k + 1) - T2 k * T2 (k + 1)) =
          PowerSeries.C (((k : ℚ) + 1) ^ 2) * (PowerSeries.X * (PowerSeries.X * (T1 k * T1 (k + 1) - T2 k * T2 (k + 1)))) by
            ring]
        rw [PowerSeries.coeff_C_mul]
        rcases n with _ | _ | m
        · simp [PowerSeries.coeff_zero_X_mul]
        · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
        · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
          simp only [map_sub, PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have hsum : ∑ i ∈ range (m + 1),
              PowerSeries.coeff i (T1 k) * PowerSeries.coeff (m - i) (T1 (k + 1)) =
              ∑ i ∈ range (m + 1),
              PowerSeries.coeff i (T2 k) * PowerSeries.coeff (m - i) (T2 (k + 1)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hle : i ≤ m := by simpa [Finset.mem_range] using hi
            rw [ih i (by omega) k, ih (m - i) (by omega) (k + 1)]
          rw [hsum, sub_self, mul_zero]
      have hsub := congrArg (PowerSeries.coeff n) hdiff
      rw [hLHS, hRHS, map_sub] at hsub
      linarith
  funext k; ext n; exact hcoeff n k

private lemma ogf_eq_T0 :
    ogf * (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) = T_sol 0 * PowerSeries.X := by
  have hB0 : Binv 0 = 1 := by
    have h := B_mul_Binv 0
    simp only [B, one_mul] at h
    exact h
  have hT0 : T_sol 0 = (1 - 2 * PowerSeries.X) * B 1 := by
    unfold T_sol
    rw [hB0]
    simp only [Nat.cast_zero, zero_add, map_one, mul_one]
  rw [hT0, B_one_eq]
  have hogf : ogf * (1 - PowerSeries.X) = PowerSeries.mk (fun n => (c n : ℚ)) * PowerSeries.X := by
    ext n
    rw [mul_sub, mul_one, map_sub]
    rcases n with _ | m
    · have h0 : a 0 = 0 := by decide
      simp [ogf, h0, PowerSeries.coeff_zero_mul_X]
    · simp only [ogf, PowerSeries.coeff_mk, PowerSeries.coeff_succ_mul_X]
      have h := ha_succ m
      have hq : (a (m + 1) : ℚ) = (a m : ℚ) + (c m : ℚ) := by exact_mod_cast h
      linarith
  linear_combination (1 - 2 * PowerSeries.X) * hogf

private lemma part3 :
    (∃! T : ℕ → PowerSeries ℚ, IsGladkovskiiCF T) ∧
    ∀ T : ℕ → PowerSeries ℚ, IsGladkovskiiCF T →
      ogf * (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) = T 0 * PowerSeries.X := by
  refine ⟨⟨T_sol, T_sol_isCF, fun T hT => isCF_unique T T_sol hT T_sol_isCF⟩, fun T hT => ?_⟩
  rw [isCF_unique T T_sol hT T_sol_isCF]
  exact ogf_eq_T0

end OMA_A002104_C2

theorem OMA.solution : type_of% @OMA.S_oeis_a002104_c2.main :=
  ⟨OMA_A002104_C2.part1,
    ⟨OMA_A002104_C2.egf_eq, OMA_A002104_C2.negLogOneSub_ode, OMA_A002104_C2.negLogOneSub_const,
     OMA_A002104_C2.egf_ode1, OMA_A002104_C2.egf_ode2, OMA_A002104_C2.forberg_rec⟩,
    OMA_A002104_C2.part3⟩
