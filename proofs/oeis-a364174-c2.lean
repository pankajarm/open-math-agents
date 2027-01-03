import OMAStatements.S_oeis_a364174_c2
import Mathlib

/-!
Proof of `OMA.S_oeis_a364174_c2.main` (OEIS A364174).

Review status (live `open_review.json` and `community_review.json`):
`oeis-a364174` is absent from both live review files (not flagged, not ruled faithful).

Proof structure:
1. Integrality of `a n` (adapted from `@murkspi` PR #289651 on `main`, blob `678e4e865370`).
2. Jacobsthal-Kazandzidis `p`-adic congruence engine `LtsJacobsthal` (adapted from `@Volkopat`
   PR #31349, `proofs/oeis-a364181.lean`).
3. Uniform Gamma-to-Pochhammer factorization
   `a M = C(9M, 5M) * ∏ k < M, ((4M - k) * (3M/2 - k)) / ((9M/2 - k) * (7M/2 - k))`,
   which splits `a (p * M) / a M` into `rho(9M, 5M) * R(4pM) * R(3pM/2) / (R(9pM/2) * R(7pM/2))`,
   each congruent to `1 mod p^(3r)` for every prime `p ≥ 5` and `n, r ≥ 1`.

Credits:
- `@xor2k` (original statement PR #50209 and first proof PR #50217)
- `@oneski` (shorter proof PR #214678)
- `@murkspi` (current shortest proof on `main`, PR #289651, blob `678e4e865370`, adapted for Part 1)
- `@Volkopat` (`proofs/oeis-a364181.lean`, PR #31349, `LtsJacobsthal` engine adapted for Part 2)
- `@pankajarm` (this Kind-A correction edition adding and proving Bala's supercongruences)
-/

namespace OMA.PA

open OMA.S_oeis_a364174_c2

open Nat

lemma hd {X Q : ℕ} (c d : ℕ) (h : c * d = 90 := by norm_num) : c * X / Q = 90 * X / Q / d := by
  rw [Nat.div_div_eq_div_mul, ← h, mul_right_comm, Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))]

lemma fe (m q : ℕ) :
    10 * m / q + 9 * m / q + 6 * m / q + m / q ≤ 18 * m / q + 5 * m / q + 3 * m / q := by
  have h1 := hd (X := m) (Q := q) 1 90
  rw [one_mul] at h1
  rw [h1, hd 3 30, hd 5 18, hd 6 15, hd 9 10, hd 10 9, hd 18 5]
  obtain ⟨t, r, hr, h⟩ : ∃ t r, r < 90 ∧ 90 * m / q = 90 * t + r := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ 90).symm⟩
  rw [h]
  interval_cases r <;> omega

lemma fg (N Q : ℕ) :
    5 * N / Q + 3 * N / Q + 2 * N / Q ≤ 9 * N / Q + N / Q := by
  have h1 := hd (X := N) (Q := Q) 1 90
  rw [one_mul] at h1
  rw [h1, hd 2 45, hd 3 30, hd 5 18, hd 9 10]
  obtain ⟨t, r, hr, h⟩ : ∃ t r, r < 90 ∧ 90 * N / Q = 90 * t + r := ⟨_, _, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod _ 90).symm⟩
  rw [h]
  interval_cases r <;> omega

lemma fo (k q : ℕ) :
    (5 * k + 2) / q + (3 * k + 1) / q + (2 * k + 1) / q ≤ (9 * k + 4) / q + (k) / q := by
  have h1 : (k) / q = (2 * k + 1) / (2 * q) := by
    rw [← Nat.div_div_eq_div_mul]; congr 1; omega
  have h (c a) (e : c * (2 * k + 1) / 2 = a) : a / q = c * (2 * k + 1) / (2 * q) := by
    rw [← e, Nat.div_div_eq_div_mul]
  rw [h1, h 3 (3 * k + 1) (by omega), h 5 (5 * k + 2) (by omega), h 9 (9 * k + 4) (by omega), h 2 (2 * k + 1) (by omega)]
  exact fg (2 * k + 1) (2 * q)

lemma fv (p n B : ℕ) (hp : p.Prime) (h : n < B) :
    (n !).factorization p = ∑ i ∈ Finset.Ico 1 B, n / p ^ i := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  exact padicValNat_factorial (lt_of_le_of_lt (Nat.log_le_self _ _) h)

lemma fm (a b p : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb]; rfl

lemma de (m : ℕ) :
    (10 * m)! * (9 * m)! * (6 * m)! * (m)! ∣ (18 * m)! * (5 * m)! * (3 * m)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [fm]
    simp (disch := omega) only [fv p _ (18 * m + 1) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => fe m (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma dd (k : ℕ) :
    (5 * k + 2)! * (3 * k + 1)! * (2 * k + 1)! ∣ (9 * k + 4)! * (k)! := by
  rw [← Nat.factorization_le_iff_dvd (by positivity) (by positivity)]
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity) only [fm]
    simp (disch := omega) only [fv p _ (9 * k + 5) hp, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => fo k (p ^ i))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma of (j : ℕ) : (2 * j + 1)! = (2 * j + 1)‼ * (2 ^ j * j !) := by
  rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]

lemma ae (m : ℕ) : ∃ z : ℤ, a (2 * m) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := de m
  refine ⟨(c : ℤ), ?_⟩
  unfold a
  have e0 : (9 * ((2 * m : ℕ) : ℝ) + 1) = ((18 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e1 : (5 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((5 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : (3 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((3 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e3 : (5 * ((2 * m : ℕ) : ℝ) + 1) = ((10 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e4 : (9 * ((2 * m : ℕ) : ℝ) / 2 + 1) = ((9 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e5 : (3 * ((2 * m : ℕ) : ℝ) + 1) = ((6 * m : ℕ) : ℝ) + 1 := by push_cast; ring
  have e6 : (((2 * m : ℕ) : ℝ) / 2 + 1) = ((m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, e6]
  simp only [Real.Gamma_nat_eq_factorial]
  have hc' : ((((18 * m)! * (5 * m)! * (3 * m)! : ℕ) : ℝ)) =
      ((((10 * m)! * (9 * m)! * (6 * m)! * (m)! * c : ℕ) : ℝ)) := by rw [hc]
  rw [div_eq_iff (by positivity)]
  push_cast at hc' ⊢
  rw [hc']; ring

lemma ao (k : ℕ) : ∃ z : ℤ, a (2 * k + 1) = (z : ℝ) := by
  obtain ⟨c, hc⟩ := dd k
  refine ⟨(2 ^ (4 * k + 2) * c : ℕ), ?_⟩
  unfold a
  have e0 : (9 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((18 * k + 9 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e1 : (5 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((5 * k + 2 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e2 : (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((3 * k + 1 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e3 : (5 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((10 * k + 5 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e4 : (9 * ((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((9 * k + 4 : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  have e5 : (3 * ((2 * k + 1 : ℕ) : ℝ) + 1) = ((6 * k + 3 : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have e6 : (((2 * k + 1 : ℕ) : ℝ) / 2 + 1) = ((k : ℕ) : ℝ) + 1 + 1 / 2 := by
    push_cast; ring
  rw [e0, e1, e2, e3, e4, e5, e6, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half, Real.Gamma_nat_add_one_add_half]
  simp only [Real.Gamma_nat_eq_factorial]
  have d5 : ((2 * (5 * k + 2) + 1 : ℕ)‼ : ℝ) =
      (((10 * k + 5)! : ℕ) : ℝ) / (2 ^ (5 * k + 2) * (((5 * k + 2)! : ℕ) : ℝ)) := by
    have h := of (5 * k + 2)
    have h2 : 2 * (5 * k + 2) + 1 = 10 * k + 5 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d3 : ((2 * (3 * k + 1) + 1 : ℕ)‼ : ℝ) =
      (((6 * k + 3)! : ℕ) : ℝ) / (2 ^ (3 * k + 1) * (((3 * k + 1)! : ℕ) : ℝ)) := by
    have h := of (3 * k + 1)
    have h2 : 2 * (3 * k + 1) + 1 = 6 * k + 3 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d9 : ((2 * (9 * k + 4) + 1 : ℕ)‼ : ℝ) =
      (((18 * k + 9)! : ℕ) : ℝ) / (2 ^ (9 * k + 4) * (((9 * k + 4)! : ℕ) : ℝ)) := by
    have h := of (9 * k + 4)
    have h2 : 2 * (9 * k + 4) + 1 = 18 * k + 9 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  have d1 : ((2 * (k) + 1 : ℕ)‼ : ℝ) =
      (((2 * k + 1)! : ℕ) : ℝ) / (2 ^ (k) * (((k)! : ℕ) : ℝ)) := by
    have h := of (k)
    have h2 : 2 * (k) + 1 = 2 * k + 1 := by ring
    rw [h2] at h ⊢
    rw [h]; push_cast; field_simp
  rw [d5, d3, d9, d1]
  have hcr : (c : ℝ) = ((((9 * k + 4)! * (k)! : ℕ) : ℝ)) /
      ((((5 * k + 2)! * (3 * k + 1)! * (2 * k + 1)! : ℕ) : ℝ)) := by
    rw [eq_div_iff (by positivity), hc]; push_cast; ring
  have hs : √Real.pi ≠ 0 := by positivity
  push_cast at hcr ⊢
  rw [hcr]
  field_simp
  ring

end OMA.PA

namespace LtsJacobsthal
open Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- `D p e x` : the rational `x` lies in `p^e * ℤ_(p)`. -/
def D (p e : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x * (b : ℚ) = (p : ℚ) ^ e * (a : ℚ)

lemma D.zero (e : ℕ) : D p e 0 := ⟨0, 1, hp.out.not_dvd_one, by simp⟩

omit hp in
lemma D.neg {e : ℕ} {x : ℚ} (hx : D p e x) : D p e (-x) := by
  obtain ⟨a, b, hb, h⟩ := hx
  exact ⟨-a, b, hb, by push_cast; linear_combination -h⟩

lemma D.add {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x + y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    linear_combination (b' : ℚ) * h + (b : ℚ) * h'

lemma D.sub {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma D.mul {e f : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p f y) : D p (e + f) (x * y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * a', b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    rw [pow_add]
    linear_combination (y * (b' : ℚ)) * h + ((p : ℚ) ^ e * (a : ℚ)) * h'

omit hp in
lemma D.le {e f : ℕ} {x : ℚ} (hx : D p e x) (hfe : f ≤ e) : D p f x := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hfe
  exact ⟨(p : ℤ) ^ c * a, b, hb, by push_cast; rw [h, pow_add]; ring⟩

lemma D.nat (n : ℕ) : D p 0 (n : ℚ) := ⟨(n : ℤ), 1, hp.out.not_dvd_one, by simp⟩

lemma D.one : D p 0 (1 : ℚ) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.ppow (e : ℕ) : D p e ((p : ℚ) ^ e) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.mul0 {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p 0 y) : D p e (x * y) :=
  (hx.mul hy).le (by omega)

lemma D.mul0' {e : ℕ} {x y : ℚ} (hy : D p 0 y) (hx : D p e x) : D p e (y * x) :=
  (hy.mul hx).le (by omega)

omit hp in
lemma D.inv {u : ℕ} (hu : ¬ p ∣ u) : D p 0 ((u : ℚ)⁻¹) := by
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h
    apply hu
    have h0 : u = 0 := by exact_mod_cast h
    rw [h0]; exact dvd_zero p
  exact ⟨1, u, hu, by rw [inv_mul_cancel₀ hu0]; simp⟩

lemma D.sum {ι : Type*} {e : ℕ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, D p e (f i)) :
    D p e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (D p e) (fun _ _ ha hb => ha.add hb) (D.zero e) h

lemma D.pow {e : ℕ} {x : ℚ} (hx : D p e x) (n : ℕ) : D p (e * n) (x ^ n) := by
  induction n with
  | zero => simpa using (D.one (p := p))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hx

lemma D.cancel {e c : ℕ} {x : ℚ} (h : D p (e + c) ((p : ℚ) ^ c * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, b, hb, ?_⟩
  have hpc : ((p : ℚ) ^ c) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  apply mul_left_cancel₀ hpc
  rw [pow_add] at h
  linear_combination h

lemma D.ucancel {e u : ℕ} {x : ℚ} (hu : ¬ p ∣ u) (h : D p e ((u : ℚ) * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, u * b, ?_, by push_cast; linear_combination h⟩
  intro hd
  rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
  · exact hu h1
  · exact hb h1

lemma D.dvd {e : ℕ} {z : ℤ} (h : D p e (z : ℚ)) : (p : ℤ) ^ e ∣ z := by
  obtain ⟨a, b, hb, h⟩ := h
  have h2 : z * (b : ℤ) = (p : ℤ) ^ e * a := by exact_mod_cast h
  have hc : IsCoprime ((p : ℤ) ^ e) (b : ℤ) := by
    have h3 : Nat.Coprime (p ^ e) b :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hb)
    have h4 := Nat.isCoprime_iff_coprime.mpr h3
    simpa using h4
  exact hc.dvd_of_dvd_mul_right ⟨a, h2⟩

/-! ### index sets -/

/-- the integers `0 < i < L` prime to `p` -/
def U (p L : ℕ) : Finset ℕ := (Finset.range L).filter (fun i => ¬ p ∣ i)

lemma mem_U {p L i : ℕ} : i ∈ U p L ↔ i < L ∧ ¬ p ∣ i := by
  simp [U]

omit hp in
lemma sum_U_blocks {q : ℕ} (hpq : p ∣ q) (f : ℕ → ℚ) (t : ℕ) :
    ∑ i ∈ U p (t * q), f i = ∑ h ∈ Finset.range t, ∑ u ∈ U p q, f (h * q + u) := by
  induction t with
  | zero => simp [U]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold U
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, add_one_mul,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : p ∣ t * q + x ↔ p ∣ x := Nat.dvd_add_right (dvd_mul_of_dvd_right hpq t)
    simp only [h1]

lemma prod_range_mul_split {M : Type*} [CommMonoid M] (m n : ℕ) (hm : 0 < m)
    (f : ℕ → M) :
    ∏ k ∈ Finset.range (m * n), f k =
      (∏ k ∈ (Finset.range (m * n)).filter (fun k => ¬ m ∣ k), f k) *
        ∏ c ∈ Finset.range n, f (m * c) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (m * n)) (fun k => m ∣ k), mul_comm]
  congr 1
  have h1 : (Finset.range (m * n)).filter (fun k => m ∣ k) =
      (Finset.range n).image (fun c => m * c) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, c, rfl⟩
      exact ⟨c, lt_of_mul_lt_mul_left hk (Nat.zero_le m), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by nlinarith, dvd_mul_right m c⟩
  rw [h1, Finset.prod_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hm h

/-! ### binomials as products -/

/-- `Gp n m = ∏_{0 < i < m} (1 - n / i)` (the factor `i = 0` is `1`). -/
def Gp (n : ℚ) (m : ℕ) : ℚ := ∏ i ∈ Finset.range m, (1 - n / (i : ℚ))

omit hp in
lemma choose_mul_eq (n k : ℕ) :
    (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (n : ℚ) * (-1) ^ k * Gp n (k + 1) := by
  induction k with
  | zero => simp [Gp]
  | succ k ih =>
    have h1 : (n.choose (k + 1 + 1) : ℚ) * ((k : ℚ) + 1 + 1) =
        (n.choose (k + 1) : ℚ) * ((n : ℚ) - ((k : ℚ) + 1)) := by
      rcases le_or_gt (k + 1) n with h | h
      · have h2 := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq n (k + 1))
        push_cast [Nat.cast_sub h] at h2
        linarith
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1 + 1), Nat.choose_eq_zero_of_lt h]
        simp
    have hG : Gp n (k + 1 + 1) = Gp n (k + 1) * (1 - (n : ℚ) / ((k : ℚ) + 1)) := by
      unfold Gp
      rw [Finset.prod_range_succ]
      push_cast
      ring
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h3 : (n : ℚ) * (-1) ^ (k + 1) * (Gp n (k + 1) * (1 - (n : ℚ) / ((k : ℚ) + 1))) =
        ((n : ℚ) * (-1) ^ k * Gp n (k + 1)) * (((n : ℚ) - ((k : ℚ) + 1)) / ((k : ℚ) + 1)) := by
      field_simp
      ring
    have h4 : ((n.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) * (((n : ℚ) - ((k : ℚ) + 1)) / ((k : ℚ) + 1)) =
        (n.choose (k + 1) : ℚ) * ((n : ℚ) - ((k : ℚ) + 1)) := by
      field_simp
    push_cast
    rw [hG, h3, ← ih, h4, ← h1]

omit hp in
lemma choose_mul_eq' (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℚ) * (k : ℚ) = -((n : ℚ) * (-1) ^ k * Gp n k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := choose_mul_eq n k'
  push_cast
  rw [h, pow_succ]
  ring

/-- `R p x L = ∏_{0 < i < L, p ∤ i} (1 - x / i)` -/
def R (p : ℕ) (x : ℚ) (L : ℕ) : ℚ := ∏ i ∈ U p L, (1 - x / (i : ℚ))

omit hp in
lemma Gp_split (hp0 : 0 < p) (x : ℚ) (j : ℕ) :
    Gp x (p * j) = R p x (p * j) * Gp (x / p) j := by
  unfold Gp R U
  rw [prod_range_mul_split p j hp0]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  push_cast
  rw [div_div]

lemma choose_ratio (hp2 : p ≠ 2) (n j : ℕ) :
    ((p * n).choose (p * j) : ℚ) = (n.choose j : ℚ) * R p ((p * n : ℕ) : ℚ) (p * j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [R, U]
  have hp0 : 0 < p := hp.out.pos
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h1 := choose_mul_eq' (p * n) (p * j) (by nlinarith)
  have h2 := choose_mul_eq' n j hj
  have h3 := Gp_split hp0 ((p * n : ℕ) : ℚ) j
  have h4 : ((p * n : ℕ) : ℚ) / (p : ℚ) = (n : ℚ) := by
    push_cast
    field_simp
  have h5 : (-1 : ℚ) ^ (p * j) = (-1) ^ j := by
    rw [pow_mul, hodd.neg_one_pow]
  rw [h3, h4, h5] at h1
  have hpj : ((p * j : ℕ) : ℚ) ≠ 0 := by
    have : 0 < p * j := Nat.mul_pos hp0 hj
    positivity
  have hj0 : (j : ℚ) ≠ 0 := by positivity
  have hpq : (p : ℚ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hpj
  rw [h1]
  push_cast
  have h6 : (n : ℚ) * (-1) ^ j * Gp n j = -((n.choose j : ℚ) * (j : ℚ)) := by rw [h2]; ring
  linear_combination (-(p : ℚ) * R p ((p : ℚ) * (n : ℚ)) (p * j)) * h6

/-! ### expansions of `1/(u+a)^j` -/

lemma D.pow0 {x : ℚ} (hx : D p 0 x) (n : ℕ) : D p 0 (x ^ n) :=
  (hx.pow n).le (Nat.zero_le _)

lemma D.two : D p 0 (2 : ℚ) := by simpa using D.nat (p := p) 2

lemma D.three : D p 0 (3 : ℚ) := by simpa using D.nat (p := p) 3

lemma exp1_D {s : ℕ} {u v a : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : v = u + a)
    (hu : D p 0 u⁻¹) (hv : D p 0 v⁻¹) (ha : D p s a) :
    D p (4 * s) (v⁻¹ - (u⁻¹ - a * u⁻¹ ^ 2 + a ^ 2 * u⁻¹ ^ 3 - a ^ 3 * u⁻¹ ^ 4)) := by
  have h1 : v⁻¹ - (u⁻¹ - a * u⁻¹ ^ 2 + a ^ 2 * u⁻¹ ^ 3 - a ^ 3 * u⁻¹ ^ 4) =
      a ^ 4 * u⁻¹ ^ 4 * v⁻¹ := by
    subst h
    field_simp
    ring
  rw [h1]
  exact (((ha.pow 4).mul0 (hu.pow0 4)).mul0 hv).le (by omega)

lemma exp2_D {s : ℕ} {u v a : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : v = u + a)
    (hu : D p 0 u⁻¹) (hu' : D p 0 u) (hv : D p 0 v⁻¹) (ha : D p s a) :
    D p (2 * s) (v⁻¹ ^ 2 - (u⁻¹ ^ 2 - 2 * a * u⁻¹ ^ 3)) := by
  have h1 : v⁻¹ ^ 2 - (u⁻¹ ^ 2 - 2 * a * u⁻¹ ^ 3) =
      a ^ 2 * ((3 * u + 2 * a) * u⁻¹ ^ 3 * v⁻¹ ^ 2) := by
    subst h
    field_simp
    ring
  rw [h1]
  have ha0 : D p 0 a := ha.le (Nat.zero_le _)
  have h2 : D p 0 (3 * u + 2 * a) := (D.three.mul0 hu').add (D.two.mul0 ha0)
  exact ((ha.pow 2).mul0 ((h2.mul0 (hu.pow0 3)).mul0 (hv.pow0 2))).le (by omega)

lemma exp3_D {s : ℕ} {u v a : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : v = u + a)
    (hu : D p 0 u⁻¹) (hu' : D p 0 u) (hv : D p 0 v⁻¹) (ha : D p s a) :
    D p (2 * s) (v⁻¹ ^ 3 - (u⁻¹ ^ 3 - 3 * a * u⁻¹ ^ 4)) := by
  have h1 : v⁻¹ ^ 3 - (u⁻¹ ^ 3 - 3 * a * u⁻¹ ^ 4) =
      a ^ 2 * ((2 * (3 * u ^ 2) + 2 * (2 * (2 * (u * a))) + 3 * a ^ 2) * u⁻¹ ^ 4 * v⁻¹ ^ 3) := by
    subst h
    field_simp
    ring
  rw [h1]
  have ha0 : D p 0 a := ha.le (Nat.zero_le _)
  have h2 : D p 0 (2 * (3 * u ^ 2) + 2 * (2 * (2 * (u * a))) + 3 * a ^ 2) :=
    ((D.two.mul0 (D.three.mul0 (hu'.pow0 2))).add
      (D.two.mul0 (D.two.mul0 (D.two.mul0 (hu'.mul0 ha0))))).add (D.three.mul0 (ha0.pow0 2))
  exact ((ha.pow 2).mul0 ((h2.mul0 (hu.pow0 4)).mul0 (hv.pow0 3))).le (by omega)

/-! ### products -/

lemma prod_expand2 {ι : Type*} [DecidableEq ι] (hp2 : ¬ p ∣ 2) (s : Finset ι)
    (a : ι → ℚ) (x : ℚ) (hx : D p 0 x) (ha : ∀ i ∈ s, D p 0 (a i)) :
    ∃ W : ℚ, D p 0 W ∧ ∏ i ∈ s, (1 - x * a i) =
      1 - x * (∑ i ∈ s, a i) + x ^ 2 * (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) +
        x ^ 3 * W := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, D.zero 0, by simp⟩
  | insert b s hb ih =>
    obtain ⟨W, hW, hprod⟩ := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hab := ha b (Finset.mem_insert_self b s)
    have hS1 : D p 0 (∑ i ∈ s, a i) :=
      D.sum s a fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hS2 : D p 0 (∑ i ∈ s, a i ^ 2) :=
      D.sum s _ fun i hi => (ha i (Finset.mem_insert_of_mem hi)).pow0 2
    have h2 : D p 0 ((2 : ℚ)⁻¹) := by simpa using D.inv (p := p) hp2
    have hE : D p 0 (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) := by
      rw [div_eq_mul_inv]
      exact ((hS1.pow0 2).sub hS2).mul0 h2
    refine ⟨W - a b * (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) - x * a b * W, ?_, ?_⟩
    · exact (hW.sub (hab.mul0 hE)).sub ((hx.mul0 hab).mul0 hW)
    · rw [Finset.prod_insert hb, Finset.sum_insert hb, Finset.sum_insert hb, hprod]
      ring

/-! ### symmetries of `U p q` -/

omit hp in
lemma sum_U_reflect {q : ℕ} (hpq : p ∣ q) (f : ℕ → ℚ) :
    ∑ u ∈ U p q, f u = ∑ u ∈ U p q, f (q - u) := by
  symm
  have hmem : ∀ u ∈ U p q, q - u ∈ U p q := by
    intro u hu
    obtain ⟨hlt, hnd⟩ := mem_U.mp hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hnd (dvd_zero p)
    refine mem_U.mpr ⟨by omega, ?_⟩
    intro hd
    have h1 : q - u + u = q := Nat.sub_add_cancel (le_of_lt hlt)
    have h2 : p ∣ q - u + u := by rw [h1]; exact hpq
    exact hnd ((Nat.dvd_add_right hd).mp h2)
  have hinv : ∀ u ∈ U p q, q - (q - u) = u := by
    intro u hu
    obtain ⟨hlt, _⟩ := mem_U.mp hu
    omega
  exact Finset.sum_nbij' (fun u => q - u) (fun u => q - u) hmem hmem hinv hinv
    (fun u _ => rfl)

omit hp in
lemma sum_U_double {q : ℕ} (hp' : p.Prime) (hp2 : ¬ p ∣ 2) (hpq : p ∣ q)
    (hq : Nat.Coprime q 2) (f : ℕ → ℚ) :
    ∑ u ∈ U p q, f (2 * u % q) = ∑ u ∈ U p q, f u := by
  have hinj : Set.InjOn (fun u => 2 * u % q) (U p q : Set ℕ) := by
    intro u hu v hv h
    have hu' := mem_U.mp (Finset.mem_coe.mp hu)
    have hv' := mem_U.mp (Finset.mem_coe.mp hv)
    have h1 : 2 * u ≡ 2 * v [MOD q] := h
    have h2 : u ≡ v [MOD q] := Nat.ModEq.cancel_left_of_coprime hq h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hu'.1 hv'.1
  have himg : (U p q).image (fun u => 2 * u % q) = U p q := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hu' := mem_U.mp hu
      have hq0 : 0 < q := by omega
      refine mem_U.mpr ⟨Nat.mod_lt _ hq0, ?_⟩
      intro hd
      have h3 : p ∣ 2 * u := (Nat.dvd_mod_iff hpq).mp hd
      rcases (Nat.Prime.dvd_mul hp').mp h3 with h4 | h4
      · exact hp2 h4
      · exact hu'.2 h4
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ u ∈ U p q, f (2 * u % q)
      = ∑ w ∈ (U p q).image (fun u => 2 * u % q), f w := by
        rw [Finset.sum_image hinj]
    _ = ∑ u ∈ U p q, f u := by rw [himg]

lemma D_inv_pow_congr {s x y : ℕ} (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (h : D p s ((x : ℚ) - (y : ℚ))) (j : ℕ) :
    D p s (((x : ℚ)⁻¹) ^ j - ((y : ℚ)⁻¹) ^ j) := by
  have hx0 : (x : ℚ) ≠ 0 := by
    intro h0
    apply hx
    have h1 : x = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  have hy0 : (y : ℚ) ≠ 0 := by
    intro h0
    apply hy
    have h1 : y = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  have hxx : (x : ℚ) * (x : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hx0
  have hyy : (y : ℚ) * (y : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hy0
  have h1 : D p s ((x : ℚ)⁻¹ - (y : ℚ)⁻¹) := by
    have h2 : (x : ℚ)⁻¹ - (y : ℚ)⁻¹ = -(((x : ℚ) - (y : ℚ)) * ((x : ℚ)⁻¹ * (y : ℚ)⁻¹)) := by
      linear_combination (y : ℚ)⁻¹ * hxx - (x : ℚ)⁻¹ * hyy
    rw [h2]
    exact (h.mul0 (((D.inv hx).mul (D.inv hy)).le (by omega))).neg
  induction j with
  | zero => simpa using D.zero (p := p) s
  | succ j ih =>
    have h3 : ((x : ℚ)⁻¹) ^ (j + 1) - ((y : ℚ)⁻¹) ^ (j + 1) =
        (x : ℚ)⁻¹ * (((x : ℚ)⁻¹) ^ j - ((y : ℚ)⁻¹) ^ j) +
          ((x : ℚ)⁻¹ - (y : ℚ)⁻¹) * ((y : ℚ)⁻¹) ^ j := by ring
    rw [h3]
    exact ((D.inv hx).mul0' ih).add (h1.mul0 ((D.inv hy).pow0 j))

/-! ### power sums over the units below `p^s` -/

/-- `sg p q j = ∑_{0<u<q, p ∤ u} u^(-j)` -/
def sg (p q j : ℕ) : ℚ := ∑ u ∈ U p q, ((u : ℚ)⁻¹) ^ j

lemma sg_scale (hp2 : ¬ p ∣ 2) {s : ℕ} (hs : 1 ≤ s) (j : ℕ) :
    D p s (((2 : ℚ) ^ j - 1) * sg p (p ^ s) j) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hq2 : Nat.Coprime (p ^ s) 2 :=
    Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hp2)
  have h1 : sg p (p ^ s) j = ∑ u ∈ U p (p ^ s), (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ j := by
    unfold sg
    exact (sum_U_double hp.out hp2 hpq hq2 (fun w => ((w : ℚ)⁻¹) ^ j)).symm
  have h2 : D p s (∑ u ∈ U p (p ^ s),
      ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ j - (((2 * u : ℕ) : ℚ)⁻¹) ^ j)) := by
    apply D.sum
    intro u hu
    have hu' := mem_U.mp hu
    have h2u : ¬ p ∣ 2 * u := by
      intro hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with h4 | h4
      · exact hp2 h4
      · exact hu'.2 h4
    have hmod : ¬ p ∣ 2 * u % p ^ s := fun hd => h2u ((Nat.dvd_mod_iff hpq).mp hd)
    apply D_inv_pow_congr hmod h2u
    have h5 : ((2 * u % p ^ s : ℕ) : ℚ) - ((2 * u : ℕ) : ℚ) =
        -((p : ℚ) ^ s * ((2 * u / p ^ s : ℕ) : ℚ)) := by
      have h6 := Nat.div_add_mod (2 * u) (p ^ s)
      have h7 : ((p ^ s * (2 * u / p ^ s) + 2 * u % p ^ s : ℕ) : ℚ) = ((2 * u : ℕ) : ℚ) := by
        rw [h6]
      push_cast at h7 ⊢
      linarith
    rw [h5]
    exact ((D.ppow s).mul0 (D.nat _)).neg
  rw [Finset.sum_sub_distrib, ← h1] at h2
  have h3 : ∑ u ∈ U p (p ^ s), (((2 * u : ℕ) : ℚ)⁻¹) ^ j = ((2 : ℚ)⁻¹) ^ j * sg p (p ^ s) j := by
    unfold sg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    push_cast
    rw [mul_inv, mul_pow]
  rw [h3] at h2
  have h4 : ((2 : ℚ) ^ j - 1) * sg p (p ^ s) j =
      (2 : ℚ) ^ j * (sg p (p ^ s) j - ((2 : ℚ)⁻¹) ^ j * sg p (p ^ s) j) := by
    have h5 : (2 : ℚ) ^ j * ((2 : ℚ)⁻¹) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (sg p (p ^ s) j) * h5
  rw [h4]
  exact (D.two.pow0 j).mul0' h2

/-- generic shifted sums: `v = u + a` with `a ∈ p^s ℤ_(p)` -/
lemma shift_sums {s : ℕ} (a : ℚ) (ha : D p s a) (v : ℕ → ℚ)
    (hv : ∀ u ∈ U p (p ^ s), v u = (u : ℚ) + a ∧ v u ≠ 0 ∧ D p 0 (v u)⁻¹) :
    D p (4 * s) (∑ u ∈ U p (p ^ s), (v u)⁻¹ -
      (sg p (p ^ s) 1 - a * sg p (p ^ s) 2 + a ^ 2 * sg p (p ^ s) 3 - a ^ 3 * sg p (p ^ s) 4)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (v u)⁻¹ ^ 2 -
      (sg p (p ^ s) 2 - 2 * a * sg p (p ^ s) 3)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (v u)⁻¹ ^ 3 -
      (sg p (p ^ s) 3 - 3 * a * sg p (p ^ s) 4)) := by
  have hu : ∀ u ∈ U p (p ^ s), (u : ℚ) ≠ 0 ∧ D p 0 ((u : ℚ)⁻¹) := by
    intro u hu
    obtain ⟨_, hnd⟩ := mem_U.mp hu
    refine ⟨?_, D.inv hnd⟩
    intro h0
    apply hnd
    have h1 : u = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∑ u ∈ U p (p ^ s), (v u)⁻¹ -
        (sg p (p ^ s) 1 - a * sg p (p ^ s) 2 + a ^ 2 * sg p (p ^ s) 3 - a ^ 3 * sg p (p ^ s) 4) =
        ∑ u ∈ U p (p ^ s), ((v u)⁻¹ - ((u : ℚ)⁻¹ - a * (u : ℚ)⁻¹ ^ 2 + a ^ 2 * (u : ℚ)⁻¹ ^ 3 -
          a ^ 3 * (u : ℚ)⁻¹ ^ 4)) := by
      simp only [sg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, pow_one]
    rw [h1]
    apply D.sum
    intro u hmem
    obtain ⟨h2, h3, h4⟩ := hv u hmem
    exact exp1_D (hu u hmem).1 h3 h2 (hu u hmem).2 h4 ha
  · have h1 : ∑ u ∈ U p (p ^ s), (v u)⁻¹ ^ 2 - (sg p (p ^ s) 2 - 2 * a * sg p (p ^ s) 3) =
        ∑ u ∈ U p (p ^ s), ((v u)⁻¹ ^ 2 - ((u : ℚ)⁻¹ ^ 2 - 2 * a * (u : ℚ)⁻¹ ^ 3)) := by
      simp only [sg, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1]
    apply D.sum
    intro u hmem
    obtain ⟨h2, h3, h4⟩ := hv u hmem
    exact exp2_D (hu u hmem).1 h3 h2 (hu u hmem).2 (D.nat u) h4 ha
  · have h1 : ∑ u ∈ U p (p ^ s), (v u)⁻¹ ^ 3 - (sg p (p ^ s) 3 - 3 * a * sg p (p ^ s) 4) =
        ∑ u ∈ U p (p ^ s), ((v u)⁻¹ ^ 3 - ((u : ℚ)⁻¹ ^ 3 - 3 * a * (u : ℚ)⁻¹ ^ 4)) := by
      simp only [sg, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [h1]
    apply D.sum
    intro u hmem
    obtain ⟨h2, h3, h4⟩ := hv u hmem
    exact exp3_D (hu u hmem).1 h3 h2 (hu u hmem).2 (D.nat u) h4 ha
/-! ### derived power sum facts -/

omit hp in
lemma D.congr {e : ℕ} {x y : ℚ} (h : D p e x) (hxy : x = y) : D p e y := hxy ▸ h

lemma sg_D0 (q j : ℕ) : D p 0 (sg p q j) :=
  D.sum _ _ fun _ hu => (D.inv (mem_U.mp hu).2).pow0 j

/-- `Eps p ε`: `ε = 0` and `p ∤ 15`, or `ε = 1` and `p = 5`. -/
def Eps (p ε : ℕ) : Prop := (ε = 0 ∧ ¬ p ∣ 15) ∨ (ε = 1 ∧ p = 5)

omit hp in
lemma Eps.le_one {ε : ℕ} (h : Eps p ε) : ε ≤ 1 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

lemma sg2 (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) : D p s (sg p (p ^ s) 2) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have hp3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have h := sg_scale hp2 hs 2
  exact D.ucancel hp3 (h.congr (by push_cast; ring))

lemma sg4 (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) :
    D p s ((p : ℚ) ^ ε * sg p (p ^ s) 4) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have hp3 : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have h := sg_scale hp2 hs 4
  rcases hε with ⟨rfl, h15⟩ | ⟨rfl, h55⟩
  · have h6 : D p s (sg p (p ^ s) 4) := D.ucancel h15 (h.congr (by push_cast; ring))
    exact h6.congr (by ring)
  · have h6 : D p s (((3 : ℕ) : ℚ) * ((p : ℚ) ^ 1 * sg p (p ^ s) 4)) := by
      refine h.congr ?_
      rw [h55]
      push_cast
      ring
    exact D.ucancel hp3 h6

lemma refl_sums {s : ℕ} (hs : 1 ≤ s) :
    D p (4 * s) (2 * sg p (p ^ s) 1 + (p : ℚ) ^ s * sg p (p ^ s) 2 +
      ((p : ℚ) ^ s) ^ 2 * sg p (p ^ s) 3 + ((p : ℚ) ^ s) ^ 3 * sg p (p ^ s) 4) ∧
    D p (2 * s) (2 * sg p (p ^ s) 3 + 3 * (p : ℚ) ^ s * sg p (p ^ s) 4) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hv : ∀ u ∈ U p (p ^ s), (-(((p ^ s - u : ℕ) : ℚ))) = (u : ℚ) + (-(p : ℚ) ^ s) ∧
      (-(((p ^ s - u : ℕ) : ℚ))) ≠ 0 ∧ D p 0 (-(((p ^ s - u : ℕ) : ℚ)))⁻¹ := by
    intro u hu
    obtain ⟨hlt, hnd⟩ := mem_U.mp hu
    have hw : ¬ p ∣ p ^ s - u := by
      intro hd
      have h1 : p ^ s - u + u = p ^ s := Nat.sub_add_cancel (le_of_lt hlt)
      have h2 : p ∣ p ^ s - u + u := by rw [h1]; exact hpq
      exact hnd ((Nat.dvd_add_right hd).mp h2)
    have hw0 : ((p ^ s - u : ℕ) : ℚ) ≠ 0 := by
      have h1 : p ^ s - u ≠ 0 := by omega
      exact_mod_cast h1
    refine ⟨?_, neg_ne_zero.mpr hw0, ?_⟩
    · rw [Nat.cast_sub (le_of_lt hlt)]
      push_cast
      ring
    · rw [inv_neg]
      exact (D.inv hw).neg
  obtain ⟨h1, _, h3⟩ :=
    shift_sums (-(p : ℚ) ^ s) (D.ppow s).neg (fun u => -(((p ^ s - u : ℕ) : ℚ))) hv
  have hr1 : ∑ u ∈ U p (p ^ s), (-(((p ^ s - u : ℕ) : ℚ)))⁻¹ = -sg p (p ^ s) 1 := by
    have h := sum_U_reflect hpq (fun w => (w : ℚ)⁻¹ ^ 1)
    simp only [sg]
    rw [h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inv_neg, pow_one]
  have hr3 : ∑ u ∈ U p (p ^ s), (-(((p ^ s - u : ℕ) : ℚ)))⁻¹ ^ 3 = -sg p (p ^ s) 3 := by
    have h := sum_U_reflect hpq (fun w => (w : ℚ)⁻¹ ^ 3)
    simp only [sg]
    rw [h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [inv_neg]
    ring
  rw [hr1] at h1
  rw [hr3] at h3
  exact ⟨h1.neg.congr (by ring), h3.neg.congr (by ring)⟩

lemma sg3 (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) :
    D p s (sg p (p ^ s) 3) ∧ D p (2 * s) ((p : ℚ) ^ ε * sg p (p ^ s) 3) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨_, h3⟩ := refl_sums (p := p) hs
  have h4 := sg4 h5 hε hs
  have hσ4 : D p 0 (sg p (p ^ s) 4) := sg_D0 _ _
  constructor
  · have h6 : D p s (((2 : ℕ) : ℚ) * sg p (p ^ s) 3) := by
      have h7 := (h3.le (by omega : s ≤ 2 * s)).sub (D.three.mul0' ((D.ppow s).mul0 hσ4))
      exact h7.congr (by push_cast; ring)
    exact D.ucancel hp2 h6
  · have h6 : D p (2 * s) (((2 : ℕ) : ℚ) * ((p : ℚ) ^ ε * sg p (p ^ s) 3)) := by
      have h7 := (((D.ppow (p := p) ε).le (Nat.zero_le _)).mul0' h3).sub
        (D.three.mul0' (((D.ppow s).mul h4).le (by omega : 2 * s ≤ s + s)))
      exact h7.congr (by push_cast; ring)
    exact D.ucancel hp2 h6

lemma sg1 (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) :
    D p (4 * s) ((p : ℚ) ^ ε * (2 * sg p (p ^ s) 1 + (p : ℚ) ^ s * sg p (p ^ s) 2)) := by
  obtain ⟨h1, _⟩ := refl_sums (p := p) hs
  obtain ⟨_, h3⟩ := sg3 h5 hε hs
  have h4 := sg4 h5 hε hs
  have h7 := ((((D.ppow (p := p) ε).le (Nat.zero_le _)).mul0' h1).sub
    ((((D.ppow s).pow 2).mul h3).le (by omega : 4 * s ≤ s * 2 + 2 * s))).sub
    ((((D.ppow s).pow 3).mul h4).le (by omega : 4 * s ≤ s * 3 + s))
  exact h7.congr (by ring)

lemma trans_sums {s : ℕ} (hs : 1 ≤ s) (h : ℕ) :
    D p (4 * s) (∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ -
      (sg p (p ^ s) 1 - ((h : ℚ) * (p : ℚ) ^ s) * sg p (p ^ s) 2 +
        ((h : ℚ) * (p : ℚ) ^ s) ^ 2 * sg p (p ^ s) 3 -
        ((h : ℚ) * (p : ℚ) ^ s) ^ 3 * sg p (p ^ s) 4)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ ^ 2 -
      (sg p (p ^ s) 2 - 2 * ((h : ℚ) * (p : ℚ) ^ s) * sg p (p ^ s) 3)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ ^ 3 -
      (sg p (p ^ s) 3 - 3 * ((h : ℚ) * (p : ℚ) ^ s) * sg p (p ^ s) 4)) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  apply shift_sums ((h : ℚ) * (p : ℚ) ^ s) ((D.nat h).mul0' (D.ppow s))
    (fun u => ((h * p ^ s + u : ℕ) : ℚ))
  intro u hu
  obtain ⟨hlt, hnd⟩ := mem_U.mp hu
  have hw : ¬ p ∣ h * p ^ s + u :=
    fun hd => hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpq h)).mp hd)
  refine ⟨by push_cast; ring, ?_, D.inv hw⟩
  intro h0
  have h1 : h * p ^ s + u = 0 := by exact_mod_cast h0
  apply hw
  rw [h1]
  exact dvd_zero p

/-- `h_1(t q) = -(q t^2 / 2) H_2(q)` to precision `4s - ε` -/
lemma hs1_blocks (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    D p (4 * s) ((p : ℚ) ^ ε *
      (2 * sg p (t * p ^ s) 1 + (p : ℚ) ^ s * (t : ℚ) ^ 2 * sg p (p ^ s) 2)) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have h1 := sg1 h5 hε hs
  obtain ⟨_, h3⟩ := sg3 h5 hε hs
  have h4 := sg4 h5 hε hs
  have hb : sg p (t * p ^ s) 1 =
      ∑ h ∈ Finset.range t, ∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ := by
    unfold sg
    rw [sum_U_blocks hpq]
    simp only [pow_one]
  rw [hb]
  clear hb
  induction t with
  | zero => exact (D.zero _).congr (by simp)
  | succ t ih =>
    obtain ⟨hT, _, _⟩ := trans_sums (p := p) hs t
    have hpe : D p 0 ((p : ℚ) ^ ε) := (D.ppow ε).le (Nat.zero_le _)
    have htq : D p s ((t : ℚ) * (p : ℚ) ^ s) := (D.nat t).mul0' (D.ppow s)
    have h7 := ih.add ((((D.two.mul0' (hpe.mul0' hT)).add h1).add
      (D.two.mul0' (((htq.pow 2).mul h3).le (by omega : 4 * s ≤ s * 2 + 2 * s)))).sub
      (D.two.mul0' (((htq.pow 3).mul h4).le (by omega : 4 * s ≤ s * 3 + s))))
    refine h7.congr ?_
    rw [Finset.sum_range_succ]
    push_cast
    ring

/-- `h_2(t q) = t H_2(q)` to precision `2s` -/
lemma hs2_blocks (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    D p (2 * s) (sg p (t * p ^ s) 2 - (t : ℚ) * sg p (p ^ s) 2) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hε : Eps p (if p = 5 then 1 else 0) := by
    by_cases h : p = 5
    · right; simp [h]
    · left
      refine ⟨by simp [h], ?_⟩
      intro hd
      have h15 : (15 : ℕ) = 3 * 5 := by norm_num
      rw [h15] at hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
      · have := Nat.le_of_dvd (by norm_num) h1; omega
      · have := Nat.le_of_dvd (by norm_num) h1; omega
  obtain ⟨h3, _⟩ := sg3 h5 hε hs
  have hb : sg p (t * p ^ s) 2 =
      ∑ h ∈ Finset.range t, ∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ ^ 2 := by
    unfold sg
    rw [sum_U_blocks hpq]
  rw [hb]
  clear hb
  induction t with
  | zero => exact (D.zero _).congr (by simp)
  | succ t ih =>
    obtain ⟨_, hT, _⟩ := trans_sums (p := p) hs t
    have h7 := ih.add (hT.sub (D.two.mul0' (((D.nat t).mul0' ((D.ppow s).mul h3)).le
      (by omega : 2 * s ≤ s + s))))
    refine h7.congr ?_
    rw [Finset.sum_range_succ]
    push_cast
    ring

/-! ### the non-unit part: auxiliary sums -/

lemma exists_eps (h5 : 5 ≤ p) : ∃ ε, Eps p ε := by
  by_cases h : p = 5
  · exact ⟨1, Or.inr ⟨rfl, h⟩⟩
  · refine ⟨0, Or.inl ⟨rfl, ?_⟩⟩
    intro hd
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    rw [h15] at hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · have := Nat.le_of_dvd (by norm_num) h1
      omega
    · have := Nat.le_of_dvd (by norm_num) h1
      omega

/-! ### Wolstenholme type sums below `t p^s` -/

lemma S1_D (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) : D p (2 * s) (sg p (t * p ^ s) 1) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨ε, hε⟩ := exists_eps (p := p) h5
  have hε1 := hε.le_one
  have h1 := hs1_blocks h5 hε hs t
  have h2 : D p (4 * s - ε)
      (2 * sg p (t * p ^ s) 1 + (p : ℚ) ^ s * (t : ℚ) ^ 2 * sg p (p ^ s) 2) := by
    apply D.cancel (c := ε)
    rw [show 4 * s - ε + ε = 4 * s by omega]
    exact h1
  have h6 : D p (2 * s) (((2 : ℕ) : ℚ) * sg p (t * p ^ s) 1) := by
    have h7 := (h2.le (by omega : 2 * s ≤ 4 * s - ε)).sub
      ((((D.ppow s).mul0 ((D.nat t).pow0 2)).mul (sg2 h5 hs)).le (by omega : 2 * s ≤ s + s))
    exact h7.congr (by push_cast; ring)
  exact D.ucancel hp2 h6

lemma S2_D (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) : D p s (sg p (t * p ^ s) 2) := by
  have h := (hs2_blocks h5 hs t).le (by omega : s ≤ 2 * s)
  exact (h.add ((D.nat t).mul0' (sg2 h5 hs))).congr (by ring)

/-- `∏_{0<i<t p^s, p ∤ i} (1 - A p^s / i) ≡ 1 mod p^(3s)` -/
lemma R_D (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (A t : ℕ) :
    D p (3 * s) (R p ((A : ℚ) * (p : ℚ) ^ s) (t * p ^ s) - 1) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨W, hW, hprod⟩ := prod_expand2 hp2 (U p (t * p ^ s)) (fun i => (A : ℚ) * ((i : ℚ)⁻¹))
    ((p : ℚ) ^ s) ((D.ppow s).le (Nat.zero_le _))
    (fun i hi => (D.nat A).mul0 (D.inv (mem_U.mp hi).2))
  have hR : R p ((A : ℚ) * (p : ℚ) ^ s) (t * p ^ s) =
      ∏ i ∈ U p (t * p ^ s), (1 - (p : ℚ) ^ s * ((A : ℚ) * ((i : ℚ)⁻¹))) := by
    unfold R
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]; ring
  have h1 : ∑ i ∈ U p (t * p ^ s), (A : ℚ) * ((i : ℚ)⁻¹) = (A : ℚ) * sg p (t * p ^ s) 1 := by
    unfold sg; rw [Finset.mul_sum]; simp only [pow_one]
  have h2 : ∑ i ∈ U p (t * p ^ s), ((A : ℚ) * ((i : ℚ)⁻¹)) ^ 2 =
      (A : ℚ) ^ 2 * sg p (t * p ^ s) 2 := by
    unfold sg; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hR, hprod, h1, h2]
  have hS1 := S1_D h5 hs t
  have hS2 := S2_D h5 hs t
  have hi2 : D p 0 ((2 : ℚ)⁻¹) := by simpa using D.inv (p := p) hp2
  have e1 : D p (3 * s) ((p : ℚ) ^ s * ((A : ℚ) * sg p (t * p ^ s) 1)) :=
    ((D.ppow s).mul ((D.nat A).mul0' hS1)).le (by omega)
  have e2 : D p (3 * s) (((p : ℚ) ^ s) ^ 2 *
      (((A : ℚ) * sg p (t * p ^ s) 1) ^ 2 - (A : ℚ) ^ 2 * sg p (t * p ^ s) 2)) := by
    have hin : D p s (((A : ℚ) * sg p (t * p ^ s) 1) ^ 2 - (A : ℚ) ^ 2 * sg p (t * p ^ s) 2) :=
      ((((D.nat A).mul0' hS1).pow 2).le (by omega)).sub (((D.nat A).pow0 2).mul0' hS2)
    exact (((D.ppow s).pow 2).mul hin).le (by omega)
  have e3 : D p (3 * s) (((p : ℚ) ^ s) ^ 3 * W) :=
    (((D.ppow s).pow 3).mul0 hW).le (by omega)
  exact ((e1.neg.add (e2.mul0 hi2)).add e3).congr (by ring)

/-! ### the main theorem -/

end LtsJacobsthal

namespace A364174Super
open Nat LtsJacobsthal Finset
open OMA.S_oeis_a364174_c2

variable {p : ℕ} [hp : Fact p.Prime]

/-- `R_D` with a `p`-integral rational coefficient -/
lemma R_D' (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (A : ℚ) (hA : D p 0 A) (t : ℕ) :
    D p (3 * s) (R p (A * (p : ℚ) ^ s) (t * p ^ s) - 1) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨W, hW, hprod⟩ := prod_expand2 hp2 (U p (t * p ^ s)) (fun i => A * ((i : ℚ)⁻¹))
    ((p : ℚ) ^ s) ((D.ppow s).le (Nat.zero_le _))
    (fun i hi => hA.mul0 (D.inv (mem_U.mp hi).2))
  have hR : R p (A * (p : ℚ) ^ s) (t * p ^ s) =
      ∏ i ∈ U p (t * p ^ s), (1 - (p : ℚ) ^ s * (A * ((i : ℚ)⁻¹))) := by
    unfold R
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]; ring
  have h1 : ∑ i ∈ U p (t * p ^ s), A * ((i : ℚ)⁻¹) = A * sg p (t * p ^ s) 1 := by
    unfold sg; rw [Finset.mul_sum]; simp only [pow_one]
  have h2 : ∑ i ∈ U p (t * p ^ s), (A * ((i : ℚ)⁻¹)) ^ 2 =
      A ^ 2 * sg p (t * p ^ s) 2 := by
    unfold sg; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hR, hprod, h1, h2]
  have hS1 := S1_D h5 hs t
  have hS2 := S2_D h5 hs t
  have hi2 : D p 0 ((2 : ℚ)⁻¹) := by simpa using D.inv (p := p) hp2
  have e1 : D p (3 * s) ((p : ℚ) ^ s * (A * sg p (t * p ^ s) 1)) :=
    ((D.ppow s).mul (hA.mul0' hS1)).le (by omega)
  have e2 : D p (3 * s) (((p : ℚ) ^ s) ^ 2 *
      ((A * sg p (t * p ^ s) 1) ^ 2 - A ^ 2 * sg p (t * p ^ s) 2)) := by
    have hin : D p s ((A * sg p (t * p ^ s) 1) ^ 2 - A ^ 2 * sg p (t * p ^ s) 2) :=
      (((hA.mul0' hS1).pow 2).le (by omega)).sub ((hA.pow0 2).mul0' hS2)
    exact (((D.ppow s).pow 2).mul hin).le (by omega)
  have e3 : D p (3 * s) (((p : ℚ) ^ s) ^ 3 * W) :=
    (((D.ppow s).pow 3).mul0 hW).le (by omega)
  exact ((e1.neg.add (e2.mul0 hi2)).add e3).congr (by ring)

lemma rho (h5 : 5 ≤ p) (a b r : ℕ) (hr : 1 ≤ r) :
    ∃ ρ : ℚ, D p (3 * r) (ρ - 1) ∧ ((a * p ^ r).choose (b * p ^ r) : ℚ) =
      ((a * p ^ (r - 1)).choose (b * p ^ (r - 1)) : ℚ) * ρ := by
  have hp2 : p ≠ 2 := by omega
  have hc := choose_ratio (p := p) hp2 (a * p ^ (r - 1)) (b * p ^ (r - 1))
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc ⊢
  have e1 : p * (a * p ^ k) = a * p ^ (k + 1) := by ring
  have e2 : p * (b * p ^ k) = b * p ^ (k + 1) := by ring
  rw [e1, e2] at hc
  have e3 : ((a * p ^ (k + 1) : ℕ) : ℚ) = (a : ℚ) * (p : ℚ) ^ (k + 1) := by push_cast; ring
  rw [e3] at hc
  exact ⟨_, R_D h5 (by omega : 1 ≤ k + 1) a b, hc⟩

omit hp in
lemma D_inv_unit {e : ℕ} {x : ℚ} (he : 1 ≤ e) (h : D p e (x - 1)) : D p 0 x⁻¹ := by
  obtain ⟨a, b, hb, hab⟩ := h
  set c : ℤ := (b : ℤ) + (p : ℤ) ^ e * a with hcdef
  have hpc : ¬ (p : ℤ) ∣ c := by
    intro hd
    apply hb
    have h2 : (p : ℤ) ∣ (p : ℤ) ^ e * a := Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
    exact Int.natCast_dvd_natCast.mp ((dvd_add_left h2).mp hd)
  have hc0 : c ≠ 0 := fun h0 => hpc (h0 ▸ dvd_zero _)
  have hxc : x * (b : ℚ) = (c : ℚ) := by
    rw [hcdef]; push_cast; linear_combination hab
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hxc; exact hc0 (by exact_mod_cast hxc.symm)
  have hinv : x⁻¹ * (c : ℚ) = (b : ℚ) := by rw [← hxc]; field_simp
  have hpn : ¬ p ∣ c.natAbs := by
    intro hd; apply hpc
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
  rcases Int.natAbs_eq c with hc | hc
  · refine ⟨(b : ℤ), c.natAbs, hpn, ?_⟩
    have h' : (c : ℚ) = ((c.natAbs : ℕ) : ℚ) := by rw [← Int.cast_natCast, ← hc]
    rw [pow_zero, one_mul, Int.cast_natCast]
    linear_combination -x⁻¹ * h' + hinv
  · refine ⟨-(b : ℤ), c.natAbs, hpn, ?_⟩
    have h' : (c : ℚ) = -((c.natAbs : ℕ) : ℚ) := by rw [← Int.cast_natCast, ← Int.cast_neg, ← hc]
    rw [pow_zero, one_mul, Int.cast_neg, Int.cast_natCast]
    linear_combination x⁻¹ * h' - hinv

lemma D_one_add {e : ℕ} {x : ℚ} (h : D p e (x - 1)) : D p 0 x :=
  ((h.le (Nat.zero_le _)).add D.one).congr (by ring)

omit hp in
lemma D_ne_zero {e : ℕ} {x : ℚ} (he : 1 ≤ e) (h : D p e (x - 1)) : x ≠ 0 := by
  intro hx
  obtain ⟨a, b, hb, h⟩ := h
  rw [hx] at h
  have h2 : (b : ℤ) = (p : ℤ) ^ e * (-a) := by
    have : ((b : ℚ)) = (p : ℚ) ^ e * (-(a : ℚ)) := by linear_combination -h
    exact_mod_cast this
  apply hb
  have : (p : ℤ) ∣ (b : ℤ) := by
    rw [h2]; exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
  exact Int.natCast_dvd_natCast.mp this


lemma D.int (z : ℤ) : D p 0 (z : ℚ) := ⟨z, 1, hp.out.not_dvd_one, by simp⟩

/-- `G M = ∏_{0 ≤ k < M} ((4M - k)(3M/2 - k)) / ((9M/2 - k)(7M/2 - k))`. -/
def G (M : ℕ) : ℚ :=
  ∏ k ∈ range M,
    ((4 * (M : ℚ) - (k : ℚ)) * ((3 / 2 : ℚ) * (M : ℚ) - (k : ℚ))) /
    (((9 / 2 : ℚ) * (M : ℚ) - (k : ℚ)) * ((7 / 2 : ℚ) * (M : ℚ) - (k : ℚ)))

lemma gamma_add_nat_rev (x : ℝ) (hx : 0 < x) (L : ℕ) :
    Real.Gamma (x + (L : ℝ)) =
      (∏ k ∈ range L, (x + (L : ℝ) - 1 - (k : ℝ))) * Real.Gamma x := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hpos : 0 < x + (L : ℝ) := by positivity
    have hstep : Real.Gamma (x + ((L + 1 : ℕ) : ℝ)) =
        (x + (L : ℝ)) * Real.Gamma (x + (L : ℝ)) := by
      rw [show x + ((L + 1 : ℕ) : ℝ) = (x + (L : ℝ)) + 1 by push_cast; ring,
        Real.Gamma_add_one hpos.ne']
    rw [hstep, ih, prod_range_succ']
    have hprod : ∏ k ∈ range L, (x + ((L + 1 : ℕ) : ℝ) - 1 - ((k + 1 : ℕ) : ℝ)) =
        ∏ k ∈ range L, (x + (L : ℝ) - 1 - (k : ℝ)) := by
      refine prod_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hprod]
    push_cast; ring

lemma a_eq_choose_mul_G (M : ℕ) :
    a M = ((((9 * M).choose (5 * M) : ℚ) * G M : ℚ) : ℝ) := by
  unfold a
  have h4 : Real.Gamma (4 * (M : ℝ) + 1) =
      (∏ k ∈ range M, (4 * (M : ℝ) - (k : ℝ))) * Real.Gamma (3 * (M : ℝ) + 1) := by
    have h := gamma_add_nat_rev (3 * (M : ℝ) + 1) (by positivity) M
    rw [show 3 * (M : ℝ) + 1 + (M : ℝ) = 4 * (M : ℝ) + 1 by ring] at h
    rw [h]
    congr 1
    refine prod_congr rfl fun k _ => by ring
  have h32 : Real.Gamma (3 * (M : ℝ) / 2 + 1) =
      (∏ k ∈ range M, ((3 / 2 : ℝ) * (M : ℝ) - (k : ℝ))) * Real.Gamma ((M : ℝ) / 2 + 1) := by
    have h := gamma_add_nat_rev ((M : ℝ) / 2 + 1) (by positivity) M
    rw [show (M : ℝ) / 2 + 1 + (M : ℝ) = 3 * (M : ℝ) / 2 + 1 by ring] at h
    rw [h]
    congr 1
    refine prod_congr rfl fun k _ => by ring
  have h92 : Real.Gamma (9 * (M : ℝ) / 2 + 1) =
      ((∏ k ∈ range M, ((9 / 2 : ℝ) * (M : ℝ) - (k : ℝ))) *
       (∏ k ∈ range M, ((7 / 2 : ℝ) * (M : ℝ) - (k : ℝ)))) *
      Real.Gamma (5 * (M : ℝ) / 2 + 1) := by
    have h := gamma_add_nat_rev (5 * (M : ℝ) / 2 + 1) (by positivity) (2 * M)
    rw [show 5 * (M : ℝ) / 2 + 1 + ((2 * M : ℕ) : ℝ) = 9 * (M : ℝ) / 2 + 1 by push_cast; ring] at h
    rw [h]
    congr 1
    rw [show 2 * M = M + M by ring, prod_range_add]
    congr 1
    · refine prod_congr rfl fun k _ => by ring
    · refine prod_congr rfl fun k _ => by push_cast; ring
  have hch : (((9 * M).choose (5 * M) : ℚ) : ℝ) =
      Real.Gamma (9 * (M : ℝ) + 1) / (Real.Gamma (5 * (M : ℝ) + 1) * Real.Gamma (4 * (M : ℝ) + 1)) := by
    have h1 : Real.Gamma (9 * (M : ℝ) + 1) = (((9 * M)! : ℕ) : ℝ) := by
      rw [show 9 * (M : ℝ) + 1 = ((9 * M : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    have h2 : Real.Gamma (5 * (M : ℝ) + 1) = (((5 * M)! : ℕ) : ℝ) := by
      rw [show 5 * (M : ℝ) + 1 = ((5 * M : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    have h3 : Real.Gamma (4 * (M : ℝ) + 1) = (((4 * M)! : ℕ) : ℝ) := by
      rw [show 4 * (M : ℝ) + 1 = ((4 * M : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    rw [h1, h2, h3, Rat.cast_natCast, Nat.cast_choose ℝ (show 5 * M ≤ 9 * M by omega),
      show 9 * M - 5 * M = 4 * M by omega]
  have hGcast : (G M : ℝ) =
      ((∏ k ∈ range M, (4 * (M : ℝ) - (k : ℝ))) *
       (∏ k ∈ range M, ((3 / 2 : ℝ) * (M : ℝ) - (k : ℝ)))) /
      ((∏ k ∈ range M, ((9 / 2 : ℝ) * (M : ℝ) - (k : ℝ))) *
       (∏ k ∈ range M, ((7 / 2 : ℝ) * (M : ℝ) - (k : ℝ)))) := by
    unfold G
    push_cast
    rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib]
  have hg5 : Real.Gamma (5 * (M : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg52 : Real.Gamma (5 * (M : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg3 : Real.Gamma (3 * (M : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg12 : Real.Gamma ((M : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp4 : ∏ k ∈ range M, (4 * (M : ℝ) - (k : ℝ)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro k hk
    have hlt : (k : ℝ) < (M : ℝ) := by exact_mod_cast mem_range.mp hk
    linarith
  have hp92 : ∏ k ∈ range M, ((9 / 2 : ℝ) * (M : ℝ) - (k : ℝ)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro k hk
    have hlt : (k : ℝ) < (M : ℝ) := by exact_mod_cast mem_range.mp hk
    linarith
  have hp72 : ∏ k ∈ range M, ((7 / 2 : ℝ) * (M : ℝ) - (k : ℝ)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro k hk
    have hlt : (k : ℝ) < (M : ℝ) := by exact_mod_cast mem_range.mp hk
    linarith
  generalize (∏ k ∈ range M, (4 * (M : ℝ) - (k : ℝ))) = P4 at h4 hGcast hp4
  generalize (∏ k ∈ range M, ((3 / 2 : ℝ) * (M : ℝ) - (k : ℝ))) = P32 at h32 hGcast
  generalize (∏ k ∈ range M, ((9 / 2 : ℝ) * (M : ℝ) - (k : ℝ))) = P92 at h92 hGcast hp92
  generalize (∏ k ∈ range M, ((7 / 2 : ℝ) * (M : ℝ) - (k : ℝ))) = P72 at h92 hGcast hp72
  rw [Rat.cast_mul, hch, hGcast, h4, h32, h92]
  field_simp

omit hp in
lemma G_split (hp0 : 0 < p) (M : ℕ) :
    G (p * M) = G M *
      (R p (4 * (p : ℚ) * (M : ℚ)) (p * M) * R p ((3 / 2 : ℚ) * (p : ℚ) * (M : ℚ)) (p * M)) /
      (R p ((9 / 2 : ℚ) * (p : ℚ) * (M : ℚ)) (p * M) * R p ((7 / 2 : ℚ) * (p : ℚ) * (M : ℚ)) (p * M)) := by
  unfold G
  rw [prod_range_mul_split p M hp0]
  have hA : ∏ k ∈ (range (p * M)).filter (fun k => ¬ p ∣ k),
      ((4 * ((p * M : ℕ) : ℚ) - (k : ℚ)) * ((3 / 2 : ℚ) * ((p * M : ℕ) : ℚ) - (k : ℚ))) /
      (((9 / 2 : ℚ) * ((p * M : ℕ) : ℚ) - (k : ℚ)) * ((7 / 2 : ℚ) * ((p * M : ℕ) : ℚ) - (k : ℚ))) =
      (R p (4 * (p : ℚ) * (M : ℚ)) (p * M) * R p ((3 / 2 : ℚ) * (p : ℚ) * (M : ℚ)) (p * M)) /
      (R p ((9 / 2 : ℚ) * (p : ℚ) * (M : ℚ)) (p * M) * R p ((7 / 2 : ℚ) * (p : ℚ) * (M : ℚ)) (p * M)) := by
    unfold R U
    rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_div_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hi0 : (i : ℚ) ≠ 0 := by
      have : i ≠ 0 := by rintro rfl; simp at hi
      exact_mod_cast this
    push_cast
    field_simp
    ring
  have hB : ∏ c ∈ range M,
      ((4 * ((p * M : ℕ) : ℚ) - ((p * c : ℕ) : ℚ)) * ((3 / 2 : ℚ) * ((p * M : ℕ) : ℚ) - ((p * c : ℕ) : ℚ))) /
      (((9 / 2 : ℚ) * ((p * M : ℕ) : ℚ) - ((p * c : ℕ) : ℚ)) * ((7 / 2 : ℚ) * ((p * M : ℕ) : ℚ) - ((p * c : ℕ) : ℚ))) =
      ∏ c ∈ range M,
      ((4 * (M : ℚ) - (c : ℚ)) * ((3 / 2 : ℚ) * (M : ℚ) - (c : ℚ))) /
      (((9 / 2 : ℚ) * (M : ℚ) - (c : ℚ)) * ((7 / 2 : ℚ) * (M : ℚ) - (c : ℚ))) := by
    refine prod_congr rfl fun c _ => ?_
    have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
    push_cast
    field_simp
  rw [hA, hB]; ring

lemma a_rat_int (M : ℕ) : ∃ z : ℤ, ((9 * M).choose (5 * M) : ℚ) * G M = (z : ℚ) := by
  have hint : ∃ z : ℤ, a M = (z : ℝ) := by
    rcases Nat.even_or_odd' M with ⟨m, rfl | rfl⟩
    · exact OMA.PA.ae m
    · exact OMA.PA.ao m
  obtain ⟨z, hz⟩ := hint
  refine ⟨z, ?_⟩
  rw [a_eq_choose_mul_G M] at hz
  exact_mod_cast hz

theorem supercongruence (h5 : 5 ≤ p) (n r : ℕ) (_hn : 1 ≤ n) (hr : 1 ≤ r) :
    ∃ k : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = ((p : ℤ) ^ (3 * r) : ℝ) * (k : ℝ) := by
  have hp0 : 0 < p := hp.out.pos
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set M := n * p ^ j with hMdef
  have hNM : n * p ^ (j + 1) = p * M := by rw [hMdef]; ring
  obtain ⟨ρ1, d1, h1⟩ := rho h5 (9 * n) (5 * n) (j + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h1
  have hA1 : D p 0 (4 * (n : ℚ)) := (D.nat 4).mul0 (D.nat n)
  have hA2 : D p 0 ((3 / 2 : ℚ) * (n : ℚ)) :=
    (((D.nat 3).mul0 (D.inv hp2)).mul0 (D.nat n)).congr (by push_cast; ring)
  have hA3 : D p 0 ((9 / 2 : ℚ) * (n : ℚ)) :=
    (((D.nat 9).mul0 (D.inv hp2)).mul0 (D.nat n)).congr (by push_cast; ring)
  have hA4 : D p 0 ((7 / 2 : ℚ) * (n : ℚ)) :=
    (((D.nat 7).mul0 (D.inv hp2)).mul0 (D.nat n)).congr (by push_cast; ring)
  have dR1 := R_D' h5 (by omega : 1 ≤ j + 1) _ hA1 n
  have dR2 := R_D' h5 (by omega : 1 ≤ j + 1) _ hA2 n
  have dR3 := R_D' h5 (by omega : 1 ≤ j + 1) _ hA3 n
  have dR4 := R_D' h5 (by omega : 1 ≤ j + 1) _ hA4 n
  set R1 := R p (4 * (n : ℚ) * (p : ℚ) ^ (j + 1)) (n * p ^ (j + 1)) with hR1
  set R2 := R p ((3 / 2 : ℚ) * (n : ℚ) * (p : ℚ) ^ (j + 1)) (n * p ^ (j + 1)) with hR2
  set R3 := R p ((9 / 2 : ℚ) * (n : ℚ) * (p : ℚ) ^ (j + 1)) (n * p ^ (j + 1)) with hR3
  set R4 := R p ((7 / 2 : ℚ) * (n : ℚ) * (p : ℚ) ^ (j + 1)) (n * p ^ (j + 1)) with hR4
  have eR1 : R p (4 * (p : ℚ) * (M : ℚ)) (p * M) = R1 := by
    rw [hR1, hMdef]; congr 1 <;> (push_cast; ring)
  have eR2 : R p ((3 / 2 : ℚ) * (p : ℚ) * (M : ℚ)) (p * M) = R2 := by
    rw [hR2, hMdef]; congr 1 <;> (push_cast; ring)
  have eR3 : R p ((9 / 2 : ℚ) * (p : ℚ) * (M : ℚ)) (p * M) = R3 := by
    rw [hR3, hMdef]; congr 1 <;> (push_cast; ring)
  have eR4 : R p ((7 / 2 : ℚ) * (p : ℚ) * (M : ℚ)) (p * M) = R4 := by
    rw [hR4, hMdef]; congr 1 <;> (push_cast; ring)
  have hG := G_split hp0 M
  rw [eR1, eR2, eR3, eR4] at hG
  have hc1 : ((9 * (p * M)).choose (5 * (p * M)) : ℚ) =
      ((9 * M).choose (5 * M) : ℚ) * ρ1 := by
    rw [show 9 * (p * M) = 9 * n * p ^ (j + 1) by rw [hMdef]; ring,
      show 5 * (p * M) = 5 * n * p ^ (j + 1) by rw [hMdef]; ring, h1,
      show 9 * n * p ^ j = 9 * M by rw [hMdef]; ring,
      show 5 * n * p ^ j = 5 * M by rw [hMdef]; ring]
  have hR3ne : R3 ≠ 0 := D_ne_zero (by omega) dR3
  have hR4ne : R4 ≠ 0 := D_ne_zero (by omega) dR4
  have hnum : D p (3 * (j + 1)) (ρ1 * R1 * R2 - R3 * R4) := by
    have h12 : D p (3 * (j + 1)) (ρ1 * R1 - 1) :=
      ((d1.mul0 (D_one_add dR1)).add dR1).congr (by ring)
    have h123 : D p (3 * (j + 1)) (ρ1 * R1 * R2 - 1) :=
      ((h12.mul0 (D_one_add dR2)).add dR2).congr (by ring)
    have h34 : D p (3 * (j + 1)) (R3 * R4 - 1) :=
      ((dR3.mul0 (D_one_add dR4)).add dR4).congr (by ring)
    exact (h123.sub h34).congr (by ring)
  obtain ⟨z1, hz1⟩ := a_rat_int (p * M)
  obtain ⟨z2, hz2⟩ := a_rat_int M
  have hDdiff : D p (3 * (j + 1)) ((z1 - z2 : ℤ) : ℚ) := by
    have hkey := ((D.int z2).mul0' ((hnum.mul0 (D_inv_unit (by omega) dR3)).mul0
      (D_inv_unit (by omega) dR4)))
    refine hkey.congr ?_
    push_cast
    rw [← hz1, ← hz2, hc1, hG]
    field_simp
  obtain ⟨k, hk⟩ := D.dvd hDdiff
  refine ⟨k, ?_⟩
  rw [hNM, a_eq_choose_mul_G (p * M), a_eq_choose_mul_G M, hz1, hz2]
  have hkr : ((z1 : ℤ) : ℝ) - ((z2 : ℤ) : ℝ) = ((p : ℤ) ^ (3 * (j + 1)) : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  simpa using hkr

end A364174Super

theorem OMA.solution : type_of% @OMA.S_oeis_a364174_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact OMA.PA.ae m
    · exact OMA.PA.ao m
  · intro p hp h5 n r hn hr
    have := Fact.mk hp
    exact A364174Super.supercongruence h5 n r hn hr
