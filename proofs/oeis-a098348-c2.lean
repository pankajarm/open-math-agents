import OMAStatements.S_oeis_a098348_c2
import Mathlib

/-!
Part (i) reuses the proof on upstream main (@pankovpv, PR #304489; first proof by @Genbox,
PR #55209), with renamed namespaces. Part (ii) counts the lists of factors with the arithmetic
functions D = zeta - 1 and zeta^L, and inverts zeta^L = (1 + D)^L against the former
edition's sum; it uses none of the lemmas of part (i).
-/

namespace A098348c2P

open Finset Nat OMA.S_oeis_a098348_c2 Polynomial

private noncomputable def P : ℕ[X] := 1 + X
private noncomputable def Q : ℕ[X] := X + C 2

private lemma wt (N b : ℕ) : (P * Q ^ N).coeff b = ∑ l ∈ range (N + 1), (l + 1).choose b * N.choose l := by
  rw [show Q = P + 1 by unfold Q P; rw [map_ofNat C 2]; ring, add_pow, mul_sum, finsetSum_coeff]
  refine sum_congr rfl fun l _ => ?_
  rw [one_pow, mul_one, show P * (P ^ l * (N.choose l : ℕ[X])) = C (N.choose l) * P ^ (l + 1) by
      have hc : C (N.choose l) = (N.choose l : ℕ[X]) := C_eq_natCast _; rw [hc, pow_succ]; ring, coeff_C_mul]
  simp [P, coeff_one_add_X_pow, mul_comm]

private lemma rc (b j : ℕ) (hj : j ≤ b) : (P * Q ^ b).coeff (b - j) = 2 ^ j * ((b + 1).choose (j + 1) + b.choose (j + 1)) := by
  unfold P; rw [add_mul, one_mul, coeff_add]
  have hm : (Q ^ b).coeff (b - j) = 2 ^ j * b.choose j := by
    unfold Q; rw [coeff_X_add_C_pow, Nat.sub_sub_self hj, choose_symm hj]; rfl
  rw [hm]
  by_cases he : j = b
  · subst j; simp [choose_succ_self]
  · have hjs : j + 1 ≤ b := by omega
    conv_lhs => rw [show b - j = (b - (j + 1)) + 1 by omega]
    rw [coeff_X_mul]; unfold Q
    rw [coeff_X_add_C_pow, Nat.sub_sub_self hjs, choose_symm hjs, choose_succ_succ']
    simp only [cast_id, pow_succ]; ring

private lemma oe (m b : ℕ) : ontoWays m b = b.factorial * stirlingSecond m b := by
  induction m generalizing b with
  | zero => cases b <;> simp [ontoWays]
  | succ m ih => cases b with
    | zero => simp [ontoWays]
    | succ b => rw [ontoWays, ih, ih, stirlingSecond_succ_succ, factorial_succ]; ring

theorem partI : ∀ r m : ℕ, hookCount r m =
    ∑ j ∈ Finset.range (r + 1), 2 ^ (r - j) * r.choose j *
      (2 ^ j * ∑ i ∈ Finset.range (m + 1),
        (i + 1).choose (j + 1) * i.factorial * Nat.stirlingSecond (m + 1) (i + 1)) := fun r m => by
  have isp : ∀ b, ∑ l ∈ range (r + b + 1), (l + 1).choose b * (r + b).choose l =
      ∑ j ∈ range (r + 1), (2 ^ (r - j) * r.choose j) * (2 ^ j * ((b + 1).choose (j + 1) + b.choose (j + 1))) := fun b => by
    rw [← wt, pow_add, show Q ^ r = ∑ j ∈ range (r + 1), C (2 ^ (r - j) * r.choose j) * X ^ j by
        conv_lhs => rw [Q, add_pow]
        exact sum_congr rfl fun j _ => by
          have hc : C (r.choose j) = (r.choose j : ℕ[X]) := C_eq_natCast _
          rw [map_mul, map_pow, hc]; ring,
      ← mul_assoc, mul_sum, sum_mul, finsetSum_coeff]
    refine sum_congr rfl fun j _ => ?_
    rw [show P * (C (2 ^ (r - j) * r.choose j) * X ^ j) * Q ^ b = C (2 ^ (r - j) * r.choose j) * (X ^ j * (P * Q ^ b)) by ring,
      coeff_C_mul, coeff_X_pow_mul']
    by_cases hj : j ≤ b
    · simp only [if_pos hj, rc b j hj]
    · simp [hj, choose_eq_zero_of_lt (by omega : b + 1 < j + 1), choose_eq_zero_of_lt (by omega : b < j + 1)]
  have sp : ∀ j, ∑ i ∈ range (m + 1), (i + 1).choose (j + 1) * i.factorial * stirlingSecond (m + 1) (i + 1) =
      ∑ i ∈ range (m + 1), ((i + 1).choose (j + 1) + i.choose (j + 1)) * ontoWays m i := fun j => by
    have pe : ∀ i, i.factorial * stirlingSecond (m + 1) (i + 1) = ontoWays m i + ontoWays m (i + 1) := fun i => by
      rw [oe, oe, stirlingSecond_succ_succ, factorial_succ]; ring
    simp_rw [mul_assoc, pe, mul_add, add_mul]; rw [sum_add_distrib, sum_add_distrib]; congr 1
    rw [sum_range_succ (fun i => (i + 1).choose (j + 1) * ontoWays m (i + 1)),
      sum_range_succ' (fun i => i.choose (j + 1) * ontoWays m i)]
    simp [show ontoWays m (m + 1) = 0 by rw [oe, stirlingSecond_eq_zero_of_lt (by omega), mul_zero],
      choose_eq_zero_of_lt (by omega : 0 < j + 1)]
  unfold hookCount; simp_rw [isp, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← mul_sum, ← mul_sum, sp, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end A098348c2P

open OMA.S_oeis_a098348_c2

namespace A098348c2

open ArithmeticFunction Finset

/-- `D x = 1` for `x > 1`, else `0`: the arithmetic function zeta - 1. -/
def D : ArithmeticFunction ℕ := ⟨fun x => if 1 < x then 1 else 0, by simp⟩

lemma D_apply (x : ℕ) : D x = if 1 < x then 1 else 0 := rfl

lemma zeta_eq : (zeta : ArithmeticFunction ℕ) = D + 1 := by
  ext x
  rw [ArithmeticFunction.add_apply, D_apply, one_apply, zeta_apply]
  rcases Nat.lt_trichotomy x 1 with h | h | h
  · obtain rfl : x = 0 := by omega
    simp
  · subst h; simp
  · simp [h, show x ≠ 0 by omega, show x ≠ 1 by omega]

/-- Lists of length `k` that are ordered factorizations of `N`. -/
def Fk (k N : ℕ) : Type := {l : List ℕ // l.length = k ∧ IsOrdFact N l}

def consEquiv (k N : ℕ) :
    Fk (k + 1) N ≃ Σ x : (N.divisorsAntidiagonal.filter fun x => 1 < x.1), Fk k x.1.2 where
  toFun l := by
    refine ⟨⟨(l.1.head (by intro h; have := l.2.1; simp [h] at this),
      l.1.tail.prod), Finset.mem_filter.2 ⟨?_, ?_⟩⟩, ⟨l.1.tail, ?_, ?_, rfl⟩⟩
    · obtain ⟨l, hl, h1, h2⟩ := l
      cases l with
      | nil => simp at hl
      | cons x t =>
        simp only [List.head_cons, List.tail_cons, Nat.mem_divisorsAntidiagonal]
        refine ⟨by simpa using h2, ?_⟩
        rw [← h2]; simp only [List.prod_cons]
        exact mul_ne_zero (by have := h1 x (by simp); omega)
          (List.prod_ne_zero (fun h0 => by have := h1 0 (by simp [h0]); omega))
    · obtain ⟨l, hl, h1, h2⟩ := l
      cases l with
      | nil => simp at hl
      | cons x t => exact h1 x (by simp)
    · obtain ⟨l, hl, h1, h2⟩ := l
      cases l with
      | nil => simp at hl
      | cons x t => simpa using hl
    · obtain ⟨l, hl, h1, h2⟩ := l
      cases l with
      | nil => simp at hl
      | cons x t => exact fun y hy => h1 y (by simp at hy; simp [hy])
  invFun p := ⟨p.1.1.1 :: p.2.1, by simp [p.2.2.1], by
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact (Finset.mem_filter.1 p.1.2).2
      · exact p.2.2.2.1 y hy, by
      have h := (Finset.mem_filter.1 p.1.2).1
      rw [Nat.mem_divisorsAntidiagonal] at h
      simp [p.2.2.2.2, h.1]⟩
  left_inv l := by
    obtain ⟨l, hl, h1, h2⟩ := l
    cases l with
    | nil => simp at hl
    | cons x t => rfl
  right_inv p := by
    rcases p with ⟨⟨⟨x, y⟩, hxy⟩, ⟨t, ht1, ht2, ht3⟩⟩
    dsimp only at ht3
    subst ht3
    rfl


lemma card_Fk : ∀ k N : ℕ, 0 < N → Finite (Fk k N) ∧ Nat.card (Fk k N) = (D ^ k) N := by
  intro k
  induction k with
  | zero =>
    intro N hN
    rw [pow_zero, one_apply]
    by_cases h1 : N = 1
    · subst h1
      have : Unique (Fk 0 1) := ⟨⟨⟨[], by simp, by simp [IsOrdFact]⟩⟩, fun l => by
        obtain ⟨l, hl, -⟩ := l
        apply Subtype.ext
        simpa using hl⟩
      exact ⟨inferInstance, by simp⟩
    · have : IsEmpty (Fk 0 N) := ⟨fun l => by
        obtain ⟨l, hl, -, h2⟩ := l
        rw [List.length_eq_zero_iff] at hl
        subst hl
        simp at h2
        exact h1 h2.symm⟩
      exact ⟨inferInstance, by simp [h1]⟩
  | succ k ih =>
    intro N hN
    have hfin : ∀ x : (N.divisorsAntidiagonal.filter fun x => 1 < x.1), Finite (Fk k x.1.2) :=
      fun x => (ih _ (Nat.pos_of_ne_zero (by
        have := (Nat.mem_divisorsAntidiagonal.1 (Finset.mem_filter.1 x.2).1)
        intro h0; rw [h0] at this; simp at this; omega))).1
    refine ⟨Finite.of_equiv _ (consEquiv k N).symm, ?_⟩
    rw [Nat.card_congr (consEquiv k N), Nat.card_sigma, pow_succ', mul_apply]
    rw [Finset.sum_coe_sort (N.divisorsAntidiagonal.filter fun x => 1 < x.1)
      (fun x => Nat.card (Fk k x.2)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [D_apply]
    split_ifs with h
    · rw [one_mul]
      refine (ih _ ?_).2
      have := Nat.mem_divisorsAntidiagonal.1 hx
      apply Nat.pos_of_ne_zero
      intro h0; rw [h0] at this; simp at this; omega
    · rw [zero_mul]

lemma two_pow_le (l : List ℕ) (h : ∀ x ∈ l, 1 < x) : 2 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ]
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    calc 2 ^ t.length * 2 ≤ t.prod * x := Nat.mul_le_mul ht hx
      _ = x * t.prod := mul_comm _ _

def lenEquiv (N : ℕ) (_hN : 0 < N) :
    {l : List ℕ // IsOrdFact N l} ≃ Σ k : Fin (N + 1), Fk k N where
  toFun l := ⟨⟨l.1.length, by
      have := two_pow_le l.1 l.2.1
      rw [l.2.2] at this
      have := Nat.lt_two_pow_self (n := l.1.length)
      omega⟩, ⟨l.1, rfl, l.2⟩⟩
  invFun p := ⟨p.2.1, p.2.2.2⟩
  left_inv l := rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨l, hl, h⟩⟩
    dsimp only at hl
    subst hl
    rfl

lemma numOrdFact_eq (N : ℕ) (hN : 0 < N) :
    numOrdFact N = ∑ k ∈ range (N + 1), (D ^ k) N := by
  have hfin : ∀ k : Fin (N + 1), Finite (Fk k N) := fun k => (card_Fk k N hN).1
  rw [numOrdFact, Nat.card_congr (lenEquiv N hN), Nat.card_sigma,
    ← Fin.sum_univ_eq_sum_range (fun k => (D ^ k) N)]
  exact Finset.sum_congr rfl fun k _ => (card_Fk k N hN).2

lemma natCast_mul_apply (c : ℕ) (f : ArithmeticFunction ℕ) (N : ℕ) :
    ((c : ArithmeticFunction ℕ) * f) N = c * f N := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.cast_succ, add_mul, one_mul, ArithmeticFunction.add_apply, ih]; ring

lemma sum_apply' {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℕ) (N : ℕ) :
    (∑ i ∈ s, f i) N = ∑ i ∈ s, f i N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ArithmeticFunction.add_apply, ih]

lemma zeta_pow_apply (L N : ℕ) :
    ((zeta : ArithmeticFunction ℕ) ^ L) N = ∑ k ∈ range (L + 1), L.choose k * (D ^ k) N := by
  rw [zeta_eq, add_pow, sum_apply']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, mul_comm, natCast_mul_apply]

lemma zeta_pow_prime_pow (p : ℕ) (hp : p.Prime) (L a : ℕ) :
    ((zeta : ArithmeticFunction ℕ) ^ (L + 1)) (p ^ a) = (a + L).choose a := by
  induction L generalizing a with
  | zero =>
    rw [zero_add, pow_one, zeta_apply, if_neg (pow_ne_zero _ hp.ne_zero)]
    simp
  | succ L ih =>
    rw [pow_succ', zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    induction a with
    | zero => simp
    | succ a iha =>
      rw [sum_range_succ, iha, show a + 1 + (L + 1) = (a + (L + 1)) + 1 by ring,
        Nat.choose_succ_succ', show a + 1 + L = a + (L + 1) by ring]

lemma zeta_pow_hook (r m p : ℕ) (q : Fin m → ℕ) (hp : p.Prime) (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) (hne : ∀ i, q i ≠ p) (L : ℕ) :
    ((zeta : ArithmeticFunction ℕ) ^ (L + 1)) (p ^ (r + 1) * ∏ i, q i) =
      (r + 1 + L).choose (r + 1) * (L + 1) ^ m := by
  have hmul : ((zeta : ArithmeticFunction ℕ) ^ (L + 1)).IsMultiplicative :=
    isMultiplicative_zeta.pow
  have hcop : Nat.Coprime (p ^ (r + 1)) (∏ i, q i) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro i _
    exact (Nat.coprime_primes hp (hq i)).2 (hne i).symm
  rw [hmul.map_mul_of_coprime hcop, zeta_pow_prime_pow p hp,
    hmul.map_prod q univ (fun i _ j _ hij => (Nat.coprime_primes (hq i) (hq j)).2
      (fun h => hij (hinj h)))]
  congr 1
  have hq1 : ∀ i, ((zeta : ArithmeticFunction ℕ) ^ (L + 1)) (q i) = L + 1 := fun i => by
    have := zeta_pow_prime_pow (q i) (hq i) L 1
    rw [pow_one] at this
    rw [this, Nat.choose_one_right, add_comm]
  simp only [hq1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]


/-! ## Binomial identities -/

lemma ext_range (f : ℕ → ℕ) (n n' : ℕ) (h : n ≤ n') (hz : ∀ k, n ≤ k → f k = 0) :
    ∑ k ∈ range n, f k = ∑ k ∈ range n', f k := by
  apply Finset.sum_subset (Finset.range_subset_range.2 h)
  intro k _ hk
  exact hz k (by simpa using hk)

lemma vand (A B : ℕ) : ∀ t : ℕ,
    ∑ c ∈ range (A + 1), A.choose c * B.choose (t + c) = (A + B).choose (A + t) := by
  induction A with
  | zero => intro t; simp
  | succ A ih =>
    intro t
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib]
    have h1 : ∑ c ∈ range (A + 1), A.choose c * B.choose (t + (c + 1)) =
        (A + B).choose (A + (t + 1)) := by
      rw [← ih (t + 1)]
      exact Finset.sum_congr rfl fun c _ => by rw [show t + (c + 1) = t + 1 + c by ring]
    have h2 : ∑ c ∈ range (A + 1), A.choose (c + 1) * B.choose (t + (c + 1)) +
        (A + 1).choose 0 * B.choose (t + 0) = (A + B).choose (A + t) := by
      rw [← ih t, sum_range_succ' (fun c => A.choose c * B.choose (t + c)), sum_range_succ,
        Nat.choose_succ_self, zero_mul, add_zero]
      simp
    rw [h1, add_assoc, h2]
    rw [show A + 1 + B = A + B + 1 by ring, show A + 1 + t = A + t + 1 by ring,
      Nat.choose_succ_succ', show A + (t + 1) = A + t + 1 by ring, add_comm]

lemma vand' (A B t n : ℕ) (hn : A + 1 ≤ n) :
    ∑ c ∈ range n, A.choose c * B.choose (t + c) = (A + B).choose (A + t) := by
  rw [← ext_range _ (A + 1) n hn (fun k hk => by rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]),
    vand]

lemma inner (r l b : ℕ) :
    ∑ k ∈ range (l + 1), (l + 1).choose (k + 1) * ((k + 1).choose b * (r + b).choose k) =
      (l + 1).choose b * (r + 1 + l).choose (r + 1) := by
  rcases b with _ | b
  · simp only [Nat.choose_zero_right, one_mul, add_zero]
    rw [ext_range _ (l + 1) (l + 1 + r) (by omega) (fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul])]
    rw [show (r + 1 + l).choose (r + 1) = (r + (l + 1)).choose (r + 1) by ring_nf]
    rw [← vand' r (l + 1) 1 (l + 1 + r) (by omega)]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, add_comm 1 k]
  · by_cases hb : l < b
    · rw [Nat.choose_eq_zero_of_lt (by omega : l + 1 < b + 1), zero_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      have : k + 1 < b + 1 := by simp at hk; omega
      rw [Nat.choose_eq_zero_of_lt this]; simp
    · push Not at hb
      rw [ext_range _ (l + 1) (b + (l + 1)) (by omega) (fun k hk => by
        rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]), sum_range_add]
      rw [Finset.sum_eq_zero (fun k hk => by
        have : k + 1 < b + 1 := by simp at hk; omega
        rw [Nat.choose_eq_zero_of_lt this]; simp), zero_add]
      have step : ∀ c ∈ range (l + 1), (l + 1).choose (b + c + 1) *
          ((b + c + 1).choose (b + 1) * (r + (b + 1)).choose (b + c)) =
          (l + 1).choose (b + 1) * ((l - b).choose c * (r + b + 1).choose (b + c)) := by
        intro c _
        by_cases hc : b + c ≤ l
        · have := Nat.choose_mul (n := l + 1) (k := b + c + 1) (s := b + 1) (by omega)
          rw [show l + 1 - (b + 1) = l - b by omega, show b + c + 1 - (b + 1) = c by omega] at this
          rw [← mul_assoc, this, show r + (b + 1) = r + b + 1 by ring]; ring
        · rw [Nat.choose_eq_zero_of_lt (by omega : l + 1 < b + c + 1),
            Nat.choose_eq_zero_of_lt (by omega : l - b < c)]; simp
      rw [Finset.sum_congr rfl step, ← Finset.mul_sum, vand' (l - b) (r + b + 1) b (l + 1) (by omega)]
      congr 1
      rw [show l - b + (r + b + 1) = r + 1 + l by omega, show l - b + b = l by omega]
      exact (Nat.choose_symm_of_eq_add (by ring)).symm


/-! ## Surjections and the former edition's sum -/

lemma ow_zero : ∀ m b : ℕ, m < b → ontoWays m b = 0
  | 0, b + 1, _ => rfl
  | m + 1, b + 1, h => by
    rw [ontoWays, ow_zero m (b + 1) (by omega), ow_zero m b (by omega)]; rfl

lemma surj : ∀ m L : ℕ, ∑ b ∈ range (m + 1), L.choose b * ontoWays m b = L ^ m := by
  intro m
  induction m with
  | zero => intro L; simp [ontoWays]
  | succ m ih =>
    intro L
    rcases L with _ | L
    · rw [sum_range_succ']
      simp [ontoWays]
    · rw [sum_range_succ', pow_succ, ← ih (L + 1)]
      have e1 : ∀ b ∈ range (m + 1), (L + 1).choose (b + 1) * ontoWays (m + 1) (b + 1) =
          (L + 1) * (L.choose b * ontoWays m (b + 1) + L.choose b * ontoWays m b) := by
        intro b _
        rw [ontoWays, ← mul_assoc, ← Nat.add_one_mul_choose_eq L b]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, sum_add_distrib]
      simp only [ontoWays, mul_zero, add_zero]
      rw [sum_range_succ (fun b => L.choose b * ontoWays m (b + 1)), ow_zero m (m + 1) (by omega),
        mul_zero, add_zero, sum_range_succ' (fun b => L.choose b * ontoWays m b),
        sum_range_succ' (fun b => (L + 1).choose b * ontoWays m b)]
      simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right]
      ring

/-- The former edition's inner sum, by number of factors. -/
def T (r m : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => ∑ b ∈ range (m + 1), ontoWays m b * ((l + 1).choose b * (r + b).choose l)

lemma transform_T (r m l : ℕ) :
    ∑ k ∈ range (l + 2), (l + 1).choose k * T r m k = (r + 1 + l).choose (r + 1) * (l + 1) ^ m := by
  rw [sum_range_succ']
  simp only [T, mul_zero, add_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ b ∈ range (m + 1), ∑ k ∈ range (l + 1), (l + 1).choose (k + 1) *
      (ontoWays m b * ((k + 1).choose b * (r + b).choose k)) =
      (r + 1 + l).choose (r + 1) * ((l + 1).choose b * ontoWays m b) := by
    intro b _
    rw [Finset.sum_congr rfl (fun k _ => mul_left_comm _ _ _), ← Finset.mul_sum, inner]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, surj]

lemma inversion (S U : ℕ → ℕ)
    (h : ∀ L, ∑ k ∈ range (L + 1), L.choose k * S k = ∑ k ∈ range (L + 1), L.choose k * U k) :
    ∀ L, S L = U L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    have hL := h L
    rw [sum_range_succ, sum_range_succ, Nat.choose_self, one_mul, one_mul,
      Finset.sum_congr rfl (fun k hk => by rw [ih k (by simpa using hk)])] at hL
    omega

lemma partII (r m p : ℕ) (q : Fin m → ℕ) (hp : p.Prime) (hq : ∀ i, (q i).Prime)
    (hinj : Function.Injective q) (hne : ∀ i, q i ≠ p) :
    numOrdFact (p ^ (r + 1) * ∏ i, q i) = hookCount r m := by
  set N := p ^ (r + 1) * ∏ i, q i with hN
  have hbig : 2 ^ (r + 1 + m) ≤ N := by
    rw [pow_add, hN]
    apply Nat.mul_le_mul (Nat.pow_le_pow_left hp.two_le _)
    calc 2 ^ m = ∏ _i : Fin m, 2 := by simp
      _ ≤ ∏ i, q i := Finset.prod_le_prod' fun i _ => (hq i).two_le
  have hlt : r + 1 + m < N := lt_of_lt_of_le Nat.lt_two_pow_self hbig
  have hpos : 0 < N := by omega
  have hS : ∀ L, ∑ k ∈ range (L + 1), L.choose k * (D ^ k) N =
      ∑ k ∈ range (L + 1), L.choose k * T r m k := by
    intro L
    rw [← zeta_pow_apply]
    rcases L with _ | l
    · simp [T, one_apply, show N ≠ 1 by omega]
    · rw [zeta_pow_hook r m p q hp hq hinj hne l, transform_T]
  have hST := inversion _ _ hS
  rw [numOrdFact_eq N hpos, Finset.sum_congr rfl (fun k _ => hST k), sum_range_succ']
  simp only [T, add_zero]
  rw [Finset.sum_comm, hookCount]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← Finset.mul_sum]
  congr 1
  symm
  apply ext_range _ _ _ (by simp at hb; omega)
  intro l hl
  rw [Nat.choose_eq_zero_of_lt (by omega : r + b < l), mul_zero]

end A098348c2

open A098348c2 A098348c2P in
theorem OMA.solution : type_of% @OMA.S_oeis_a098348_c2.main := by
  refine ⟨partI, partII, fun r m p q hp hq hinj hne => ?_⟩
  rw [partII r m p q hp hq hinj hne]
  exact partI r m
