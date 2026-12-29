import OMAStatements.S_oeis_a195415_c2
import Mathlib

/-!
Proof of oeis-a195415-c2: for an odd prime p and n ≥ 1 the terms a(n), a(n + p - 1) of A195415 are integers
and congruent modulo p.

Setting. Power series in X = tanh x, with the derivation D = (1 - X^2) d/dX (differentiation in x) and
ev n f = the constant coefficient of D^n f. Lemma `bridge`: the statement's `derivative k n h` is
k^n * ev n (X^h), over any commutative ring.

Period (over ZMod p). For p | a + b the product (1 - X)^a (1 + X)^b is an eigenvector of D, with eigenvalue
b - a, so D^p and D agree on it (Fermat). Writing 2X = (1 + X) - (1 - X) and 2 = (1 + X) + (1 - X), the series
2^(p h) X^h is a combination of such products with a + b = p h, hence D^p X^h = D X^h for odd p. So
ev (n + p - 1) (X^h) = ev n (X^h) for n ≥ 1, and with k^(n + p - 1) = k^n the n-th derivatives of the sum
have period p - 1 modulo p (`num_period`).

Integrality (over ℚ). With Sh = 2X/(1 - X^2) = sinh 2x and Ch = (1 + X^2)/(1 - X^2) = cosh 2x one has
D Sh = 2 Ch, D Ch = 2 Sh, Ch^2 = 1 + Sh^2, and the series F n = Sum k^n X^k satisfies
2^(n+1) F n = SD^n (1 + Ch + Sh), where SD f = Sh * D f (`F_SD`). The n-th derivative of the sum is
ev n (F n) (`num_eq_ev`). On the products Sh^M Ch both D^2 and SD^2 act by two-term rules (`DD_SC`, `SD2`),
which give recurrences for Qv n k f = ev n (SD^k f); the powers of 2 in the coefficients of these rules give,
by induction, that 2^(n+1) times the n-th derivative is divisible by 2^(3n-1) (`Yodd`, `Qodd`, `Yev`, `Qev`),
the summand of the other parity vanishing (`parQ`). Hence 4^(n-1) divides the n-th derivative (`integral`).

The integrality and the congruence (for prime powers as well) were first proved in writing by @mariebks,
issue 183492 of lefttosolve2/open-math-agents, by a different route (set partitions into even blocks and a
quotient by z^q - 1).
-/

open PowerSeries

namespace A195415c2

open OMA.S_oeis_a195415_c2 (numerator IsTerm)

section generic
variable (R : Type) [CommRing R]

/-- The derivation `(1 - X^2) d/dX` on power series: differentiation in x when X = tanh x. -/
noncomputable def D : R⟦X⟧ →ₗ[R] R⟦X⟧ :=
  (LinearMap.mulLeft R ((1 : R⟦X⟧) - X ^ 2)).comp (PowerSeries.derivative R).toLinearMap

/-- The n-th derivative at 0. -/
noncomputable def ev (n : ℕ) (f : R⟦X⟧) : R := constantCoeff ((D R ^ n) f)

variable {R}

lemma D_apply (f : R⟦X⟧) : D R f = (1 - X ^ 2) * PowerSeries.derivative R f := rfl

lemma D_mul (f g : R⟦X⟧) : D R (f * g) = D R f * g + f * D R g := by
  simp only [D_apply, Derivation.leibniz, smul_eq_mul]; ring

lemma D_pow (f : R⟦X⟧) (n : ℕ) : D R (f ^ (n + 1)) = (n + 1 : ℕ) * f ^ n * D R f := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, D_mul, ih]; push_cast; ring

lemma D_one : D R (1 : R⟦X⟧) = 0 := by simp [D_apply]

lemma D_X : D R (X : R⟦X⟧) = 1 - X ^ 2 := by simp [D_apply]

lemma D_natCast (m : ℕ) : D R (m : R⟦X⟧) = 0 := by
  have : (m : R⟦X⟧) = C (m : R) := by simp
  rw [this, D_apply, derivative_C, mul_zero]

lemma D_X_pow (h : ℕ) : D R ((X : R⟦X⟧) ^ h) = h • (X ^ (h - 1) - X ^ (h + 1)) := by
  cases h with
  | zero => simp [D_one]
  | succ h => rw [D_pow, D_X]; simp only [nsmul_eq_mul, Nat.add_sub_cancel]; push_cast; ring

lemma pow_succ_apply (n : ℕ) (f : R⟦X⟧) : (D R ^ (n + 1)) f = (D R ^ n) (D R f) := by
  rw [pow_succ]; rfl

lemma ev_succ (n : ℕ) (f : R⟦X⟧) : ev R (n + 1) f = ev R n (D R f) := by
  unfold ev; rw [pow_succ_apply]

lemma ev_add (n : ℕ) (f g : R⟦X⟧) : ev R n (f + g) = ev R n f + ev R n g := by
  unfold ev; rw [map_add, map_add]

lemma ev_sub (n : ℕ) (f g : R⟦X⟧) : ev R n (f - g) = ev R n f - ev R n g := by
  unfold ev; rw [map_sub, map_sub]

lemma ev_nsmul (n m : ℕ) (f : R⟦X⟧) : ev R n (m • f) = m * ev R n f := by
  unfold ev; rw [map_nsmul, map_nsmul, nsmul_eq_mul]

lemma ev_natCast_mul (n m : ℕ) (f : R⟦X⟧) : ev R n ((m : R⟦X⟧) * f) = m * ev R n f := by
  rw [← nsmul_eq_mul, ev_nsmul]

/-- The derivatives of the statement are the derivatives at 0 of the powers of X. -/
lemma bridge (k : ℕ) : ∀ n h : ℕ,
    ((OMA.S_oeis_a195415_c2.derivative k n h : ℤ) : R) = (k : R) ^ n * ev R n (X ^ h) := by
  intro n
  induction n with
  | zero =>
    intro h
    cases h with
    | zero => simp [OMA.S_oeis_a195415_c2.derivative, ev]
    | succ h => simp [OMA.S_oeis_a195415_c2.derivative, ev]
  | succ n ih =>
    intro h
    rw [OMA.S_oeis_a195415_c2.derivative, ev_succ, D_X_pow, ev_nsmul, ev_sub]
    push_cast
    rw [ih, ih]; ring

lemma derivative_vanish (k : ℕ) : ∀ n h : ℕ, n < h → OMA.S_oeis_a195415_c2.derivative k n h = 0 := by
  intro n
  induction n with
  | zero => intro h hh; simp [OMA.S_oeis_a195415_c2.derivative]; omega
  | succ n ih =>
    intro h hh
    rw [OMA.S_oeis_a195415_c2.derivative, ih (h - 1) (by omega), ih (h + 1) (by omega)]; simp

end generic

lemma numerator_eq (n : ℕ) :
    numerator n = ∑ i ∈ Finset.range n, OMA.S_oeis_a195415_c2.derivative (i + 1) n (i + 1) := by
  unfold numerator
  generalize (fun i => OMA.S_oeis_a195415_c2.derivative (i + 1) n (i + 1)) = f
  induction n with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

section period
variable {p : ℕ} [Fact p.Prime]

/-- The products (1 - X)^a (1 + X)^b. -/
noncomputable def w (a b : ℕ) : (ZMod p)⟦X⟧ := (1 - X) ^ a * (1 + X) ^ b

lemma D_w (a b : ℕ) (hab : p ∣ a + b) :
    D (ZMod p) (w a b) = ((b : ZMod p) - a) • (w a b : (ZMod p)⟦X⟧) := by
  have h1 : ∀ a : ℕ, D (ZMod p) ((1 - X) ^ a) = -((a : (ZMod p)⟦X⟧) * (1 + X) * (1 - X) ^ a) := by
    intro a
    cases a with
    | zero => simp [D_one]
    | succ a =>
      rw [D_pow, map_sub, D_one, D_X]; push_cast; ring
  have h2 : ∀ b : ℕ, D (ZMod p) ((1 + X) ^ b) = (b : (ZMod p)⟦X⟧) * (1 - X) * (1 + X) ^ b := by
    intro b
    cases b with
    | zero => simp [D_one]
    | succ b =>
      rw [D_pow, map_add, D_one, D_X]; push_cast; ring
  have h3 : ((a + b : ℕ) : (ZMod p)⟦X⟧) = 0 := by
    have : ((a + b : ℕ) : (ZMod p)⟦X⟧) = C ((a + b : ℕ) : ZMod p) := by simp
    rw [this, (ZMod.natCast_eq_zero_iff (a + b) p).2 hab, map_zero]
  have h4 : ((b : ZMod p) - a) • (w a b : (ZMod p)⟦X⟧)
      = ((b : (ZMod p)⟦X⟧) - (a : (ZMod p)⟦X⟧)) * w a b := by
    rw [PowerSeries.smul_eq_C_mul]; simp
  rw [h4]
  unfold w
  rw [D_mul, h1, h2]
  push_cast at h3
  linear_combination (-(X : (ZMod p)⟦X⟧) * (1 - X) ^ a * (1 + X) ^ b) * h3

end period

section period2
variable {p : ℕ} [Fact p.Prime]

lemma D_pow_w (a b : ℕ) (hab : p ∣ a + b) :
    (D (ZMod p) ^ p) (w a b) = D (ZMod p) (w (p := p) a b) := by
  have h : ∀ n : ℕ, (D (ZMod p) ^ n) (w a b)
      = ((b : ZMod p) - a) ^ n • (w a b : (ZMod p)⟦X⟧) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ_apply, D_w a b hab, map_smul, ih, smul_smul, pow_succ, mul_comm]
  rw [h, D_w a b hab, ZMod.pow_card]

/-- The power series on which D^p and D agree. -/
noncomputable def K : Submodule (ZMod p) (ZMod p)⟦X⟧ :=
  LinearMap.ker (D (ZMod p) ^ p - D (ZMod p))

lemma mem_K (f : (ZMod p)⟦X⟧) : f ∈ K (p := p) ↔ (D (ZMod p) ^ p) f = D (ZMod p) f := by
  unfold K; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

lemma two_pow_mem : ∀ M a b : ℕ, p ∣ a + b + M →
    (2 : (ZMod p)⟦X⟧) ^ M * w a b ∈ K (p := p) := by
  intro M
  induction M with
  | zero =>
    intro a b h
    rw [pow_zero, one_mul]
    exact (mem_K _).2 (D_pow_w a b (by simpa using h))
  | succ M ih =>
    intro a b h
    have e : (2 : (ZMod p)⟦X⟧) ^ (M + 1) * w a b
        = 2 ^ M * w a (b + 1) + 2 ^ M * w (a + 1) b := by
      unfold w; ring
    rw [e]
    exact Submodule.add_mem _
      (ih a (b + 1) (by rw [show a + (b + 1) + M = a + b + (M + 1) by ring]; exact h))
      (ih (a + 1) b (by rw [show a + 1 + b + M = a + b + (M + 1) by ring]; exact h))

lemma X_pow_mem : ∀ h M a b : ℕ, p ∣ a + b + h + M →
    (2 * X : (ZMod p)⟦X⟧) ^ h * 2 ^ M * w a b ∈ K (p := p) := by
  intro h
  induction h with
  | zero =>
    intro M a b hh
    rw [pow_zero, one_mul]
    exact two_pow_mem M a b (by simpa using hh)
  | succ h ih =>
    intro M a b hh
    have e : (2 * X : (ZMod p)⟦X⟧) ^ (h + 1) * 2 ^ M * w a b
        = (2 * X) ^ h * 2 ^ M * w a (b + 1) - (2 * X) ^ h * 2 ^ M * w (a + 1) b := by
      unfold w; ring
    rw [e]
    exact Submodule.sub_mem _
      (ih M a (b + 1) (by rw [show a + (b + 1) + h + M = a + b + (h + 1) + M by ring]; exact hh))
      (ih M (a + 1) b (by rw [show a + 1 + b + h + M = a + b + (h + 1) + M by ring]; exact hh))

lemma D_pow_X (hp2 : p ≠ 2) (h : ℕ) :
    (D (ZMod p) ^ p) (X ^ h) = D (ZMod p) ((X : (ZMod p)⟦X⟧) ^ h) := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hm := X_pow_mem (p := p) h ((p - 1) * h) 0 0
    ⟨h, by
      calc 0 + 0 + h + (p - 1) * h = (p - 1 + 1) * h := by ring
        _ = p * h := by rw [hp1]⟩
  have e : (2 * X : (ZMod p)⟦X⟧) ^ h * 2 ^ ((p - 1) * h) * w 0 0
      = ((2 : ZMod p) ^ (h + (p - 1) * h)) • ((X : (ZMod p)⟦X⟧) ^ h) := by
    rw [PowerSeries.smul_eq_C_mul]
    unfold w
    simp only [pow_zero, mul_one, map_pow]
    have : (C (2 : ZMod p) : (ZMod p)⟦X⟧) = 2 := map_ofNat C 2
    rw [this]; ring
  rw [e] at hm
  exact (mem_K _).1 ((Submodule.smul_mem_iff _ (pow_ne_zero _ h2)).1 hm)

lemma ev_period (hp2 : p ≠ 2) (n h : ℕ) (hn : 1 ≤ n) :
    ev (ZMod p) (n + (p - 1)) (X ^ h) = ev (ZMod p) n (X ^ h) := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : m + 1 + (p - 1) = m + p := by have := hp.pos; omega
  unfold ev
  rw [e, pow_add, Module.End.mul_apply, D_pow_X hp2, pow_succ_apply]

lemma der_period (hp2 : p ≠ 2) (k n h : ℕ) (hn : 1 ≤ n) :
    ((OMA.S_oeis_a195415_c2.derivative k (n + (p - 1)) h : ℤ) : ZMod p) = (OMA.S_oeis_a195415_c2.derivative k n h : ℤ) := by
  have hp : p.Prime := Fact.out
  rw [bridge, bridge, ev_period hp2 n h hn]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : m + 1 + (p - 1) = m + p := by have := hp.pos; omega
  rw [e, pow_add, ZMod.pow_card, pow_succ]

lemma num_period (hp2 : p ≠ 2) (n : ℕ) (hn : 1 ≤ n) :
    ((numerator (n + (p - 1)) : ℤ) : ZMod p) = (numerator n : ℤ) := by
  rw [numerator_eq, numerator_eq]
  push_cast
  rw [Finset.sum_congr rfl (fun i _ => der_period hp2 (i + 1) n (i + 1) hn),
    Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range (p - 1)), add_zero]
  intro i _
  rw [derivative_vanish _ n (n + i + 1) (by omega)]; simp

end period2

section hyper

/-- 1 / (1 - X^2). -/
noncomputable def I : ℚ⟦X⟧ := ((1 : ℚ⟦X⟧) - X ^ 2)⁻¹
/-- sinh 2x as a power series in X = tanh x. -/
noncomputable def Sh : ℚ⟦X⟧ := 2 * X * I
/-- cosh 2x as a power series in X = tanh x. -/
noncomputable def Ch : ℚ⟦X⟧ := (1 + X ^ 2) * I

lemma hI : ((1 : ℚ⟦X⟧) - X ^ 2) * I = 1 := PowerSeries.mul_inv_cancel _ (by simp)

lemma D_two : D ℚ (2 : ℚ⟦X⟧) = 0 := by
  rw [show (2 : ℚ⟦X⟧) = 1 + 1 by norm_num, map_add, D_one, add_zero]

lemma D_natCast_mul (m : ℕ) (f : ℚ⟦X⟧) : D ℚ ((m : ℚ⟦X⟧) * f) = m * D ℚ f := by
  rw [D_mul, D_natCast]; ring

lemma D_X_sq : D ℚ ((X : ℚ⟦X⟧) ^ 2) = 2 * X * (1 - X ^ 2) := by
  rw [D_pow, D_X]; push_cast; ring

lemma D_I : D ℚ I = 2 * X * I := by
  have h := congrArg (D ℚ) hI
  rw [D_mul, D_one, map_sub, D_one, D_X_sq] at h
  linear_combination I * h - (D ℚ I - 2 * X * I) * hI

lemma D_Sh : D ℚ Sh = 2 * Ch := by
  unfold Sh Ch
  rw [D_mul, D_mul, D_two, D_X, D_I]; ring

lemma D_Ch : D ℚ Ch = 2 * Sh := by
  unfold Sh Ch
  rw [D_mul, map_add, D_one, D_X_sq, D_I]; ring

lemma hCS : Ch ^ 2 = 1 + Sh ^ 2 := by
  unfold Sh Ch
  linear_combination ((1 - X ^ 2) * I + 1) * hI

lemma cc_I : constantCoeff I = 1 := by
  have h := congrArg constantCoeff hI
  simpa using h

lemma cc_Sh : constantCoeff Sh = 0 := by simp [Sh]

lemma cc_Ch : constantCoeff Ch = 1 := by simp [Ch, cc_I]

lemma L1 (M : ℕ) : D ℚ (Sh ^ (M + 1)) = ((2 * (M + 1) : ℕ) : ℚ⟦X⟧) * (Sh ^ M * Ch) := by
  rw [D_pow, D_Sh]; push_cast; ring

lemma L2 (M : ℕ) : D ℚ (Sh ^ (M + 1) * Ch)
    = ((2 * (M + 1) : ℕ) : ℚ⟦X⟧) * Sh ^ M + ((2 * (M + 2) : ℕ) : ℚ⟦X⟧) * Sh ^ (M + 2) := by
  rw [D_mul, L1, D_Ch]; push_cast
  linear_combination (2 * ((M : ℚ⟦X⟧) + 1)) * Sh ^ M * hCS

lemma DD_SC (m : ℕ) : D ℚ (D ℚ (Sh ^ (m + 2) * Ch))
    = ((4 * (m + 2) * (m + 1) : ℕ) : ℚ⟦X⟧) * (Sh ^ m * Ch)
      + ((4 * (m + 3) ^ 2 : ℕ) : ℚ⟦X⟧) * (Sh ^ (m + 2) * Ch) := by
  rw [L2 (m + 1), map_add, D_natCast_mul, D_natCast_mul, L1 m, L1 (m + 2)]
  push_cast; ring

lemma DD_SC0 : D ℚ (D ℚ (Sh ^ 0 * Ch)) = ((4 : ℕ) : ℚ⟦X⟧) * (Sh ^ 0 * Ch) := by
  rw [pow_zero, one_mul, D_Ch, D_mul, D_two, D_Sh]; push_cast; ring

lemma DD_SC1 : D ℚ (D ℚ (Sh ^ 1 * Ch)) = ((16 : ℕ) : ℚ⟦X⟧) * (Sh ^ 1 * Ch) := by
  rw [L2 0, map_add, D_natCast_mul, D_natCast_mul, pow_zero, D_one, L1 1]
  push_cast; ring

/-- The operator f ↦ sinh(2x) f'. -/
noncomputable def SD : ℚ⟦X⟧ →ₗ[ℚ] ℚ⟦X⟧ := (LinearMap.mulLeft ℚ Sh).comp (D ℚ)

lemma SD_apply (f : ℚ⟦X⟧) : SD f = Sh * D ℚ f := rfl

lemma SD_natCast_mul (m : ℕ) (f : ℚ⟦X⟧) : SD ((m : ℚ⟦X⟧) * f) = m * SD f := by
  rw [SD_apply, SD_apply, D_natCast_mul]; ring

lemma SD_S (M : ℕ) : SD (Sh ^ (M + 1)) = ((2 * (M + 1) : ℕ) : ℚ⟦X⟧) * (Sh ^ (M + 1) * Ch) := by
  rw [SD_apply, L1]; push_cast; ring

lemma SD_SC (M : ℕ) : SD (Sh ^ (M + 1) * Ch)
    = ((2 * (M + 1) : ℕ) : ℚ⟦X⟧) * Sh ^ (M + 1) + ((2 * (M + 2) : ℕ) : ℚ⟦X⟧) * Sh ^ (M + 3) := by
  rw [SD_apply, L2]; push_cast; ring

lemma SD2 (M : ℕ) : SD (SD (Sh ^ (M + 1) * Ch))
    = ((4 * (M + 1) ^ 2 : ℕ) : ℚ⟦X⟧) * (Sh ^ (M + 1) * Ch)
      + ((4 * (M + 2) * (M + 3) : ℕ) : ℚ⟦X⟧) * (Sh ^ (M + 3) * Ch) := by
  rw [SD_SC, map_add, SD_natCast_mul, SD_natCast_mul, SD_S M, SD_S (M + 2)]
  push_cast; ring

/-- The n-th derivative at 0 after k applications of SD. -/
noncomputable def Qv (n k : ℕ) (f : ℚ⟦X⟧) : ℚ := ev ℚ n ((SD ^ k) f)

lemma Qv_zero (n : ℕ) (f : ℚ⟦X⟧) : Qv n 0 f = ev ℚ n f := by simp [Qv]

lemma Qv_succ (n k : ℕ) (f : ℚ⟦X⟧) : Qv n (k + 1) f = Qv n k (SD f) := by
  unfold Qv; rw [pow_succ]; rfl

lemma Qv_add (n k : ℕ) (f g : ℚ⟦X⟧) : Qv n k (f + g) = Qv n k f + Qv n k g := by
  unfold Qv; rw [map_add, ev_add]

lemma Qv_natCast_mul (n k m : ℕ) (f : ℚ⟦X⟧) : Qv n k ((m : ℚ⟦X⟧) * f) = m * Qv n k f := by
  unfold Qv; rw [← nsmul_eq_mul, map_nsmul, ev_nsmul]

lemma Qv_zero_arg (n k : ℕ) : Qv n k 0 = 0 := by
  unfold Qv ev; simp

lemma ev_zero_arg (n : ℕ) : ev ℚ n 0 = 0 := by unfold ev; simp

/-- Derivatives of the wrong parity vanish at 0. -/
lemma parY : ∀ N M : ℕ, Odd (N + M) →
    ev ℚ N (Sh ^ M) = 0 ∧ ev ℚ N (Sh ^ M * Ch) = 0 := by
  intro N
  induction N with
  | zero =>
    intro M hM
    have hM0 : M ≠ 0 := by rintro rfl; simp at hM
    simp [ev, cc_Sh, hM0]
  | succ N ih =>
    intro M hM
    cases M with
    | zero =>
      have h1 := (ih 1 (by simpa using hM)).1
      constructor
      · rw [ev_succ, pow_zero, D_one, ev_zero_arg]
      · rw [ev_succ, pow_zero, one_mul, D_Ch,
          show (2 : ℚ⟦X⟧) * Sh = ((2 : ℕ) : ℚ⟦X⟧) * Sh ^ 1 by push_cast; ring,
          ev_natCast_mul, h1, mul_zero]
    | succ m =>
      have hm : Odd (N + m) := by
        rcases hM with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
      have hm2 : Odd (N + (m + 2)) := by
        rcases hM with ⟨t, ht⟩; exact ⟨t, by omega⟩
      constructor
      · rw [ev_succ, L1, ev_natCast_mul, (ih m hm).2, mul_zero]
      · rw [ev_succ, L2, ev_add, ev_natCast_mul, ev_natCast_mul, (ih m hm).1,
          (ih (m + 2) hm2).1]; simp

lemma parQ (n : ℕ) : ∀ k M : ℕ, Odd (n + M) →
    Qv n k (Sh ^ M) = 0 ∧ Qv n k (Sh ^ M * Ch) = 0 := by
  intro k
  induction k with
  | zero => intro M hM; rw [Qv_zero, Qv_zero]; exact parY n M hM
  | succ k ih =>
    intro M hM
    cases M with
    | zero =>
      have h2 : Odd (n + 2) := by rcases hM with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      constructor
      · rw [Qv_succ, pow_zero, SD_apply, D_one, mul_zero, Qv_zero_arg]
      · rw [Qv_succ, pow_zero, one_mul, SD_apply, D_Ch,
          show Sh * ((2 : ℚ⟦X⟧) * Sh) = ((2 : ℕ) : ℚ⟦X⟧) * Sh ^ 2 by push_cast; ring,
          Qv_natCast_mul, (ih 2 h2).1, mul_zero]
    | succ m =>
      have hm3 : Odd (n + (m + 3)) := by
        rcases hM with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
      constructor
      · rw [Qv_succ, SD_S, Qv_natCast_mul, (ih (m + 1) hM).2, mul_zero]
      · rw [Qv_succ, SD_SC, Qv_add, Qv_natCast_mul, Qv_natCast_mul, (ih (m + 1) hM).1,
          (ih (m + 3) hm3).1]; simp

end hyper

section divis

/-- x is 2^e times an integer. -/
def D2 (e : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x = 2 ^ e * z

lemma D2.zero (e : ℕ) : D2 e 0 := ⟨0, by simp⟩

lemma D2.add {e : ℕ} {x y : ℚ} (hx : D2 e x) (hy : D2 e y) : D2 e (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; ring⟩

lemma D2.comb {e : ℕ} {x y : ℚ} (k c : ℕ) (hy : D2 e y) (hx : x = 2 ^ k * c * y) :
    D2 (e + k) x := by
  obtain ⟨a, rfl⟩ := hy
  exact ⟨c * a, by rw [hx]; push_cast; ring⟩

lemma D2.cast {e e' : ℕ} {x : ℚ} (h : D2 e x) (he : e' = e) : D2 e' x := he ▸ h

lemma D2.comb' {e e' : ℕ} {x y : ℚ} (k c : ℕ) (hy : D2 e y) (he : e' = e + k)
    (hx : x = 2 ^ k * c * y) : D2 e' x := (hy.comb k c hx).cast he

lemma cc_two : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat _ 2

lemma ev_two (N : ℕ) (f : ℚ⟦X⟧) : ev ℚ (N + 2) f = ev ℚ N (D ℚ (D ℚ f)) := by
  rw [ev_succ, ev_succ]

lemma Qv_two (n k : ℕ) (f : ℚ⟦X⟧) : Qv n (k + 2) f = Qv n k (SD (SD f)) := by
  rw [Qv_succ, Qv_succ]

/-- Odd order: derivatives at 0 of sinh^(2m+1) cosh. -/
lemma Yodd : ∀ h m : ℕ, D2 (1 + 4 * h) (2 ^ m * ev ℚ (2 * h + 1) (Sh ^ (2 * m + 1) * Ch)) := by
  intro h
  induction h with
  | zero =>
    intro m
    cases m with
    | zero =>
      refine ⟨1, ?_⟩
      rw [show 2 * 0 + 1 = 0 + 1 from rfl, ev_succ, L2]
      simp [ev, cc_Sh, cc_two]
    | succ m =>
      have : ev ℚ (2 * 0 + 1) (Sh ^ (2 * (m + 1) + 1) * Ch) = 0 := by
        rw [show 2 * 0 + 1 = 0 + 1 from rfl, ev_succ, L2]
        simp [ev, cc_Sh]
      exact ⟨0, by rw [this]; simp⟩
  | succ h ih =>
    intro m
    rw [show 2 * (h + 1) + 1 = (2 * h + 1) + 2 by ring]
    cases m with
    | zero =>
      rw [show 2 * 0 + 1 = 1 from rfl, ev_two, DD_SC1, ev_natCast_mul]
      exact (ih 0).comb' 4 1 (by ring) (by push_cast; ring)
    | succ m =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, ev_two, DD_SC, ev_add,
        ev_natCast_mul, ev_natCast_mul, mul_add ((2 : ℚ) ^ _)]
      refine D2.add ?_ ?_
      · exact (ih m).comb' 4 ((2 * m + 3) * (m + 1)) (by ring) (by push_cast; ring)
      · exact (ih (m + 1)).comb' 4 ((m + 2) ^ 2) (by ring) (by rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring]; push_cast; ring)

lemma Qodd (h : ℕ) : ∀ j m : ℕ,
    D2 (1 + 4 * h + 2 * j) (2 ^ m * Qv (2 * h + 1) (2 * j) (Sh ^ (2 * m + 1) * Ch)) := by
  intro j
  induction j with
  | zero => intro m; rw [Qv_zero]; exact Yodd h m
  | succ j ih =>
    intro m
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, Qv_two, SD2, Qv_add, Qv_natCast_mul,
      Qv_natCast_mul, mul_add ((2 : ℚ) ^ _)]
    refine D2.add ?_ ?_
    · exact (ih m).comb' 2 ((2 * m + 1) ^ 2) (by ring) (by push_cast; ring)
    · exact (ih (m + 1)).comb' 2 ((m + 1) * (2 * m + 3)) (by ring) (by rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]; push_cast; ring)

/-- Even order: derivatives at 0 of sinh^(2m) cosh. -/
lemma Yev : ∀ H m : ℕ, D2 (2 * H + m) (ev ℚ (2 * H) (Sh ^ (2 * m) * Ch)) := by
  intro H
  induction H with
  | zero =>
    intro m
    cases m with
    | zero => exact ⟨1, by simp [ev, cc_Ch]⟩
    | succ m =>
      have : ev ℚ (2 * 0) (Sh ^ (2 * (m + 1)) * Ch) = 0 := by simp [ev, cc_Sh]
      rw [this]; exact D2.zero _
  | succ H ih =>
    intro m
    rw [show 2 * (H + 1) = 2 * H + 2 by ring]
    cases m with
    | zero =>
      rw [show 2 * 0 = 0 from rfl, ev_two, DD_SC0, ev_natCast_mul]
      exact (ih 0).comb' 2 1 (by ring) (by push_cast; ring)
    | succ m =>
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, ev_two, DD_SC, ev_add,
        ev_natCast_mul, ev_natCast_mul]
      refine D2.add ?_ ?_
      · exact (ih m).comb' 3 ((m + 1) * (2 * m + 1)) (by ring) (by push_cast; ring)
      · exact (ih (m + 1)).comb' 2 ((2 * m + 3) ^ 2) (by ring) (by rw [show 2 * (m + 1) = 2 * m + 2 by ring]; push_cast; ring)

lemma Qev (H : ℕ) : ∀ j m : ℕ,
    D2 (2 * H + (m + 1) + 4 * j) (Qv (2 * H) (2 * j) (Sh ^ (2 * m + 2) * Ch)) := by
  intro j
  induction j with
  | zero => intro m; rw [Qv_zero]; exact (Yev H (m + 1)).cast (by ring)
  | succ j ih =>
    intro m
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * m + 2 = (2 * m + 1) + 1 by ring, Qv_two,
      SD2, Qv_add, Qv_natCast_mul, Qv_natCast_mul]
    refine D2.add ?_ ?_
    · exact (ih m).comb' 4 ((m + 1) ^ 2) (by ring) (by rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring]; push_cast; ring)
    · exact (ih (m + 1)).comb' 3 ((2 * m + 3) * (m + 2)) (by ring) (by rw [show 2 * (m + 1) + 2 = 2 * m + 1 + 3 by ring]; push_cast; ring)

end divis

section final

/-- The series Sum k^n X^k. -/
noncomputable def F (n : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (fun k => (k : ℚ) ^ n)

lemma ev_high : ∀ n j : ℕ, ∀ g : ℚ⟦X⟧, n < j → ev ℚ n (X ^ j * g) = 0 := by
  intro n
  induction n with
  | zero =>
    intro j g hj
    have : j ≠ 0 := by omega
    simp [ev, this]
  | succ n ih =>
    intro j g hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : D ℚ (X ^ (i + 1) * g)
        = X ^ i * (((i + 1 : ℕ) : ℚ⟦X⟧) * (1 - X ^ 2) * g + X * D ℚ g) := by
      rw [D_mul, D_pow, D_X]; ring
    rw [ev_succ, e]
    exact ih i _ (by omega)

lemma ev_expand (n : ℕ) (f : ℚ⟦X⟧) :
    ev ℚ n f = ∑ k ∈ Finset.range (n + 1), coeff k f * ev ℚ n (X ^ k) := by
  have hdvd : (X : ℚ⟦X⟧) ^ (n + 1) ∣ f - ∑ k ∈ Finset.range (n + 1), coeff k f • (X : ℚ⟦X⟧) ^ k := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum]
    simp only [map_smul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hm), sub_self]
  obtain ⟨g, hg⟩ := hdvd
  have hf : f = (∑ k ∈ Finset.range (n + 1), coeff k f • (X : ℚ⟦X⟧) ^ k) + X ^ (n + 1) * g := by
    rw [← hg]; ring
  conv_lhs => rw [hf]
  rw [ev_add, ev_high n (n + 1) g (by omega), add_zero]
  unfold ev
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, PowerSeries.smul_eq_C_mul, map_mul, constantCoeff_C]

lemma num_eq_ev (n : ℕ) (hn : 1 ≤ n) : ((numerator n : ℤ) : ℚ) = ev ℚ n (F n) := by
  rw [ev_expand, Finset.sum_range_succ', numerator_eq]
  push_cast
  have h0 : (0 : ℚ) ^ n = 0 := zero_pow (by omega)
  simp only [F, coeff_mk, Nat.cast_zero, h0, zero_mul, add_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [bridge]

lemma F_succ (n : ℕ) : SD (F n) = 2 * F (n + 1) := by
  have h : F (n + 1) = X * PowerSeries.derivative ℚ (F n) := by
    ext k
    cases k with
    | zero => simp [F]
    | succ k =>
      rw [mul_comm, coeff_succ_mul_X, coeff_derivative]
      simp only [F, coeff_mk]; push_cast; ring
  rw [h, SD_apply, D_apply]
  unfold Sh
  linear_combination (2 * X * PowerSeries.derivative ℚ (F n)) * hI

lemma F_zero : (2 : ℚ⟦X⟧) * F 0 = 1 + Ch + Sh := by
  have hG : F 0 * (1 - X) = 1 := by
    have : F 0 = (mk 1 : ℚ⟦X⟧) := by ext k; simp [F]
    rw [this]; exact mk_one_mul_one_sub_eq_one ℚ
  unfold Sh Ch
  linear_combination (1 - 2 * F 0) * hI + 2 * (1 + X) * I * hG

lemma F_SD (n : ℕ) : ((2 ^ (n + 1) : ℕ) : ℚ⟦X⟧) * F n = (SD ^ n) (1 + Ch + Sh) := by
  induction n with
  | zero => rw [pow_zero, Module.End.one_apply, ← F_zero]; push_cast; ring
  | succ n ih =>
    rw [show SD ^ (n + 1) = SD * SD ^ n from pow_succ' SD n, Module.End.mul_apply, ← ih,
      SD_natCast_mul, F_succ]; push_cast; ring

lemma SD_pow_one (n : ℕ) (hn : 1 ≤ n) : (SD ^ n) (1 : ℚ⟦X⟧) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, Module.End.mul_apply, SD_apply, D_one, mul_zero, map_zero]

lemma num_Qv (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℚ) ^ (n + 1) * (numerator n : ℤ) = Qv n n Ch + Qv n n Sh := by
  have h := congrArg (ev ℚ n) (F_SD n)
  rw [ev_natCast_mul, ← num_eq_ev n hn, map_add, map_add, SD_pow_one n hn, zero_add, ev_add] at h
  rw [← Qv, ← Qv] at h
  rw [← h]; push_cast; ring

lemma integral_odd (h : ℕ) : ∃ z : ℤ, numerator (2 * h + 1) = 4 ^ (2 * h) * z := by
  have h1 := num_Qv (2 * h + 1) (by omega)
  have hC : Qv (2 * h + 1) (2 * h + 1) Ch = 0 := by
    have := (parQ (2 * h + 1) (2 * h + 1) 0 ⟨h, by ring⟩).2
    simpa using this
  have hS : Qv (2 * h + 1) (2 * h + 1) Sh
      = 2 * Qv (2 * h + 1) (2 * h) (Sh ^ (2 * 0 + 1) * Ch) := by
    rw [Qv_succ, show Sh = Sh ^ (0 + 1) by ring, SD_S, Qv_natCast_mul]; push_cast; ring_nf
  obtain ⟨z, hz⟩ := Qodd h h 0
  rw [hC, hS, zero_add] at h1
  rw [pow_zero, one_mul] at hz
  rw [hz] at h1
  refine ⟨z, ?_⟩
  have h2 : ((numerator (2 * h + 1) : ℤ) : ℚ) = ((4 ^ (2 * h) * z : ℤ) : ℚ) := by
    have e1 : (2 : ℚ) ^ (2 * h + 1 + 1) = 4 * 4 ^ h := by
      rw [show 2 * h + 1 + 1 = 2 * (h + 1) by ring, pow_mul]; norm_num; ring
    have e2 : (2 : ℚ) ^ (1 + 4 * h + 2 * h) = 2 * 4 ^ h * 4 ^ (2 * h) := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring
    rw [e1, e2] at h1
    have h4 : (4 : ℚ) ^ h ≠ 0 := by positivity
    push_cast
    have : (4 * 4 ^ h : ℚ) * (numerator (2 * h + 1) : ℤ) = (4 * 4 ^ h) * (4 ^ (2 * h) * z) := by
      rw [h1]; ring
    exact mul_left_cancel₀ (by positivity) this
  exact_mod_cast h2

lemma integral_even (h : ℕ) : ∃ z : ℤ, numerator (2 * h + 2) = 4 ^ (2 * h + 1) * z := by
  have h1 := num_Qv (2 * h + 2) (by omega)
  have hS : Qv (2 * h + 2) (2 * h + 2) Sh = 0 := by
    have := (parQ (2 * h + 2) (2 * h + 2) 1 ⟨h + 1, by ring⟩).1
    simpa using this
  have hC : Qv (2 * h + 2) (2 * h + 2) Ch
      = 8 * Qv (2 * (h + 1)) (2 * h) (Sh ^ (2 * 0 + 2) * Ch) := by
    have e1 : SD Ch = ((2 : ℕ) : ℚ⟦X⟧) * Sh ^ (1 + 1) := by
      rw [SD_apply, D_Ch]; push_cast; ring
    rw [Qv_succ, e1, Qv_natCast_mul, Qv_succ, SD_S, Qv_natCast_mul]
    rw [show 2 * (h + 1) = 2 * h + 2 by ring]; push_cast; ring_nf
  obtain ⟨z, hz⟩ := Qev (h + 1) h 0
  rw [hC, hS, add_zero, hz] at h1
  refine ⟨2 * z, ?_⟩
  have h2 : ((numerator (2 * h + 2) : ℤ) : ℚ) = ((4 ^ (2 * h + 1) * (2 * z) : ℤ) : ℚ) := by
    have e1 : (2 : ℚ) ^ (2 * h + 2 + 1) = 8 * 4 ^ h := by
      rw [show 2 * h + 2 + 1 = 2 * h + 3 by ring, pow_add, pow_mul]; norm_num; ring
    have e2 : (2 : ℚ) ^ (2 * (h + 1) + (0 + 1) + 4 * h) = 8 * 4 ^ h * 4 ^ (2 * h) := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring
    rw [e1, e2] at h1
    push_cast
    have : (8 * 4 ^ h : ℚ) * (numerator (2 * h + 2) : ℤ)
        = (8 * 4 ^ h) * (4 ^ (2 * h + 1) * (2 * z)) := by
      rw [h1]; ring
    exact mul_left_cancel₀ (by positivity) this
  exact_mod_cast h2

lemma integral (n : ℕ) (hn : 1 ≤ n) : ∃ z : ℤ, numerator n = 4 ^ (n - 1) * z := by
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · obtain ⟨h, rfl⟩ : ∃ h, t = h + 1 := ⟨t - 1, by omega⟩
    obtain ⟨z, hz⟩ := integral_even h
    refine ⟨z, ?_⟩
    rw [show n = 2 * h + 2 by omega, hz]; rfl
  · obtain ⟨z, hz⟩ := integral_odd t
    refine ⟨z, ?_⟩
    rw [ht, hz]; rfl

end final

end A195415c2

open OMA.S_oeis_a195415_c2 (numerator IsTerm) in
theorem OMA.solution : type_of% @OMA.S_oeis_a195415_c2.main := by
  intro p hp hp2 n hn
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := A195415c2.integral n hn
  obtain ⟨v, hv⟩ := A195415c2.integral (n + (p - 1)) (by omega)
  refine ⟨u, v, hu, hv, ?_⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h3 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h3)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hper := A195415c2.num_period hp2 n hn
  rw [hu, hv] at hper
  push_cast at hper
  have e : n + (p - 1) - 1 = (n - 1) + (p - 1) := by omega
  rw [e, pow_add, ZMod.pow_card_sub_one_eq_one h4, mul_one] at hper
  have huv : ((v : ℤ) : ZMod p) = (u : ℤ) := mul_left_cancel₀ (pow_ne_zero _ h4) hper
  exact ((ZMod.intCast_eq_intCast_iff u v p).1 huv.symm)

