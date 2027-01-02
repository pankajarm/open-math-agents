import OMAStatements.S_oeis_a372205_c2
import Mathlib

/-
Route. The first conjunct is the earlier edition's proof, reused: the lemmas oddStep and oddTerm and the
power-series induction over exp(x)^r * B are those of proofs/oeis-a372205.lean (by @Volkopat, pull
request 33990, shortened by @bobcy2015, pull request 329127; itself after proofs/oeis-a217924.lean by
@Volkopat and @vubui). The second conjunct is new: with q(n) = (4^n - 1)/3 we have
q(n+1) = 2 (2 q(n)) + 1, so oddTerm gives W(n+1, r) = (r - 1) W(n, r+1) + W(n, r+2) for
W(n, r) = a(2^r q(n)). The series E = 1/(1 - x) satisfies E' = E^2, and the e.g.f. equation reads
C' = (E^2 - E) C, so (E^r C)' = (r - 1) E^(r+1) C + E^(r+2) C. Both sides satisfy the same recursion in n,
hence n! [x^n] (E^r C) = W(n, r); take r = 0.
-/

namespace OMA.P_oeis_a372205_c2

open OMA.S_oeis_a372205_c2 Nat PowerSeries

/- Lemmas oddStep and oddTerm and the proof of part1: from proofs/oeis-a372205.lean (Volkopat, bobcy2015). -/
private lemma oddStep (r k : ℕ) : a372205 (2 ^ r * (2 * k + 1)) = (-1) ^ (2 ^ r * (2 * k + 1)) * a372205 (2 ^ r * k) + a372205 (2 ^ r * (4 * k + 1) / 2) := by
  obtain ⟨n, h⟩ := exists_eq_add_one.2 (by positivity : 0 < 2 ^ r * (2 * k + 1))
  rw [h, a372205.eq_2, ← h]
  simp [padicValNat.mul, padicValNat.eq_zero_of_not_dvd]
  congr 3 <;> ring_nf <;> omega
private lemma oddTerm (r k : ℕ) : a372205 (2 ^ r * (2 * k + 1)) = (r - 1) * a372205 (2 ^ r * k) + a372205 (2 ^ (r + 1) * k) := by
  induction r generalizing k with
  | zero => rw [oddStep]; simp [pow_succ]; congr 1; omega
  | succ r ih =>
    rw [oddStep, show 2 ^ (r + 1) * (4 * k + 1) / 2 = 2 ^ r * (2 * (2 * k) + 1) by ring_nf; omega, ih]
    simp [pow_succ', pow_mul]
    ring_nf

private def U (n r : ℕ) : ℤ :=
  a372205 (2 ^ r * (2 ^ n - 1))

private lemma U_zero (r : ℕ) : U 0 r = 1 := by
  simp [U, a372205]

private lemma U_succ (n r : ℕ) :
    U (n + 1) r = U n (r + 1) + ((r : ℤ) - 1) * U n r := by
  simp only [U]
  have h2n : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ']; omega
  rw [h2n, oddTerm]
  ring

theorem part1 : ∀ B : PowerSeries ℚ,
      PowerSeries.coeff 0 B = 1 →
      PowerSeries.derivative ℚ B = (expSeries - 1) * B →
      ∀ n : ℕ,
        ((n.factorial : ℚ) * PowerSeries.coeff n B) = (a372205 (2 ^ n - 1) : ℚ) := by
  intro A h0 hd n
  rw [show expSeries = exp ℚ by ext; simp [expSeries]] at hd
  have : ∀ n r, (n ! : ℚ) * coeff n (exp ℚ ^ r * A) = U n r := by
    intro n
    induction n with
    | zero => simpa [U, a372205] using h0
    | succ n ih =>
      intro r
      have hc := congr_arg (coeff n) (show d⁄dX ℚ (exp ℚ ^ r * A) = (exp ℚ ^ (r + 1) * A) + C (r - 1 : ℚ) * (exp ℚ ^ r * A) by
        rw [Derivation.leibniz, derivative_pow, derivative_exp, hd]
        rcases r with _ | r <;> simp [pow_succ] <;> ring)
      rw [coeff_derivative, map_add, coeff_C_mul] at hc
      rw [U_succ,factorial_succ]
      push_cast [← ih]
      linear_combination ↑n ! * hc
  simpa [U] using this n 0

/- New: the second conjecture. -/
private def W (n r : ℕ) : ℤ :=
  a372205 (2 ^ r * ((4 ^ n - 1) / 3))

private lemma W_zero (r : ℕ) : W 0 r = 1 := by
  simp [W, a372205]

private lemma W_succ (n r : ℕ) :
    W (n + 1) r = ((r : ℤ) - 1) * W n (r + 1) + W n (r + 2) := by
  simp only [W]
  have h4 : 4 ^ n % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hq : (4 ^ (n + 1) - 1) / 3 = 2 * (2 * ((4 ^ n - 1) / 3)) + 1 := by
    rw [pow_succ]; omega
  rw [hq, oddTerm, show 2 ^ r * (2 * ((4 ^ n - 1) / 3)) = 2 ^ (r + 1) * ((4 ^ n - 1) / 3) by ring,
    show 2 ^ (r + 1) * (2 * ((4 ^ n - 1) / 3)) = 2 ^ (r + 2) * ((4 ^ n - 1) / 3) by ring]

private noncomputable def E : PowerSeries ℚ := PowerSeries.mk fun _ => 1

private lemma E_sq_coeff (n : ℕ) : coeff n (E ^ 2) = (n : ℚ) + 1 := by
  simp [E, pow_two, coeff_mul]

private lemma dE : d⁄dX ℚ E = E ^ 2 := by
  ext n
  rw [coeff_derivative, E_sq_coeff]
  simp [E]

private lemma jE : PowerSeries.mk (fun j => (j : ℚ)) = E ^ 2 - E := by
  ext n
  rw [map_sub, E_sq_coeff]
  simp [E]

theorem part2 : ∀ C : PowerSeries ℚ, PowerSeries.coeff 0 C = 1 →
      PowerSeries.derivative ℚ C = PowerSeries.mk (fun j => (j : ℚ)) * C →
      ∀ n : ℕ, ((n.factorial : ℚ) * PowerSeries.coeff n C) = (a372205 ((4 ^ n - 1) / 3) : ℚ) := by
  intro A h0 hd n
  rw [jE] at hd
  have : ∀ n r, (n ! : ℚ) * coeff n (E ^ r * A) = W n r := by
    intro n
    induction n with
    | zero => intro r; simp [W_zero, E]; simpa using h0
    | succ n ih =>
      intro r
      have hc := congr_arg (coeff n) (show d⁄dX ℚ (E ^ r * A) = C ((r : ℚ) - 1) * (E ^ (r + 1) * A) + (E ^ (r + 2) * A) by
        rw [Derivation.leibniz, derivative_pow, dE, hd]
        rcases r with _ | r <;> simp [pow_succ] <;> ring)
      rw [coeff_derivative, map_add, coeff_C_mul] at hc
      rw [W_succ, factorial_succ]
      push_cast [← ih]
      linear_combination ↑n ! * hc
  simpa [W] using this n 0


end OMA.P_oeis_a372205_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a372205_c2.main :=
  ⟨OMA.P_oeis_a372205_c2.part1, OMA.P_oeis_a372205_c2.part2⟩
