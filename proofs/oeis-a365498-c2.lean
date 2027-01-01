import OMAStatements.S_oeis_a365498_c2
import Mathlib

/-
Route. The helpers `F`, `AF` and the first identity are the proof of the earlier edition
oeis-a365498 by @Salofe (pull requests 20580 and 35658 of lefttosolve2/open-math-agents), adapted to
this namespace: a(n) is the product over p | n of r(e) with r(1) = r(2) = 2 and r(e) = 1 for e ≥ 3.
Identities 2 to 5 then follow prime by prime: r(e) * den(e) = num(e) and den(e) ≠ 0 for e ≥ 1.
-/

namespace OMA.P_oeis_a365498_c2
open OMA.S_oeis_a365498_c2 ArithmeticFunction

def F (h : ℕ → ℤ) (n : ℕ) : ℤ := n.factorization.prod fun _ k => h k

theorem F_eq (h : ℕ → ℤ) (n : ℕ) : F h n = ∏ p ∈ n.primeFactors, h (n.factorization p) := by
  unfold F Finsupp.prod
  rw [Nat.support_factorization]

theorem F_mul (h : ℕ → ℤ) {m n : ℕ} (hmn : m.Coprime n) : F h (m * n) = F h m * F h n := by
  rcases eq_or_ne m 0 with rfl | hm
  · have : n = 1 := by simpa using hmn
    subst this; simp [F]
  rcases eq_or_ne n 0 with rfl | hn
  · have : m = 1 := by simpa using hmn
    subst this; simp [F]
  unfold F
  rw [Nat.factorization_mul_of_coprime hmn, Finsupp.prod_add_index_of_disjoint]
  exact hmn.disjoint_primeFactors

theorem F_pp (h : ℕ → ℤ) (h0 : h 0 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) : F h (p ^ k) = h k := by
  unfold F
  rw [hp.factorization_pow, Finsupp.prod_single_index h0]

def AF (h : ℕ → ℤ) : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else F h n, by simp⟩

theorem AF_apply (h : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) : AF h n = F h n := by
  show (if n = 0 then 0 else F h n) = F h n
  rw [if_neg hn]

theorem AF_mult (h : ℕ → ℤ) : (AF h).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨?_, fun {m n} hm hn hmn => ?_⟩
  · rw [AF_apply h one_ne_zero]; simp [F]
  · rw [AF_apply h (mul_ne_zero hm hn), AF_apply h hm, AF_apply h hn, F_mul h hmn]

def r (e : ℕ) : ℤ := (if e = 1 then 2 else 1) * (if e = 2 then 2 else 1)

theorem sum_c (i : ℕ) : ∑ k ∈ Finset.range (i + 1), c k = r i := by
  rcases i with _ | _ | _ | _ | i
  · decide
  · decide
  · decide
  · decide
  · induction i with
    | zero => decide
    | succ i ih =>
      rw [Finset.sum_range_succ, ih]
      simp [c, r]

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = ∏ p ∈ n.primeFactors, r (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  have hL : a n = (AF c * (zeta : ArithmeticFunction ℤ)) n := by
    rw [coe_mul_zeta_apply]
    unfold a
    apply Finset.sum_congr rfl
    intro d hd
    rw [AF_apply c (Nat.pos_of_mem_divisors hd).ne', F_eq]
    rfl
  have heq : AF c * (zeta : ArithmeticFunction ℤ) = AF r := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((AF_mult c).mul isMultiplicative_zeta.natCast) _ (AF_mult r)]
    intro p i hp
    have hpi : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, AF_apply _ hpi, F_pp _ rfl hp, ← sum_c]
    apply Finset.sum_congr rfl
    intro k _
    rw [AF_apply _ (pow_ne_zero _ hp.ne_zero), F_pp _ rfl hp]
  rw [hL, heq, AF_apply _ hn0, F_eq]

theorem first (n : ℕ) (hn : 1 ≤ n) : a n = a056671 n * a368885 n := by
  rw [a_eq n hn]
  unfold a056671 a368885 r
  rw [← Finset.prod_mul_distrib]

/-- A quotient of two products over the prime factors, compared prime by prime. -/
theorem quot (n : ℕ) (num den : ℕ → ℤ)
    (hrel : ∀ e, 1 ≤ e → r e * den e = num e) (hden : ∀ e, 1 ≤ e → den e ≠ 0) :
    ((∏ p ∈ n.primeFactors, r (n.factorization p) : ℤ) : ℚ) =
      ((∏ p ∈ n.primeFactors, num (n.factorization p) : ℤ) : ℚ) /
        ((∏ p ∈ n.primeFactors, den (n.factorization p) : ℤ) : ℚ) := by
  have he : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp => by
    obtain ⟨hp', hdvd, hn0⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.Prime.factorization_pos_of_dvd hp' hn0 hdvd
  have hD : (∏ p ∈ n.primeFactors, den (n.factorization p) : ℤ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => hden _ (he p hp)
  have hN : (∏ p ∈ n.primeFactors, num (n.factorization p) : ℤ) =
      (∏ p ∈ n.primeFactors, r (n.factorization p)) *
        ∏ p ∈ n.primeFactors, den (n.factorization p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => (hrel _ (he p hp)).symm
  have hDq : ((∏ p ∈ n.primeFactors, den (n.factorization p) : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast hD
  rw [hN, Int.cast_mul, mul_div_assoc, div_self hDq, mul_one]

theorem key : ∀ n : ℕ, 1 ≤ n →
      a n = a056671 n * a368885 n ∧
      (a n : ℚ) = a034444 n / a368248 n ∧
      (a n : ℚ) = a158522 n / a307428 n ∧
      (a n : ℚ) = a369310 n / a190867 n ∧
      (a n : ℚ) = a286324 n / a368172 n := by
  intro n hn
  refine ⟨first n hn, ?_, ?_, ?_, ?_⟩ <;> rw [a_eq n hn]
  · exact quot n (fun _ => 2) (fun e => if 3 ≤ e then 2 else 1)
      (fun e he => by
        rcases e with _ | _ | _ | e <;> simp [r]
        omega)
      (fun e _ => by split_ifs <;> norm_num)
  · exact quot n (fun e => 2 * (-1) ^ e)
      (fun e => if e = 1 then -1 else if e = 2 then 1 else 2 * (-1) ^ e)
      (fun e he => by
        rcases e with _ | _ | _ | e <;> simp [r])
      (fun e _ => by split_ifs <;> simp)
  · exact quot n (fun e => if e ≤ 3 then 2 else (e : ℤ) - 1) (fun e => max 1 ((e : ℤ) - 1))
      (fun e he => by
        rcases e with _ | _ | _ | _ | e <;> simp [r] <;> omega)
      (fun e _ => by omega)
  · exact quot n (fun e => (e : ℤ) + (e % 2 : ℕ))
      (fun e => if e ≤ 2 then 1 else if e % 2 = 1 then (e : ℤ) + 1 else (e : ℤ))
      (fun e he => by
        rcases e with _ | _ | _ | e <;> simp [r] <;> (try split_ifs) <;> omega)
      (fun e _ => by split_ifs <;> omega)

end OMA.P_oeis_a365498_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a365498_c2.main := OMA.P_oeis_a365498_c2.key
