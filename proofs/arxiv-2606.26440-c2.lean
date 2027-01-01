import OMAStatements.S_arxiv_2606_26440_c2
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open OMA.S_arxiv_2606_26440_c2

private lemma small_factor (m n q : ℕ) (big : 2 ^ (2*m + 6) ≤ n) (hq : 2 ≤ q) :
    (2*n) ^ (m+1) ≤ q ^ (n/2) := by
  have hn : n ≠ 0 := (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) big).ne'
  have logBound : 2*m + 6 ≤ n.log2 := (Nat.le_log2 hn).mpr big
  let k := (n.log2 - 6) / 2
  have kLo : m ≤ k := by unfold k; omega
  have kHi : 2*k + 6 ≤ n.log2 := by unfold k; omega
  have kTop : n.log2 ≤ 2*k + 7 := by unfold k; omega
  have kt : k < 2^k := Nat.lt_two_pow_self
  have mult := Nat.mul_le_mul (show n.log2 + 2 ≤ 32 * 2^k by omega)
    (show m + 1 ≤ 2^k by omega)
  have size : 2^(2*k+6) ≤ n := (Nat.le_log2 hn).mp kHi
  rw [show 2*k+6 = 6 + (k+k) by omega, Nat.pow_add, Nat.pow_add] at size
  rw [Nat.mul_assoc] at mult
  have exponent : (n.log2+2)*(m+1) ≤ n/2 := by omega
  have start : 2*n ≤ 2^(n.log2+2) := by
    have e : n < 2^(n.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ]
    omega
  calc
    (2*n)^(m+1) ≤ (2^(n.log2+2))^(m+1) := Nat.pow_le_pow_left start _
    _ = 2^((n.log2+2)*(m+1)) := (Nat.pow_mul _ _ _).symm
    _ ≤ 2^(n/2) := Nat.pow_le_pow_right (by decide) exponent
    _ ≤ q^(n/2) := Nat.pow_le_pow_left hq _

private lemma divisor_bound (q n : ℕ) (P : ℕ → ℕ)
    (hq : 2 ≤ q)
    (count : ∀ d : ℕ, 0 < d → d * P d + (∑ i ∈ proper d, i * P i) = q^d) :
    (∑ d ∈ proper n, d * P d) ≤ n * q^(n/2) := by
  have hd (d : ℕ) (h : d ∈ proper n) : d * P d ≤ q^(n/2) := by
    obtain ⟨hl, hp, z, eq⟩ := Finset.mem_filter.mp h
    have lt := Finset.mem_range.mp hl
    have hz : 2 ≤ z := by
      by_contra notbig
      rcases (show z = 0 ∨ z = 1 by omega) with e|e <;> rw [e] at eq <;> simp at eq <;> omega
    have dd : d*2 ≤ n := by rw [eq]; exact Nat.mul_le_mul_left d hz
    calc
      d * P d ≤ q^d := by rw [← count d hp]; exact Nat.le_add_right _ _
      _ ≤ q^(n/2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcard : (proper n).card ≤ n := by
    unfold proper
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  calc
    (∑ d ∈ proper n, d * P d) ≤ ∑ _d ∈ proper n, q^(n/2) := Finset.sum_le_sum hd
    _ = (proper n).card * q^(n/2) := Finset.sum_const_nat (fun _ _ => rfl)
    _ ≤ n * q^(n/2) := Nat.mul_le_mul_right _ hcard

private lemma remove_factor (m q n A : ℕ) (hq : 2 ≤ q)
    (h : q^n ≤ 2*n*A) (b : (2*n)^(m+1) ≤ q^n) :
    q^(n*m) ≤ A^(m+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^n from Nat.pow_pos (by omega))
  calc
    q^n * q^(n*m) = (q^n)^(m+1) := by
      rw [Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
    _ ≤ (2*n*A)^(m+1) := Nat.pow_le_pow_left h _
    _ = (2*n)^(m+1) * A^(m+1) := Nat.mul_pow _ _ _
    _ ≤ q^n * A^(m+1) := Nat.mul_le_mul_right _ b

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_26440_c2.main := by
  intro F inst ft q hcard hq χ D hχ hD count
  have align (n : ℕ) : bias χ D n = (primes F n).card := by
    unfold bias
    rw [Finset.sum_const_nat (m := 1) (h₁ := ?_), Nat.mul_one]
    intro v hv
    rcases hχ _ (hD n v hv) with e | e <;> rw [e] <;> decide
  constructor
  · intro n
    rw [align, hcard]
    simpa only [Fintype.card_fun, Fintype.card_fin] using (primes F n).card_le_univ
  · intro m n big
    rw [align]
    have posn : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) big
    have sm := small_factor m n q big hq
    have bound : 2*n ≤ q^(n/2) := by
      calc
        2*n = (2*n)^1 := (Nat.pow_one _).symm
        _ ≤ (2*n)^(m+1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ q^(n/2) := sm
    have lower : 2 * (n * q^(n/2)) ≤ q^n := by
      rw [← Nat.mul_assoc]
      calc
        2*n * q^(n/2) ≤ q^(n/2) * q^(n/2) := Nat.mul_le_mul_right _ bound
        _ = q^(n/2+n/2) := (Nat.pow_add _ _ _).symm
        _ ≤ q^n := Nat.pow_le_pow_right (by omega) (by omega)
    have lim := divisor_bound q n (fun d => (primes F d).card) hq count
    have key := count n posn
    apply remove_factor m q n _ hq _ (sm.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [Nat.mul_assoc]
    omega
