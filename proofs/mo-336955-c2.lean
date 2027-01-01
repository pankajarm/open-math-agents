import OMAStatements.S_mo_336955_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_336955_c2

private def first : Nat → Nat
  | 0 => 0
  | n+1 => first n + rho (n+1)

private theorem oddTerm (n : Nat) : rho (2*n+1) = 1 := by
  rw [rho,if_neg (by omega),if_pos (by omega)]

private theorem evenTerm (n : Nat) : rho (2*n+1+1) = rho (n+1) + 1 := by
  rw [rho,if_neg (by omega),if_neg (by omega),show (2*n+1+1)/2 = n+1 by omega]

private theorem evenSum (n : Nat) :
    first (2*n) = 2*n + first n ∧
    moment (2*n) = 2*n + moment n + 2*first n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega]
    simp only [first,moment,oddTerm,evenTerm,ih.1,ih.2]
    constructor <;> ring

private theorem halve (n : Nat) :
    first n = n + first (n/2) ∧
    moment n = n + moment (n/2) + 2*first (n/2) := by
  have h := evenSum (n/2)
  by_cases he : n = 2*(n/2)
  · rw [← he] at h
    exact h
  have ho : n = 2*(n/2)+1 := by omega
  have ha : first n = first (2*(n/2))+1 :=
    (congrArg first ho).trans (by rw [first,oddTerm])
  have hb : moment n = moment (2*(n/2))+1 :=
    (congrArg moment ho).trans (by rw [moment,oddTerm])
  omega

private theorem approx (k n : Nat) (h : n < 2^k) :
    first n ≤ 2*n ∧ 2*n ≤ first n + k ∧
    moment n ≤ 6*n ∧ 6*n ≤ moment n + k*(k+4) := by
  induction k generalizing n with
  | zero =>
    have he : n = 0 := by omega
    subst n
    decide
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have ha := ih (n/2) (by omega)
    have hb := halve n
    rw [show (k+1)*(k+1+4) = k*(k+4)+2*k+5 by ring]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_336955_c2.main := by
  refine ⟨fun k n h => (approx k n h).2.2,?_⟩
  have dyadic (k : Nat) :
      first (2^k)+1 = 2*2^k ∧ moment (2^k)+2*k+5 = 6*2^k := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      rw [show 2^(k+1) = 2*2^k by rw [Nat.pow_succ,Nat.mul_comm]]
      have he := evenSum (2^k)
      omega
  exact fun k => (dyadic k).2
