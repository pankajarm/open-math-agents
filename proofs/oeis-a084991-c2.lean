import OMAStatements.S_oeis_a084991_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a084991_c2

private def leftPrime : Nat → Nat
  | 4 => 2
  | 66 | 88 | 262 | 282 | 414 | 444 | 454 | 484 | 606 | 636 | 666 | 696 | 828 | 858 | 868 | 888 => 5
  | 212 => 13
  | 222 | 252 | 292 | 808 | 838 | 898 => 11
  | 474 | 626 | 818 => 7
  | 848 | 878 => 19
  | _ => 3

private def trial (p : Nat) : Bool :=
  (List.range 32).all (fun d => decide (d ∣ p → d = 1))

private theorem trialSpec (p : Nat) (hl : 32 ≤ p) (hu : p ≤ 999) :
    p.Prime ↔ trial p = true := by
  rw [Nat.prime_def_lt]
  simp only [trial,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h d hd hf
    exact h.2 d (by omega) hf
  · intro h
    refine ⟨by omega,?_⟩
    rintro d hd ⟨e,he⟩
    by_cases hh : d < 32
    · exact h d hh ⟨e,he⟩
    have hse : e < 32 := by
      by_cases hes : 32 ≤ e
      · have := Nat.mul_le_mul (Nat.le_of_not_gt hh) hes
        omega
      · omega
    have he1 := h e hse ⟨d,by rw [he,Nat.mul_comm]⟩
    rw [he1,Nat.mul_one] at he
    omega


private def primeTest (p : Nat) : Bool :=
  if p < 32 then decide p.Prime else trial p

private theorem primeTestSpec (p : Nat) (hp : p < 1000) :
    primeTest p = true ↔ p.Prime := by
  unfold primeTest
  split
  · simp
  · exact (trialSpec p (by omega) (by omega)).symm

private theorem witness : ∀ i : Fin 500,
    let n := 2*i.val
    let p := leftPrime n
    4 ≤ n → (n < 10 ∨ (10 ≤ n ∧ n < 100 ∧ n/10 = n%10) ∨
      (100 ≤ n ∧ n < 1000 ∧ n/100 = n%10)) →
      primeTest p = true ∧ primeTest (n-p) = true ∧ p ≤ 19 ∧ p ≤ n := by
  decide +kernel

private theorem sharp : ∀ i : Fin 19, i.val.Prime → primeTest (848-i.val) ≠ true := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a084991_c2.main := by
  constructor
  · intro n hn he hp
    have hl : n < 1000 := by unfold smallPal at hp; omega
    have h := witness ⟨n/2,by omega⟩
    dsimp only at h
    rw [show 2*(n/2) = n by omega] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h hn hp
    exact ⟨leftPrime n,n-leftPrime n,(primeTestSpec _ (by omega)).mp h₁,
      (primeTestSpec _ (by omega)).mp h₂,h₃,by omega⟩
  · intro p q hp hq he
    by_cases h : p < 19
    · have h' : ¬ (848-p).Prime := by
        rw [← primeTestSpec _ (by omega)]
        exact sharp ⟨p,h⟩ hp
      rw [show 848-p = q by omega] at h'
      exact False.elim (h' hq)
    · omega
