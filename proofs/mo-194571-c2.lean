import OMAStatements.S_mo_194571_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

open OMA.S_mo_194571_c2

variable {R : Type} [CommRing R]

private theorem telescope (z : R) (v : ℕ → R) (n : ℕ) :
    evaluation z n (differential z v) = -(z^(n+1) * v n) := by
  induction n with
  | zero => simp [evaluation,differential]
  | succ n ih =>
    unfold evaluation at *
    rw [Finset.sum_range_succ,ih,differential,pow_succ z (n+1)]
    ring

private theorem backStep (z : R) (d : ℕ) (w : ℕ → R)
    (hw : lengthBound (d+1) w) (i : ℕ) :
    lift z d w i = z * lift z d w (i+1) + w (i+1) := by
  unfold lift
  by_cases hi : i < d
  · rw [show d-i = d-(i+1)+1 by omega, Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_zero,one_mul,add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show i+1+(j+1) = i+1+1+j by omega,pow_succ]
    ring
  · simp [Nat.sub_eq_zero_of_le (show d ≤ i by omega),
      Nat.sub_eq_zero_of_le (show d ≤ i+1 by omega),hw (i+1) (by omega)]

private theorem splitEval (z : R) (d : ℕ) (w : ℕ → R) :
    evaluation z d w = z * lift z d w 0 + w 0 := by
  unfold evaluation lift
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,one_mul,Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show 0+1+j = j+1 by omega,pow_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_194571_c2.main := by
  intro R _ d z
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    refine ⟨?_,by rw [telescope,hv d le_rfl,mul_zero,neg_zero]⟩
    intro i hi
    cases i with
    | zero => omega
    | succ i => simp [differential,hv i (by omega),hv (i+1) (by omega)]
  · intro v u hv hu he
    have step (k i : ℕ) (hi : d ≤ i+k) : v i = u i := by
      induction k generalizing i with
      | zero => rw [hv i hi,hu i hi]
      | succ k ih =>
        have h := congrFun he (i+1)
        rw [differential,differential,ih (i+1) (by omega)] at h
        have e := congrArg (fun y => y + z * u (i+1)) h
        simpa using e
    exact funext (fun i => step d i (by omega))
  · intro w hw
    have hb : lengthBound d (lift z d w) := by
      intro i hi
      simp [lift,Nat.sub_eq_zero_of_le hi]
    refine ⟨hb,?_⟩
    constructor
    · intro e
      rw [← e,telescope,hb d le_rfl,mul_zero,neg_zero]
    · intro e
      funext i
      cases i with
      | zero =>
        rw [splitEval] at e
        rw [differential]
        exact (eq_neg_of_add_eq_zero_right e).symm
      | succ i =>
        rw [differential,backStep z d w hw i]
        ring
  · intro r
    refine ⟨fun i => if i = 0 then r else 0,?_,?_⟩
    · intro i hi
      simp [show i ≠ 0 by omega]
    · simp [evaluation]
