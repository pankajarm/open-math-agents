import OMAStatements.S_oeis_a051286_c2
import Mathlib.Data.Nat.Choose.Basic

open OMA.S_oeis_a051286_c2

private theorem hockey (t k : Nat) :
    sumTo k (fun i => Nat.choose (t+i) i) = Nat.choose (t+1+k) k := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    rw [sumTo, ih, show t+1+k = t+k+1 by omega,
      show t+1+(k+1) = t+(k+1)+1 by omega, Nat.choose_succ_succ' (t+(k+1)) k]
    try rfl

private theorem linear (f : Nat → Nat) (c n : Nat) :
    sumTo n (fun i => f i*c) = sumTo n f*c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, sumTo, ih, Nat.add_mul]

private theorem formula (t i j : Nat) :
    words t i j = Nat.choose (t+i) i * Nat.choose (t+j) j := by
  induction t generalizing i j with
  | zero => simp [words]
  | succ t ih =>
    have inner (a : Nat) :
        sumTo j (fun b => words t a b) =
          Nat.choose (t+a) a * Nat.choose (t+1+j) j := by
      simp only [ih, Nat.mul_comm (Nat.choose (t+a) a)]
      rw [linear (fun b => Nat.choose (t+b) b), hockey]
    rw [words]
    simp only [inner]
    rw [linear (fun a => Nat.choose (t+a) a), hockey]

private theorem same (m : Nat) (f g : Nat → Nat)
    (h : ∀ i, i ≤ m → f i = g i) : sumTo m f = sumTo m g := by
  induction m with
  | zero => exact h 0 (by omega)
  | succ m ih =>
    rw [sumTo, sumTo, ih (fun i hi => h i (by omega)), h (m+1) (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a051286_c2.main := by
  refine ⟨formula, ?_⟩
  intro n
  unfold ideals
  apply same
  intro k hk
  rw [formula, show n-2*k+k = n-k by omega, Nat.pow_two]
