import OMAStatements.S_oeis_a053830_c2
import Mathlib.Tactic.Ring

open OMA.S_oeis_a053830_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a053830_c2.main := by
  have dec (x : Nat) : ds x = ds (x/9) + x%9 := by
    cases x with
    | zero => simp [ds]
    | succ n => rw [ds]
  have block (f : Nat → Nat) (n : Nat) : ps f (9*n+9) =
      ps f (9*n) + f (ds n) + f (ds n+1) + f (ds n+2) + f (ds n+3) +
      f (ds n+4) + f (ds n+5) + f (ds n+6) + f (ds n+7) + f (ds n+8) := by
    have d (i : Nat) (hi : i < 9) : ds (9*n+i) = ds n+i := by
      rw [dec, show (9*n+i)/9=n by omega, show (9*n+i)%9=i by omega]
    have d0 : ds (9*n) = ds n := d 0 (by decide)
    rw [ps, ps, ps, ps, ps, ps, ps, ps, ps]
    rw [d 8 (by decide), d 7 (by decide), d 6 (by decide), d 5 (by decide),
      d 4 (by decide), d 3 (by decide), d 2 (by decide), d 1 (by decide), d0]
  let sq : Nat → Nat := fun x => x^2
  have step (n : Nat) :
      ps id (9*n) = 9*ps id n + 36*n ∧
      ps sq (9*n) = 9*ps sq n + 72*ps id n + 204*n := by
    induction n with
    | zero => simp [ps]
    | succ n ih =>
      rw [Nat.mul_succ, block, block sq, ih.1, ih.2]
      simp only [ps, sq, id_eq]
      constructor <;> ring
  intro k
  change ps id (9^k) = _ ∧ 3*ps sq (9^k) = _
  induction k with
  | zero => simp [ps, sq, ds]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm (9^k), (step _).1, (step _).2, ih.1]
    constructor
    · ring
    · calc
        _ = 9 * (3*ps sq (9^k)) + 3*(72*(4*k*9^k)+204*9^k) := by ring
        _ = _ := by rw [ih.2]; ring
