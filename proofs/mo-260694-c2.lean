import OMAStatements.S_mo_260694_c2
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_260694_c2

variable {G : Type} [Group G]

private theorem split (a b : G) (k : Nat) :
    Cost a b (strip a b (k+1)) (strip a b k * strip a b k) 1 := by
  have h : Cost a b (b^k * (b*a*b⁻¹) * (b^k)⁻¹)
      (b^k * (a*a) * (b^k)⁻¹) (0+1+0) :=
    Cost.times (Cost.times (Cost.same _) Cost.tile) (Cost.same _)
  simpa [strip,pow_succ,mul_inv_rev,mul_assoc] using h

private theorem expand (a b : G) (k : Nat) :
    Cost a b (strip a b k) (a^(2^k)) (2^k-1) := by
  induction k with
  | zero => simpa [strip] using (Cost.same (a:=a) (b:=b) a)
  | succ k ih =>
    have h := Cost.chain (split a b k) (Cost.times ih ih)
    have hp : 0 < 2^k := Nat.pow_pos (by decide)
    have hc : 2^(k+1)-1 = 1 + ((2^k-1)+(2^k-1)) := by
      rw [Nat.pow_succ]
      omega
    rw [hc,Nat.pow_succ,pow_mul,pow_two]
    exact h

theorem OMA.solution : type_of% @OMA.S_mo_260694_c2.main := by
  intro G _ a b k
  have h := expand a b k
  have c := Cost.times (Cost.times (Cost.times (Cost.same a⁻¹) h) (Cost.same a)) h.invert
  have comm (n : Nat) : a⁻¹ * a^n * a * (a^n)⁻¹ = 1 := by
    rw [mul_assoc a⁻¹,← pow_succ,pow_succ' a,inv_mul_cancel_left,mul_inv_cancel]
  rw [comm] at c
  simpa [Nat.two_mul] using c
