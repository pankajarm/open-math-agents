import OMAStatements.S_mo_312622_c2
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_312622_c2.main := by
  rintro A _ _ I x P h2 h17 ⟨T, tx, nat, indec⟩
  have tI (a : A) (ha : a ∈ I) : T a ∈ I := by
    have h : T a - 3*a ∈ I := Ideal.pow_le_self (by decide : 2 ≠ 0) (indec _ ha)
    simpa using I.add_mem h (I.mul_mem_left 3 ha)
  have filt (n : ℕ) (z : A) (hz : z ∈ I^n) (hn : 1 ≤ n) :
      T z - 3^n*z ∈ I^(n+1) := by
    induction n, hn using Nat.le_induction generalizing z with
    | base =>
      rw [pow_one] at hz
      rw [pow_one]
      exact indec _ hz
    | succ n hn ih =>
      rw [pow_succ'] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro a ha b hb
        have p : T a * (T b - 3^n*b) ∈ I^(n+1+1) := by
          rw [pow_succ' I (n+1)]
          exact Ideal.mul_mem_mul (tI _ ha) (ih b hb)
        have q : (T a - 3*a)*b ∈ I^(n+1+1) := by
          rw [show n+1+1 = 2+n by omega, pow_add]
          exact Ideal.mul_mem_mul (indec _ ha) hb
        rw [map_mul, pow_succ (3 : A)]
        convert (I^(n+1+1)).add_mem p ((I^(n+1+1)).mul_mem_left (3^n) q) using 1
        ring
      · intro a b ha hb
        rw [map_add, mul_add, add_sub_add_comm]
        exact (I^(n+1+1)).add_mem ha hb
  have eig : T (P x) = 3 * P x := by
    rw [nat, tx, show 3*x = x+x+x by ring, map_add, map_add]
    ring
  have ord : ∀ j : Fin 17, 2 ≤ j.val → (3 : ZMod 31) - 3^j.val ≠ 0 := by decide
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have lift (n : ℕ) (hn : 2 ≤ n) (hle : n ≤ 17) : P x ∈ I^n := by
    induction n, hn using Nat.le_induction with
    | base => exact h2
    | succ n hn ih =>
      have h := filt n (P x) (ih (by omega)) (by omega)
      rw [eig, ← sub_mul] at h
      let c : ZMod 31 := 3 - 3^n
      let f := algebraMap (ZMod 31) A
      have hc : c ≠ 0 := ord ⟨n, by omega⟩ hn
      have k : f 3 = 3 := by
        rw [show (3 : ZMod 31) = 1+1+1 by decide, map_add, map_add, map_one]
        ring
      have hf : f c = 3 - 3^n := by unfold c; rw [map_sub, map_pow, k]
      rw [← hf] at h
      have hh := (I^(n+1)).mul_mem_left (f c⁻¹) h
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hh
  exact h17 (lift 17 (by decide) le_rfl)
