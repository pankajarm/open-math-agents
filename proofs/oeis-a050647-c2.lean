import OMAStatements.S_oeis_a050647_c2
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

open OMA.S_oeis_a050647_c2

private lemma unitFactor (x y : Nat) (h : x % 10 = 1) (d : Nat) :
    Nat.Coprime (10^d) (y^2 + y*x + x^2) := by
  have hx : x ≡ 1 [MOD 10] := h
  have hy : y ≡ y%10 [MOD 10] := by
    change y%10 = y%10%10
    simp
  have eq := ((hy.pow 2).add (hy.mul hx)).add (hx.pow 2)
  have table : ∀ z : Fin 10, Nat.gcd ((z.val^2 + z.val*1 + 1^2)%10) 10 = 1 := by decide
  apply Nat.Coprime.pow_left
  unfold Nat.Coprime
  rw [Nat.gcd_rec]
  exact (congrArg (fun r => Nat.gcd r 10) eq).trans
    (table ⟨y%10,Nat.mod_lt _ (by decide)⟩)

private lemma invariant (n : Nat) :
    2*digits n + 1 = 3^(n+1) ∧ 0 < digits n ∧ a n % 10 = 1 ∧
    10^(digits n-1) ≤ a n ^ 3 ∧ a n ^ 3 < 10^(digits n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨f,dp,unit,_,top⟩ := ih
    have small := Nat.lt_of_le_of_lt (Nat.le_self_pow (by decide : 3 ≠ 0) (a n)) top
    have dv : 10 ∣ 10^digits n := dvd_pow_self _ (by omega)
    have cap := Nat.pow_lt_pow_left
      (show a n + 10^digits n < 2 * 10^digits n by omega) (by decide : 3 ≠ 0)
    rw [Nat.mul_pow] at cap
    rw [digits,a]
    refine ⟨?_,by omega,?_,?_,?_⟩
    · rw [Nat.pow_succ 3 (n+1)]
      omega
    · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dv, unit]
    · rw [Nat.add_sub_cancel, Nat.mul_comm 3 (digits n), Nat.pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    · rw [Nat.pow_succ 10 (3 * digits n), Nat.mul_comm 3 (digits n), Nat.pow_mul]
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a050647_c2.main := by
  intro n
  obtain ⟨f,_,unit,lo,top⟩ := invariant n
  refine ⟨f,lo,top,⟨?_,?_⟩,?_⟩
  · rw [a]
    have hp : 0 < 10^digits n := Nat.pow_pos_iff.mpr (Or.inl (by decide))
    omega
  · have mod : a (n+1) ≡ a n [MOD 10^digits n] := by
      change a (n+1) % _ = a n % _
      rw [a,Nat.add_mod_right]
    exact (show a (n+1)^3 % (10^digits n) = a n ^3 % (10^digits n) from mod.pow 3).trans
      (Nat.mod_eq_of_lt top)
  · rintro y ⟨lt,suf⟩
    have c : a n ^ 3 ≡ y^3 [MOD 10^digits n] :=
      (Nat.mod_eq_of_lt top).trans suf.symm
    have le := Nat.pow_le_pow_left (Nat.le_of_lt lt) 3
    have dv := (Nat.modEq_iff_dvd' le).mp c
    have fact : y^3 - a n ^3 = (y-a n) * (y^2 + y*a n + a n ^2) := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
      rw [hu, Nat.add_sub_cancel_left]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [fact] at dv
    have lm := Nat.le_of_dvd (by omega : 0 < y-a n)
      ((unitFactor _ _ unit _).dvd_of_dvd_mul_right dv)
    rw [a]
    omega
