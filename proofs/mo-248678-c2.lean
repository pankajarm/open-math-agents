import OMAStatements.S_mo_248678_c2
import Mathlib.GroupTheory.OrderOfElement

open OMA.S_mo_248678_c2

private theorem iterateRelation {G : Type} [Group G] {F τ : G} {q : ℕ}
    (h : SemiconjBy F τ (τ^q)) (n : ℕ) :
    SemiconjBy (F^n) τ (τ^(q^n)) := by
  induction n with
  | zero => simp [SemiconjBy]
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_mul]
    exact (ih.pow_right q).mul_left h

theorem OMA.solution : type_of% @OMA.S_mo_248678_c2.main := by
  intro G inst F τ q r hq hr rel comm
  have strong : 1 < q^r := one_lt_pow₀ hq hr.ne'
  have pos : 0 < r * (q^r - 1) := Nat.mul_pos hr (by omega)
  have h := (iterateRelation (F := F) (τ := τ) (q := q) rel r).pow_right r
  have hpow : τ^r = (τ^(q^r))^r :=
    mul_right_cancel (comm.eq.symm.trans h.eq)
  rw [← pow_mul, Nat.mul_comm, pow_mul] at hpow
  have hz : τ^(r * (q^r - 1)) = 1 := by
    rw [pow_mul]
    apply mul_right_cancel (b := τ^r)
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q^r)]
    exact hpow.symm
  have hd := orderOf_dvd_of_pow_eq_one hz
  exact ⟨pos, hd, Nat.le_of_dvd pos hd⟩
