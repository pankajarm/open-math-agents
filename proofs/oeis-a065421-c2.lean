import OMAStatements.S_oeis_a065421_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_oeis_a065421_c2

private lemma step (x : Rat) (hx : 0 < x) :
    1/x - 1/(x+1) = 1/(x*(x+1)) := by
  rw [div_sub_div 1 1 hx.ne' (add_pos hx zero_lt_one).ne']
  congr 1
  ring

private lemma single (p : Nat) (hp : 0 < p) :
    0 ≤ error p ∧ error p ≤ bound p - bound (p+1) := by
  have h : 0 < (p : Rat) := Nat.cast_pos.mpr hp
  have h1 := add_pos h zero_lt_one
  have h2 := add_pos h1 zero_lt_one
  have mono : bound (p+1) ≤ bound p := by
    unfold bound
    rw [Nat.cast_add, Nat.cast_one]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos h h1)
    linarith
  unfold error
  split
  · have eq : (1 : Rat)/p + 1/((p:Rat)+2) - 2/((p:Rat)+1) =
        bound p - bound (p+1) := by
      unfold bound
      rw [Nat.cast_add, Nat.cast_one, ← step _ h, ← step _ h1,
        show (p:Rat)+1+1=(p:Rat)+2 by ring]
      ring
    rw [eq]
    exact ⟨sub_nonneg.mpr mono, le_rfl⟩
  · exact ⟨le_rfl, sub_nonneg.mpr mono⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a065421_c2.main := by
  intro s n hs
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have h := single (s+n) (by omega)
    rw [total, ← Nat.add_assoc]
    exact ⟨add_nonneg ih.1 h.1, by linarith [ih.2, h.2]⟩
