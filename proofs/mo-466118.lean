import OMAStatements.S_mo_466118
import Mathlib
-- Credit: @pankajarm

namespace OMA.X237w1P466118
open OMA.S_mo_466118

theorem keyl {K : Type} [Field K] (C : CubicalSet) (v : C.Cell 0 → K) :
    ∀ (n : Nat) (i : Fin (n+1)) (c : C.Cell (n+1)),
      vassExt C v n (C.face n i true c) - vassExt C v n (C.face n i false c)
        = vassExt C v (n+1) c := by
  intro n
  induction n with
  | zero =>
    intro i c
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hi; rfl
  | succ n ih =>
    intro i c
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < n + 1 := by omega
      have hc : ∀ (ε δ : Bool), C.face n ⟨0, Nat.zero_lt_succ n⟩ δ (C.face (n+1) ⟨j+1, hi⟩ ε c)
          = C.face n ⟨j, hj⟩ ε (C.face (n+1) ⟨0, Nat.zero_lt_succ (n+1)⟩ δ c) := by
        intro ε δ
        exact C.face_comm n 0 (j+1) (Nat.zero_lt_succ n) hi (Nat.zero_lt_succ j) δ ε c
      show vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ true (C.face (n+1) ⟨j+1, hi⟩ true c)) -
          vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ false (C.face (n+1) ⟨j+1, hi⟩ true c)) -
          (vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ true (C.face (n+1) ⟨j+1, hi⟩ false c)) -
          vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ false (C.face (n+1) ⟨j+1, hi⟩ false c)))
          = vassExt C v (n+1) (C.face (n+1) ⟨0, Nat.zero_lt_succ (n+1)⟩ true c) -
            vassExt C v (n+1) (C.face (n+1) ⟨0, Nat.zero_lt_succ (n+1)⟩ false c)
      rw [hc, hc, hc, hc, ← ih ⟨j, hj⟩, ← ih ⟨j, hj⟩]
      ring

theorem iter_eq {K : Type} [Field K] [CharZero K] (C : CubicalSet) (v : C.Cell 0 → K) :
    ∀ n, iterateDual C v n = vassExt C v n := by
  intro n
  induction n with
  | zero => funext c; rfl
  | succ n ih =>
    funext c
    show resolvingDual C (iterateDual C v n) c = _
    rw [ih]
    unfold resolvingDual
    simp only [keyl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h : ((n + 1 : Nat) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp

end OMA.X237w1P466118

open OMA.S_mo_466118 in
theorem OMA.solution : type_of% @OMA.S_mo_466118.main := by
  intro K _ _ C v n
  have hi := OMA.X237w1P466118.iter_eq C v
  refine ⟨hi n, ?_, ?_⟩
  · rw [hi (n+1)]; rfl
  · rw [hi n]
    constructor
    · intro h c i
      rw [← sub_eq_zero, OMA.X237w1P466118.keyl]; exact h c
    · intro h c
      rw [← OMA.X237w1P466118.keyl C v n 0 c, h c 0, sub_self]
