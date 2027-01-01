import OMAStatements.S_oeis_a373034_c2
import Mathlib.Init

open OMA.S_oeis_a373034_c2

private theorem bounds (n : Nat) (x y : Cube n) :
    dist n x y ≤ n ∧ (dist n x y = 0 ↔ x = y) := by
  induction n with
  | zero =>
    change 0 ≤ 0 ∧ (0 = 0 ↔ (x : Unit) = y)
    exact ⟨Nat.le_refl _, ⟨fun _ => @Subsingleton.elim Unit _ x y, fun _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨h,g⟩ := ih x.1 y.1
    rw [dist]
    constructor
    · split <;> omega
    · constructor
      · intro e
        apply Prod.ext
        · apply g.mp
          split at e <;> omega
        · split at e
          · assumption
          · omega
      · rintro rfl
        simp [g]

private theorem canonical (n k : Nat) (hk : k ≤ n) :
    dist n (vertex n 0) (vertex n k) = k := by
  induction n generalizing k with
  | zero => rw [dist]; omega
  | succ n ih =>
    cases k with
    | zero => exact (bounds _ _ _).2.mpr rfl
    | succ k =>
      simp only [vertex, dist]
      rw [ih k (by omega)]
      rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a373034_c2.main := by
  intro n
  constructor
  · intro x y a b
    by_cases h : a = b
    · simp [dist,h]
    · simp [dist,h,(bounds n x y).2]
  · intro C hinv
    have rowEq (x y : Cube n) :
        C (x,false) (y,true) = row (n+1) C (dist n x y+1) ∧
        C (x,false) (y,false) = row (n+1) C (dist n x y) := by
      have h := (bounds n x y).1
      unfold row
      constructor
      · apply hinv
        rw [canonical _ _ (by omega : dist n x y+1 ≤ n+1)]
        rfl
      · apply hinv
        rw [canonical _ _ (by omega : dist n x y ≤ n+1)]
        rfl
    constructor
    · intro h k hk
      have he := h (vertex n 0) (vertex n k)
      rw [(rowEq ..).1, (rowEq ..).2, canonical n k hk] at he
      exact he
    · intro h x y
      rw [(rowEq x y).1, (rowEq x y).2]
      exact h _ (bounds n x y).1
