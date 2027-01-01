import OMAStatements.S_oeis_a164950_c2
import Mathlib.Init

open OMA.S_oeis_a164950_c2

private theorem spent (x y : Board) (h : move x y) :
    lives y + 1 = lives x ∧ 0 < lives y := by
  cases h <;> simp only [lives] <;> omega

private theorem budget (x y : Board) (k : Nat) (hx : 0 < lives x) (h : play x k y) :
    lives y + k = lives x ∧ 0 < lives y := by
  induction h with
  | start => exact ⟨rfl,hx⟩
  | next _ hm ih =>
    have hs := spent _ _ hm
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a164950_c2.main := by
  constructor
  · intro n k y hn h
    have hl : lives (0,0,n) = 3*n := by simp [lives]
    have hb := budget (0,0,n) y k (by rw [hl]; omega) h
    omega
  · have data : ∀ i : Fin 21, 5 ≤ i.val →
        (published.getD (i.val-1) 0 = 1 ↔ i.val%6 = 0 ∨ i.val%6 = 4 ∨ i.val%6 = 5) := by
      decide +kernel
    exact fun n hn hu => data ⟨n,by omega⟩ hn
