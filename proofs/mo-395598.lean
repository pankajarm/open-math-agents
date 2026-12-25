import OMAStatements.S_mo_395598
import Mathlib

namespace OMA_H_S
open OMA.S_mo_395598

theorem add_ob {V : Type} [AddCommGroup V] [Module ℚ V] (Q : LinearMap.BilinForm ℚ V)
    (hQ : ∀ x y, Q x y = Q y x) (t x y : Pont V) :
    obstruction Q t (whitney Q x y) = obstruction Q t x + obstruction Q t y + Q x.p1 y.p1 / 72 := by
  simp only [obstruction, hirzebruch, whitney, map_add, LinearMap.add_apply]
  rw [hQ x.p1 t.p1, hQ y.p1 t.p1, hQ y.p1 x.p1]
  ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_395598.main := by
  open OMA.S_mo_395598 in
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ e T u v
    have : T * ((u - 1) * (v - 1)) = T * (u * v) - T * u - T * v + T := by ring
    rw [this, map_add, map_sub, map_sub]
    ring
  · intro V _ _ Q hQ t x
    have h1 := OMA_H_S.add_ob Q hQ t
    have h2 : obstruction Q t x = 0 → obstruction Q t (whitney Q x x) = Q x.p1 x.p1 / 72 := by
      intro h
      rw [h1, h]
      ring
    refine ⟨fun y => h1 x y, ?_, h2, ?_⟩
    · have hp : ∀ n : ℕ, (copies Q x n).p1 = (n : ℚ) • x.p1 := by
        intro n
        induction n with
        | zero => simp [copies]
        | succ n ih => simp [copies, whitney, ih, add_smul]
      intro n
      induction n with
      | zero => simp [copies, obstruction, hirzebruch, whitney]
      | succ n ih =>
        rw [copies, h1, ih, hp, Nat.choose_succ_succ', Nat.choose_one_right]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Nat.reduceAdd]
        push_cast
        ring
    · intro h hpos
      rw [h2 h]
      constructor
      · intro h0
        by_contra hne
        have := hpos _ hne
        linarith
      · intro h0
        simp [h0]
  · intro a b s
    refine ⟨2 * (24 * a) * (24 * b) / 7, ?_, ?_⟩
    · simp [obstruction, hirzebruch, whitney, hyperbolic]
      ring
    · simp [obstruction, hirzebruch, whitney, hyperbolic]
      ring
