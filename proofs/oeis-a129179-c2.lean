import OMAStatements.S_oeis_a129179_c2
import Mathlib.Tactic.Ring

open OMA.S_oeis_a129179_c2

private def liftArea (h x : Nat) := 2*x+h^2

private theorem oneRow (f g : Nat → List Nat)
    (hf : ∀ q, f ((q+1)/2) = (g q).map (liftArea ((q+1)/2))) (h : Nat) :
    moves f h = (terms g (2*h+1)).map (liftArea h) := by
  induction h with
  | zero =>
    have h₀ : f 0 = (g 0).map (liftArea 0) := hf 0
    have h₁ : f 1 = (g 1).map (liftArea 1) := hf 1
    have eq : add 1 ∘ liftArea 1 = liftArea 0 ∘ add 1 := by
      funext x
      simp only [Function.comp_apply, add, liftArea]
      ring
    change moves f 0 = (terms g (0+1)).map (liftArea 0)
    rw [moves, terms, terms, h₀, h₁, List.map_append, List.map_map, List.map_map, eq]
  | succ h ih =>
    have h₀ := hf (2*h+1+1)
    have h₁ := hf (2*h+1+1+1)
    rw [show (2*h+1+1+1)/2 = h+1 by omega] at h₀
    rw [show (2*h+1+1+1+1)/2 = h+2 by omega] at h₁
    have down : add (2*h+1) ∘ liftArea h = liftArea (h+1) := by
      funext x
      simp only [Function.comp_apply, add, liftArea]
      ring
    have horiz : add (4*(h+1)) ∘ liftArea (h+1) = liftArea (h+1) ∘ add (2*h+1+1) := by
      funext x
      simp only [Function.comp_apply, add, liftArea]
      ring
    have up : add (2*h+3) ∘ liftArea (h+2) = liftArea (h+1) ∘ add (2*h+1+1+1) := by
      funext x
      simp only [Function.comp_apply, add, liftArea]
      ring
    rw [show 2*(h+1)+1 = 2*h+1+1+1 by omega, terms, terms, moves, ih, h₀, h₁]
    simp only [List.map_append, List.map_map, down, horiz, up]

private theorem general (n q : Nat) :
    doubled n ((q+1)/2) = (R n q).map (liftArea ((q+1)/2)) := by
  induction n generalizing q with
  | zero => simp [doubled, R, liftArea]
  | succ n ih =>
    rw [doubled, R, show q + q%2 + 1 = 2*((q+1)/2)+1 by omega]
    exact oneRow (doubled n) (R n) ih _

theorem OMA.solution : type_of% @OMA.S_oeis_a129179_c2.main := by
  intro n
  have h : doubled n 0 = (R n 0).map (liftArea 0) := general n 0
  rw [h, List.map_map]
  have e : (fun x : Nat => x / 2) ∘ liftArea 0 = id := by
    funext x
    change (2*x+0)/2 = x
    omega
  rw [e, List.map_id]
