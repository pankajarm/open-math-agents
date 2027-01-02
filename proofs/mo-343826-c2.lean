import OMAStatements.S_mo_343826_c2
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

open OMA.S_mo_343826_c2

theorem OMA.solution : type_of% @OMA.S_mo_343826_c2.main := by
  intro n x y b h hd hx hy
  have det : x 0 * y 1 - y 0 * x 1 = 1 := hd 0 (Nat.zero_le n)
  have lin : ∀ a c : ℤ, recurrence n b (fun i => a * x i + c * y i) := by
    intro a c i hi
    dsimp
    calc
      _ = a * (x i + x (i+2)) + c * (y i + y (i+2)) := by ring
      _ = _ := by rw [hx i hi, hy i hi]; ring
  constructor
  · intro hh
    let a := h 0 * y 1 - h 1 * y 0
    let c := x 0 * h 1 - x 1 * h 0
    refine ⟨(a,c), ?_, ?_⟩
    · intro i hi
      change h i = a * x i + c * y i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        match i with
        | 0 =>
          calc
            h 0 = h 0 * (x 0 * y 1 - y 0 * x 1) := by rw [det,mul_one]
            _ = _ := by dsimp [a,c]; ring
        | 1 =>
          calc
            h 1 = h 1 * (x 0 * y 1 - y 0 * x 1) := by rw [det,mul_one]
            _ = _ := by dsimp [a,c]; ring
        | j+2 =>
          have e := hh j (by omega)
          rw [ih j (by omega) (by omega), ih (j+1) (by omega) (by omega)] at e
          exact add_left_cancel (e.trans (lin a c j (by omega)).symm)
    · rintro ⟨r,s⟩ e
      have h₀ : h 0 = r * x 0 + s * y 0 := e 0 (by omega)
      have h₁ : h 1 = r * x 1 + s * y 1 := e 1 (by omega)
      apply Prod.ext
      · change r = a
        calc
          r = r * (x 0 * y 1 - y 0 * x 1) := by rw [det,mul_one]
          _ = a := by dsimp [a]; rw [h₀,h₁]; ring
      · change s = c
        calc
          s = s * (x 0 * y 1 - y 0 * x 1) := by rw [det,mul_one]
          _ = c := by dsimp [c]; rw [h₀,h₁]; ring
  · rintro ⟨m,hm,_⟩ i hi
    rw [hm i (by omega), hm (i+2) (by omega), hm (i+1) (by omega)]
    exact lin m.1 m.2 i hi
