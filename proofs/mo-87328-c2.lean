import OMAStatements.S_mo_87328_c2
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Equiv.Defs

open OMA.S_mo_87328_c2

theorem OMA.solution : type_of% @OMA.S_mo_87328_c2.main := by
  intro a b c d
  let f : Common a b c d → Table a b c d := fun p =>
    ⟨(p.val.2 + (a-d), a - (p.val.2 + (a-d)),
       c - (p.val.2 + (a-d)), p.val.2 + (d-a)), by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := p.property
      exact ⟨by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega)⟩⟩
  let g : Table a b c d → Common a b c d := fun t =>
    ⟨(a+b - min t.val.1 t.val.2.2.2, min t.val.1 t.val.2.2.2), by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := t.property
      exact ⟨by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega), by first | omega | (dsimp only; omega)⟩⟩
  have left : Function.LeftInverse g f := by
    intro p
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := p.property
    apply Subtype.ext
    dsimp only [g,f]
    exact Prod.ext (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))
  have right : Function.RightInverse g f := by
    intro t
    obtain ⟨h₁,h₂,h₃,h₄⟩ := t.property
    apply Subtype.ext
    dsimp only [g,f]
    exact Prod.ext (by first | omega | (dsimp only; omega)) (Prod.ext (by first | omega | (dsimp only; omega)) (Prod.ext (by first | omega | (dsimp only; omega)) (by first | omega | (dsimp only; omega))))
  exact ⟨⟨f,g,left,right⟩, fun _ => rfl, fun _ => rfl⟩
