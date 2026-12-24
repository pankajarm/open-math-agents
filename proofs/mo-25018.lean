import OMAStatements.S_mo_25018
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_25018.main := by
  intro K _ n _
  refine ⟨Equiv.ofBijective (fun u : Kˣ × ZMod n =>
    (⟨(some (u.1 : K), u.2), by simp, by simp [u.1.ne_zero]⟩ :
      {p : Option K × ZMod n // p.1 ≠ none ∧ p.1 ≠ some 0})) ⟨?_, ?_⟩ |>.symm⟩
  · rintro ⟨a, i⟩ ⟨b, j⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext (Units.ext h.1) h.2
  · rintro ⟨⟨x, i⟩, h1, h2⟩
    cases x with
    | none => exact absurd rfl h1
    | some x =>
      have hx : x ≠ 0 := fun e => h2 (by simp [e])
      exact ⟨(Units.mk0 x hx, i), rfl⟩
