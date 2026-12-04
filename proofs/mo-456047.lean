import OMAStatements.S_mo_456047
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.W200.aux456047.{w, u} : ¬ (∀ (κ : Cardinal.{u}),
      HasLimits (OMA.S_mo_456047.LindelofHausdorff κ)ᵒᵖ ∧
        HasColimits (OMA.S_mo_456047.LindelofHausdorff κ)ᵒᵖ ∧
          IsLocallyPresentable.{w} (OMA.S_mo_456047.LindelofHausdorff κ)ᵒᵖ) := by
  intro h
  have := (h 0).1
  have hX := (⊤_ (OMA.S_mo_456047.LindelofHausdorff (0 : Cardinal.{u}))ᵒᵖ).unop.property
  obtain ⟨s, hs, -⟩ := hX.1 (ι := PUnit.{u+1}) (fun _ => Set.univ) (fun _ => isOpen_univ)
    (by intro x _; simp)
  exact absurd hs (not_lt.mpr zero_le)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456047.main) := OMA.W200.aux456047
