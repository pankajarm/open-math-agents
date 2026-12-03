import OMAStatements.S_mo_408690
import Mathlib

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory SSet.modelCategoryQuillen in
theorem OMA.solution : type_of% @OMA.S_mo_408690.main := by
  intro n m k K hK f
  have ha := SSet.anodyneExtensions.whiskerLeft (SSet.anodyneExtensions.horn_ι (n := m + 1) k)
    (SSet.stdSimplex.obj (SimplexCategory.mk n))
  have hp : (HomotopicalAlgebra.fibrations SSet) (terminal.from K) := by
    rw [← HomotopicalAlgebra.fibration_iff]; exact hK
  have hl := ha _ hp
  have sq : CommSq f (SSet.stdSimplex.obj (SimplexCategory.mk n) ◁ (SSet.horn (m + 1) k).ι)
      (terminal.from K) (terminal.from _) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left⟩
