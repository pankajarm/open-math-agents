import OMAStatements.S_mo_277755
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_277755.main := by
  intro X Y S R f g
  refine ⟨{ toFun := fun h s x y => h ⟨(x.1, y.1), x.2.trans y.2.symm⟩,
            invFun := fun k p => k (f p.1.1) ⟨p.1.1, rfl⟩ ⟨p.1.2, p.2.symm⟩,
            left_inv := fun h => rfl,
            right_inv := ?_ }⟩
  intro k
  funext s x y
  obtain ⟨x, rfl⟩ := x
  rfl
