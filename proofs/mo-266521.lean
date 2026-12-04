import OMAStatements.S_mo_266521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_266521.main := by
  intro G _
  refine ⟨fun a => ⟨⟨fun x y h => mul_left_cancel h, fun c => ⟨a⁻¹ * c, by group⟩⟩,
    ⟨fun x y h => mul_right_cancel h, fun c => ⟨c * a⁻¹, by group⟩⟩⟩, ?_⟩
  exact ⟨Equiv.inv G, Equiv.inv G, Equiv.inv G, fun a b => by simp⟩
