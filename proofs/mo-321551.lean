import OMAStatements.S_mo_321551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ hrk x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le le_sup_left (le_trans inf_le_left le_sup_right))
      (sup_le hxz inf_le_right)
  have h1 : x ⊓ (y ⊓ z) = x ⊓ y := by
    apply le_antisymm
    · exact le_inf inf_le_left (le_trans inf_le_right inf_le_left)
    · exact le_inf inf_le_left (le_inf inf_le_right (le_trans inf_le_left hxz))
  have h2 : (x ⊔ y) ⊔ z = y ⊔ z := by
    apply le_antisymm
    · exact sup_le (sup_le (le_trans hxz le_sup_right) le_sup_left) le_sup_right
    · exact sup_le (le_trans le_sup_right le_sup_left) le_sup_right
  have e1 := hrk x (y ⊓ z)
  have e2 := hrk (x ⊔ y) z
  have e3 := hrk y z
  have e4 := hrk x y
  rw [h1] at e1
  rw [h2] at e2
  have hEq : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by linarith
  rcases hle.lt_or_eq with h | h
  · exact absurd hEq (ne_of_lt (hρ h))
  · exact h
