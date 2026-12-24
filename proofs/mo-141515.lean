import OMAStatements.S_mo_141515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141515.main := by
  intro G X _ _ _ x
  refine ⟨⟨⟨fun p => p.val.2, fun g => ⟨(g⁻¹ • x, g), smul_inv_smul g x⟩, ?_, fun g => rfl⟩⟩, ⟨(x, 1), one_smul G x⟩⟩
  rintro ⟨⟨y, g⟩, h⟩
  apply Subtype.ext
  change (g⁻¹ • x, g) = (y, g)
  rw [← h, inv_smul_smul]
