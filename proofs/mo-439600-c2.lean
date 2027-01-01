import OMAStatements.S_mo_439600_c2
import Mathlib

namespace W3fMo439600

open Matrix

theorem sl_le_commutator {F : Type} [Field F] {a : F} (ha : a ≠ 0) (hasq : a ^ 2 ≠ 1) :
    Subgroup.map (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) F →* GL (Fin 2) F) ⊤ ≤
      commutator (GL (Fin 2) F) := by
  have hSL : commutator (SpecialLinearGroup (Fin 2) F) = ⊤ := Matrix.SL2.commutator_eq_top ha hasq
  calc Subgroup.map SpecialLinearGroup.toGL ⊤
      = Subgroup.map SpecialLinearGroup.toGL (commutator (SpecialLinearGroup (Fin 2) F)) := by
        rw [hSL]
    _ = ⁅Subgroup.map (SpecialLinearGroup.toGL) ⊤, Subgroup.map (SpecialLinearGroup.toGL) ⊤⁆ :=
        Subgroup.map_commutator ⊤ ⊤ _
    _ ≤ ⁅(⊤ : Subgroup (GL (Fin 2) F)), ⊤⁆ := Subgroup.commutator_mono le_top le_top
    _ = commutator (GL (Fin 2) F) := rfl

theorem ker_le_sl {F : Type} [Field F] :
    (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ).ker ≤
      Subgroup.map (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) F →* GL (Fin 2) F) ⊤ := by
  intro g hg
  have hgr : g ∈ Set.range (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) F → GL (Fin 2) F) := by
    rw [SpecialLinearGroup.range_toGL]
    simpa [Set.mem_preimage] using MonoidHom.mem_ker.mp hg
  obtain ⟨S, hS⟩ := hgr
  exact ⟨S, Subgroup.mem_top S, hS⟩

end W3fMo439600

open W3fMo439600 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_439600_c2.main := by
  intro F _ a ha hasq
  have hSL : commutator (SpecialLinearGroup (Fin 2) F) = ⊤ := Matrix.SL2.commutator_eq_top ha hasq
  have h1 : commutator (GL (Fin 2) F) ≤ (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ).ker :=
    Abelianization.commutator_subset_ker _
  have h2 := sl_le_commutator (F := F) ha hasq
  have h3 := ker_le_sl (F := F)
  refine ⟨hSL, le_antisymm h1 (h3.trans h2), le_antisymm (h1.trans h3) h2⟩
