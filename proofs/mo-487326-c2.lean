import OMAStatements.S_mo_487326_c2
import Mathlib.Topology.Continuous

open OMA.S_mo_487326_c2

theorem OMA.solution : type_of% @OMA.S_mo_487326_c2.main := by
  classical
  intro X I tx ti a b hab hopen h x N hN
  obtain ⟨V, ho, hx, sub⟩ := hN
  obtain ⟨U, hu, hxu, minimal⟩ := h x
  let H : I × U → X := fun z => if z.1 = b then x else z.2.val
  refine ⟨U, hu, hxu, (minimal V ho hx).trans sub, H, ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp [H]
    split
    · exact hxu
    · exact z.2.property
  · intro u
    simp [H, hab]
  · intro t u e
    simp [H, e]
  · intro top hfst hsnd
    apply continuous_def.mpr
    intro W hw
    by_cases e : x ∈ W
    · have he : H ⁻¹' W = Set.univ := by
        apply Set.eq_univ_of_forall
        intro z
        exact minimal W hw e (by
          change H z ∈ U
          dsimp [H]
          split
          · exact hxu
          · exact z.2.property)
      rw [he]
      exact isOpen_univ
    · have he : H ⁻¹' W = (fun z : I × U => z.1) ⁻¹' {t | t ≠ b} ∩
          (fun z : I × U => z.2.val) ⁻¹' W := by
        ext z
        by_cases ht : z.1 = b <;> simp [H, ht, e]
      rw [he]
      exact (hopen.preimage hfst).inter (hw.preimage hsnd)
