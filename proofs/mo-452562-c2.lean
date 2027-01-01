import OMAStatements.S_mo_452562_c2
import Mathlib

open FirstOrder Language Cardinal OMA.S_mo_452562_c2

theorem OMA.solution : type_of% @OMA.S_mo_452562_c2.main := by
  intro Sig Pi φ K H hH hK A instA hA κ h0 hPi hA'
  obtain ⟨inst, hexp, hHA⟩ := (hK A).mp hA
  let _ := inst
  have _ := hexp
  obtain ⟨s, hs⟩ := Cardinal.le_mk_iff_exists_set.mp hA'
  let T : Pi.Substructure A := Substructure.closure Pi s
  have hTle : #T ≤ κ := by
    have h := Substructure.lift_card_closure_le (L := Pi) (s := s)
    simp only [Cardinal.lift_id] at h
    have hf : #(Σ i, Pi.Functions i) ≤ κ := by
      refine le_trans ?_ hPi
      unfold Language.card Language.Symbols
      rw [Cardinal.mk_sum]
      simp only [Cardinal.lift_id]
      exact le_self_add
    refine h.trans (max_le h0 ?_)
    rw [hs]
    exact (add_le_add_right hf κ).trans (by rw [Cardinal.add_eq_self h0])
  have hTge : κ ≤ #T := by
    rw [← hs]
    exact Cardinal.mk_le_mk_of_subset (Substructure.subset_closure (L := Pi) (s := s))
  refine ⟨φ.substructureReduct T, le_antisymm hTle hTge, ?_⟩
  rw [hK]
  refine ⟨(inferInstance : Pi.Structure T), ?_, hH A T hHA⟩
  let iT : Pi.Structure (φ.substructureReduct T) := (inferInstance : Pi.Structure T)
  exact
    { map_onFunction := fun {n} f x => Subtype.ext (LHom.map_onFunction φ f (fun i => (x i : A)))
      map_onRelation := fun {n} R x => LHom.map_onRelation φ R (fun i => (x i : A)) }
