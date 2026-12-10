import OMAStatements.S_mo_200822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_200822.main := by
  intro m n q hn d h
  have key : (PMF.uniformOfFinset (OMA.S_mo_200822.colorings m n q) hn).toOuterMeasure
      {c | OMA.S_mo_200822.agrees d h c} =
      ((OMA.S_mo_200822.colorings m n q).filter (OMA.S_mo_200822.agrees d h)).card /
        ((OMA.S_mo_200822.colorings m n q).card : ENNReal) := by
    rw [PMF.toOuterMeasure_uniformOfFinset_apply]
    congr 3
    ext c
    simp only [Finset.mem_filter, Set.mem_ofPred_eq]
  refine ⟨key, ?_⟩
  rw [key]
  have hc : ((OMA.S_mo_200822.colorings m n q).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_pos_iff]
  simp only [ne_eq, hc, not_false_eq_true, and_true, Nat.cast_eq_zero, Finset.card_eq_zero]
  rw [← ne_eq, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨c, hc⟩
    rw [Finset.mem_filter] at hc
    exact ⟨c, (Finset.mem_filter.mp hc.1).2, hc.2⟩
  · rintro ⟨c, h1, h2⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, h2⟩⟩

