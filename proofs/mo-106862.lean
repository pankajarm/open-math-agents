import OMAStatements.S_mo_106862
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_106862

/-- The rectangle `[2,3] x [0,1]` as integer polynomial inequalities. -/
def cexP : List (List (ℤ × ℕ × ℕ)) :=
  [[(1, 1, 0), (-2, 0, 0)], [(3, 0, 0), (-1, 1, 0)], [(1, 0, 1)], [(1, 0, 0), (-1, 0, 1)]]

theorem cexP_set : semialgSet cexP = Set.Icc (2 : ℝ) 3 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [semialgSet, cexP, evalPoly2, Set.mem_ofPred_eq, List.mem_cons, List.mem_nil_iff,
    forall_eq_or_imp, forall_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Set.mem_prod, Set.mem_Icc, or_false]
  push_cast
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [pow_zero, pow_one] at h1 h2 h3 h4
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    simp only [pow_zero, pow_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem cexP_vol : MeasureTheory.volume (semialgSet cexP) = 1 := by
  rw [cexP_set, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  norm_num

theorem cexP_cover : truncatedGridCover (semialgSet cexP) 1 = ∅ := by
  rw [cexP_set]
  unfold truncatedGridCover
  ext z
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro i hi j hj hne _
  obtain ⟨w, ⟨⟨hw1, -⟩, -⟩, ⟨-, hw2⟩, -⟩ := hne
  simp only [Finset.mem_Ico] at hi
  push_cast at hi hw2
  have : (i : ℝ) + 1 ≤ 1 := by
    have : i + 1 ≤ 1 := by omega
    exact_mod_cast this
  simp at hw2
  linarith

end OMA.S_mo_106862

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106862.main) := by
  intro h
  have := h OMA.S_mo_106862.cexP (by rw [OMA.S_mo_106862.cexP_vol]; exact ENNReal.one_lt_top)
    1 le_rfl
  rw [OMA.S_mo_106862.cexP_vol, OMA.S_mo_106862.cexP_cover] at this
  simp at this
