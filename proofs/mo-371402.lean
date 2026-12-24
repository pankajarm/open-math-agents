import OMAStatements.S_mo_371402

theorem OMA.solution : type_of% @OMA.S_mo_371402.main := by
  intro A B C pull back l h j _ hb hj hh b hlb
  refine ⟨back b, ?_, ?_⟩
  · show pull (back b) = b
    rw [← hh b, ← hlb, hj b]
  · intro a (ha : pull a = b)
    rw [← ha, hb a]
