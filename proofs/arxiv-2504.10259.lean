import OMAStatements.S_arxiv_2504_10259

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_10259.main := by
  intro p f s
  funext x
  simp only [OMA.S_arxiv_2504_10259.blur]
  rw [← MeasureTheory.integral_sub_right_eq_self (fun y => f (x - y) * p y) s]
  congr 1
  ext y
  have h : x - (y - s) = x - y + s := by abel
  rw [h]
