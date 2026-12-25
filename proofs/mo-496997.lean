import OMAStatements.S_mo_496997

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_496997.main := by
  intro C _ _ M _ ev unit h1 h2 h3 ⟨X, hX⟩ ⟨g, hg⟩
  apply hX
  have h0 : 𝟙 (ev (unit + g) X) = 0 := by rw [hg]; exact h2 X
  obtain ⟨i, p, h⟩ := h3 unit g X
  have hu : 𝟙 (ev unit X) = 0 := by
    rw [← h, ← Category.id_comp p, h0]; simp
  have e := h1 X
  rw [e] at hu
  exact hu
