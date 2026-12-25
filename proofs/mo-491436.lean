import OMAStatements.S_mo_491436

theorem OMA.solution : type_of% @OMA.S_mo_491436.main := by
  intro A _ d hd
  refine ⟨?_, ?_, ?_⟩
  · intro x
    funext n
    rcases n with _ | n
    · rfl
    · rcases n with _ | m
      · show d 0 = 0
        exact map_zero d
      · show d (d (x m)) = 0
        exact hd _
  · intro x
    constructor
    · intro h n
      have := congrFun h (n+1)
      exact this
    · intro h
      funext n
      rcases n with _ | n
      · rfl
      · exact h n
  · intro x y
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨?_, fun n => ⟨z n, ?_⟩⟩
      · have := congrFun hz 0
        simp only [Pi.sub_apply] at this
        exact sub_eq_zero.mp this
      · have := congrFun hz (n+1)
        exact this
    · rintro ⟨h0, h⟩
      classical
      choose a ha using h
      refine ⟨a, ?_⟩
      funext n
      rcases n with _ | n
      · show x 0 - y 0 = 0
        rw [h0, sub_self]
      · exact ha n
