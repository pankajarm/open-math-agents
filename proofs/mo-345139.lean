import OMAStatements.S_mo_345139

theorem OMA.solution : type_of% @OMA.S_mo_345139.main := by
  intro X Y Z W _ _ _ _ hXY hZW
  obtain ⟨f, L1, C1, hL1, hC1, hf, hfs⟩ := hXY
  obtain ⟨g, L2, C2, hL2, hC2, hg, hgs⟩ := hZW
  refine ⟨Prod.map f g, max L1 L2, max C1 C2, le_max_of_le_left hL1, le_max_of_le_left hC1, ?_, ?_⟩
  · intro p q
    simp only [Prod.dist_eq, Prod.map_fst, Prod.map_snd]
    have hx := hf p.1 q.1
    have hz := hg p.2 q.2
    have dx0 : 0 ≤ dist p.1 q.1 := dist_nonneg
    have dz0 : 0 ≤ dist p.2 q.2 := dist_nonneg
    have hLx : dist p.1 q.1 / max L1 L2 ≤ dist p.1 q.1 / L1 :=
      div_le_div_of_nonneg_left dx0 (by linarith) (le_max_left _ _)
    have hLz : dist p.2 q.2 / max L1 L2 ≤ dist p.2 q.2 / L2 :=
      div_le_div_of_nonneg_left dz0 (by linarith) (le_max_right _ _)
    have hC1' : C1 ≤ max C1 C2 := le_max_left _ _
    have hC2' : C2 ≤ max C1 C2 := le_max_right _ _
    have hL1' : L1 ≤ max L1 L2 := le_max_left _ _
    have hL2' : L2 ≤ max L1 L2 := le_max_right _ _
    constructor
    · rcases le_total (dist p.1 q.1) (dist p.2 q.2) with h | h
      · rw [max_eq_right h]
        exact le_max_of_le_right (by linarith [hz.1])
      · rw [max_eq_left h]
        exact le_max_of_le_left (by linarith [hx.1])
    · have m1 : L1 * dist p.1 q.1 ≤ max L1 L2 * max (dist p.1 q.1) (dist p.2 q.2) :=
        mul_le_mul hL1' (le_max_left _ _) dx0 (by linarith)
      have m2 : L2 * dist p.2 q.2 ≤ max L1 L2 * max (dist p.1 q.1) (dist p.2 q.2) :=
        mul_le_mul hL2' (le_max_right _ _) dz0 (by linarith)
      exact max_le (by linarith [hx.2]) (by linarith [hz.2])
  · rintro ⟨y, w⟩
    obtain ⟨x, hx⟩ := hfs y
    obtain ⟨z, hz⟩ := hgs w
    refine ⟨(x, z), ?_⟩
    simp only [Prod.dist_eq, Prod.map_fst, Prod.map_snd]
    exact max_le (le_trans hx (le_max_left _ _)) (le_trans hz (le_max_right _ _))
