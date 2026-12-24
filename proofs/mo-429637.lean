import OMAStatements.S_mo_429637

theorem OMA.solution : type_of% @OMA.S_mo_429637.main := by
  intro b
  refine ⟨by decide, by decide, fun g => ?_⟩
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ i : ZMod 4, ∑ j : ZMod 4, g (1+i) 1 j = ∑ i : ZMod 4, ∑ j : ZMod 4, g i 1 j :=
    Equiv.sum_comp (Equiv.addLeft 1) (fun i => ∑ j : ZMod 4, g i 1 j)
  have h2 : ∑ i : ZMod 4, ∑ j : ZMod 4, g 1 (i+1) j = ∑ i : ZMod 4, ∑ j : ZMod 4, g 1 i j :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i => ∑ j : ZMod 4, g 1 i j)
  have h3 : ∑ i : ZMod 4, ∑ j : ZMod 4, g 1 i (1+j) = ∑ i : ZMod 4, ∑ j : ZMod 4, g 1 i j :=
    Finset.sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addLeft 1) (g 1 i)
  have h4 : ∑ i : ZMod 4, ∑ _j : ZMod 4, g 1 i 1 = 0 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card]
    refine Finset.sum_eq_zero fun i _ => ?_
    generalize g 1 i 1 = a
    revert a; decide
  rw [h1, h2, h3, h4]
  generalize ∑ i : ZMod 4, ∑ j : ZMod 4, g i 1 j = a
  generalize ∑ i : ZMod 4, ∑ j : ZMod 4, g 1 i j = a'
  revert a a'; decide
