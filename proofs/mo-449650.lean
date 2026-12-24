import OMAStatements.S_mo_449650

theorem OMA.solution : type_of% @OMA.S_mo_449650.main := by
  intro X strips hits
  have key : ∀ x y, (strips x y).card =
      ((strips x y).filter (fun i => hits i = true)).card +
      ((strips x y).filter (fun i => ¬ hits i = true)).card := fun x y =>
    (Finset.card_filter_add_card_filter_not _).symm
  constructor
  · intro h x y
    have h1 := h x y
    have h2 := key x y
    omega
  · intro h x y
    have h1 := h x y
    have h2 := key x y
    omega
