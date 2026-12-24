import OMAStatements.S_mo_358010

theorem OMA.solution : type_of% @OMA.S_mo_358010.main := by
  intro M V _ v hv P
  classical
  have hs : ∀ m m' : M, m' ≠ m → ∃ a, v m a ≠ v m' a := fun m m' h => by
    by_contra hc
    push Not at hc
    exact h (hv (funext hc)).symm
  choose s hs using hs
  let c : M → Finset (V × Bool) := fun m =>
    (Finset.univ : Finset {m' // m' ≠ m}).image (fun m' => (s m m'.1 m'.2, v m (s m m'.1 m'.2)))
  refine ⟨(Finset.univ.filter P).image c, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · intro cl hcl
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hcl
    exact Finset.card_image_le.trans (by rw [Finset.card_univ]; exact Fintype.card_subtype_le _)
  · intro x
    constructor
    · intro hx
      refine ⟨c x, Finset.mem_image.2 ⟨x, by simpa using hx, rfl⟩, ?_⟩
      intro l hl
      obtain ⟨m', -, rfl⟩ := Finset.mem_image.1 hl
      rfl
    · rintro ⟨cl, hcl, hsat⟩
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hcl
      have hPm : P m := (Finset.mem_filter.1 hm).2
      by_cases hxm : x = m
      · exact hxm ▸ hPm
      · exfalso
        have := hsat _ (Finset.mem_image.2 ⟨⟨x, hxm⟩, Finset.mem_univ _, rfl⟩)
        exact hs m x hxm this.symm
