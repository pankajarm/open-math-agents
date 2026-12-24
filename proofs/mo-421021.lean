import OMAStatements.S_mo_421021

theorem OMA.solution : type_of% @OMA.S_mo_421021.main := by
  intro M N _ _ f g
  constructor
  · rintro ⟨h1, h2, h3, hm⟩
    refine ⟨⟨⟨f, h1⟩, fun x y => by show f (x*y) = f x * f y; rw [hm, h2, h3]⟩, ⟨fun x => rfl, fun x y => ?_⟩, ?_⟩
    · exact Prod.ext (h2 x y) (h3 x y)
    · rintro h' ⟨hf, _⟩
      ext x
      exact (hf x).symm
  · rintro ⟨h, ⟨hf, hg⟩, _⟩
    refine ⟨by rw [hf, map_one], fun x y => by rw [hg, hf], fun x y => by rw [hg, hf], fun x y => ?_⟩
    rw [hg, hf, map_mul]
