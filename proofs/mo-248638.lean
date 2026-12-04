import OMAStatements.S_mo_248638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro h m
    constructor
    · rintro ⟨t1, h1⟩ ⟨t2, h2⟩ he
      have he' : d t1 = d t2 := congrArg Subtype.val he
      obtain ⟨t, _, ht⟩ := h m (d t1) (by rw [comm, h1])
      have a1 := ht t1 ⟨h1, rfl⟩
      have a2 := ht t2 ⟨h2, he'.symm⟩
      exact Subtype.ext (a1.trans a2.symm)
    · rintro ⟨u, hu⟩
      obtain ⟨t, ⟨ht1, ht2⟩, _⟩ := h m u hu
      exact ⟨⟨t, ht1⟩, Subtype.ext ht2⟩
  · intro h m u hu
    obtain ⟨⟨t, ht⟩, he⟩ := (h m).2 ⟨u, hu⟩
    have he' : d t = u := congrArg Subtype.val he
    refine ⟨t, ⟨ht, he'⟩, ?_⟩
    rintro t' ⟨h1, h2⟩
    have := (h m).1 (a₁ := ⟨t', h1⟩) (a₂ := ⟨t, ht⟩) (Subtype.ext (h2.trans he'.symm))
    exact congrArg Subtype.val this
