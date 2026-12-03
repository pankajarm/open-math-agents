import OMAStatements.S_mo_486023
import Mathlib

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_486023.main := by
  intro T _
  have epi_iff : ∀ {A B : Monad.Algebra T} (f : A ⟶ B),
      Epi f ↔ pushout.inl f f = pushout.inr f f := by
    intro A B f
    constructor
    · intro _; exact inl_eq_inr_of_epi_eq f
    · intro h
      constructor
      intro Z g k hgk
      have h1 := pushout.inl_desc g k hgk
      have h2 := pushout.inr_desc g k hgk
      rw [← h1, h, h2]
  have mono_iff : ∀ {A B : Monad.Algebra T} (f : A ⟶ B), Mono f ↔ Function.Injective f.f := by
    intro A B f
    rw [← mono_iff_injective]
    constructor
    · intro _; exact (inferInstance : Mono (T.forget.map f))
    · intro h; exact T.forget.mono_of_mono_map h
  have iso_iff : ∀ {A B : Monad.Algebra T} (f : A ⟶ B), IsIso f ↔ Function.Bijective f.f := by
    intro A B f
    rw [← isIso_iff_bijective]
    constructor
    · intro _; exact Functor.map_isIso T.forget f
    · intro h
      have : IsIso (T.forget.map f) := h
      exact isIso_of_reflects_iso f T.forget
  have hom_eq : ∀ {A B : Monad.Algebra T} (g h : A ⟶ B), g = h ↔ g.f = h.f := by
    intro A B g h
    constructor
    · rintro rfl; rfl
    · intro e; exact Monad.Algebra.Hom.ext e
  constructor
  · intro hb A B f hinj hns
    by_contra hcon
    have hcon' : ∀ b, (pushout.inl f f).f b = (pushout.inr f f).f b := by
      intro b; by_contra hb; exact hcon ⟨b, hb⟩
    have he : Epi f := (epi_iff f).2 ((hom_eq _ _).2 (by ext b; exact hcon' b))
    have hm : Mono f := (mono_iff f).2 hinj
    have hi : IsIso f := isIso_of_mono_of_epi f
    exact hns ((iso_iff f).1 hi).2
  · intro H
    constructor
    intro A B f hm he
    rw [iso_iff]
    have hinj := (mono_iff f).1 hm
    refine ⟨hinj, ?_⟩
    by_contra hns
    obtain ⟨b, hb⟩ := H f hinj hns
    have e := (hom_eq _ _).1 ((epi_iff f).1 he)
    exact hb (by rw [e])
