import OMAStatements.S_mo_501430
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501430.main := by
  intro A B C D i r j s f g hr hs h1 h2 hg
  constructor
  · intro a a' h
    have : g (i a) = g (i a') := by rw [h1, h1, h]
    have := congrArg r (hg.1 this)
    rwa [hr, hr] at this
  · intro c
    obtain ⟨b, hb⟩ := hg.2 (j c)
    exact ⟨r b, by rw [h2, hb, hs]⟩
