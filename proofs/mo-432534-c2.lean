import OMAStatements.S_mo_432534_c2
import Mathlib.Order.Basic

open OMA.S_mo_432534_c2

theorem OMA.solution : type_of% @OMA.S_mo_432534_c2.main := by
  intro I _ F res hid hcomp
  have ev : ∀ x, Function.Bijective (fun s : Sections res x => s.val x le_rfl) := by
    intro x
    constructor
    · intro s t h
      change s.val x le_rfl = t.val x le_rfl at h
      apply Subtype.ext
      funext i hi
      exact (s.property i x hi le_rfl).symm.trans
        ((congrArg (res i x hi) h).trans (t.property i x hi le_rfl))
    · intro t
      exact ⟨⟨fun i hi => res i x hi t, fun i j h g => hcomp i j x h g t⟩, hid x t⟩
  refine ⟨ev, ?_⟩
  intro r
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x
      constructor
      intro u v
      obtain ⟨s, rfl⟩ := (ev x).2 u
      obtain ⟨t, rfl⟩ := (ev x).2 v
      rw [(h x).1.elim s t]
    · obtain ⟨s⟩ := (h r).2.mpr le_rfl
      exact ⟨s.val r le_rfl⟩
    · rintro x ⟨t⟩
      obtain ⟨s, _⟩ := (ev x).2 t
      exact (h x).2.mp ⟨s⟩
  · rintro ⟨h, ⟨t⟩, top⟩ x
    refine ⟨⟨fun a b => (ev x).1 ((h x).elim _ _)⟩, ?_, ?_⟩
    · rintro ⟨s⟩
      exact top x ⟨s.val x le_rfl⟩
    · intro hx
      obtain ⟨s, _⟩ := (ev x).2 (res x r hx t)
      exact ⟨s⟩
