import OMAStatements.S_mo_435291
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435291.main := by
  intro U _ V hV
  have key : ∀ n (x : Multiplicative ℤ × U), x ∈ ((QuotientGroup.mk' (V n)).comp (MonoidHom.snd (Multiplicative ℤ) U)).ker ↔ x.2 ∈ V n := by
    intro n x
    exact QuotientGroup.eq_one_iff x.2
  refine ⟨fun n => (QuotientGroup.mk' (V n)).comp (MonoidHom.snd _ _), ?_, ?_, key⟩
  · intro n y
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (V n) y
    exact ⟨(1, u), rfl⟩
  · intro a b h x hx
    exact (key a x).2 (hV h ((key b x).1 hx))
