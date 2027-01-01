import OMAStatements.S_mse_2728171_c2
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.GroupTheory.GroupAction.Defs

open OMA.S_mse_2728171_c2

theorem OMA.solution : type_of% @OMA.S_mse_2728171_c2.main := by
  intro R _ _ _ m t ht hm I arr cov img arrows covers opens G A _ _ trans
  rintro ⟨f,inj⟩
  let fromOpen (X : Set (PrimeSpectrum R)) : Truth arr cov :=
    ⟨fun U => img U ⊆ X, by
      constructor
      · exact fun U V h hh x hx => hh (arrows U V h hx)
      intro U J h
      constructor
      · intro hs V hv x hx
        exact hs ((covers U J h x).2 ⟨V,hv,hx⟩)
      · intro hs x hx
        obtain ⟨V,hv,hx'⟩ := (covers U J h x).1 hx
        exact hs V hv hx'⟩
  let D : Set (PrimeSpectrum R) := {x | t ∉ x.asIdeal}
  let generic : PrimeSpectrum R := ⟨⊥,inferInstance⟩
  obtain ⟨U,hU⟩ := opens t
  obtain ⟨V,hV⟩ := opens 1
  have gu : generic ∈ img U := (hU _).2 (by
    change t ∉ (⊥ : Ideal R)
    simpa using ht)
  have mv : m ∈ img V := (hV _).2 m.isPrime.one_notMem
  have e₁ : fromOpen D ≠ fromOpen ∅ := by
    intro h
    have hd : (fromOpen D).val U := fun x hx => (hU x).1 hx
    rw [h] at hd
    exact hd gu
  have e₂ : fromOpen Set.univ ≠ fromOpen D := by
    intro h
    have hu : (fromOpen Set.univ).val V := Set.subset_univ _
    rw [h] at hu
    exact hu mv hm
  have e₃ : fromOpen Set.univ ≠ fromOpen ∅ := by
    intro h
    have hu : (fromOpen Set.univ).val U := Set.subset_univ _
    rw [h] at hu
    exact hu gu
  have dich (s : Truth arr cov) : (f s).val = ∅ ∨ (f s).val = Set.univ := by
    by_cases h : ∃ a, a ∈ (f s).val
    · obtain ⟨a,ha⟩ := h
      right
      apply Set.eq_univ_of_forall
      intro b
      obtain ⟨g,rfl⟩ := trans a b
      exact (f s).property g a ha
    left
    exact Set.eq_empty_iff_forall_notMem.mpr (fun a ha => h ⟨a,ha⟩)
  have v₁ := fun h => e₁ (inj (Subtype.ext h))
  have v₂ := fun h => e₂ (inj (Subtype.ext h))
  have v₃ := fun h => e₃ (inj (Subtype.ext h))
  rcases dich (fromOpen D) with a|a <;>
    rcases dich (fromOpen ∅) with b|b <;>
    rcases dich (fromOpen Set.univ) with c|c <;> grind
