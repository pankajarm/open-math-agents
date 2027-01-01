import OMAStatements.S_mo_136258_c2
import Mathlib

namespace MO136258C2

theorem inj_of_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Subsingleton A] (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) : Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hb' : b ∈ g.ker := hb
  rw [← h] at hb'
  obtain ⟨a, rfl⟩ := hb'
  rw [Subsingleton.elim a 0, map_zero]

theorem surj_of_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Subsingleton C] (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) : Function.Surjective f := by
  intro b
  have hb : b ∈ g.ker := by
    show g b = 0
    exact Subsingleton.elim _ _
  rw [← h] at hb
  exact hb

end MO136258C2

theorem OMA.solution : type_of% @OMA.S_mo_136258_c2.main := by
  intro D E _ _ i j k hex
  refine ⟨?_, ?_⟩
  · intro s hE t
    refine ⟨?_, ?_⟩
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' - 1 := ⟨t + 1, by ring⟩
      have := hE t'
      exact MO136258C2.inj_of_exact (k s t') (i s (t' - 1)) (hex s t').2.2
    · have := hE t
      exact MO136258C2.surj_of_exact (i s t) (j s t) (hex s t).1
  · intro hD hE' t
    obtain ⟨t', rfl⟩ : ∃ t', t = t' - 1 := ⟨t + 1, by ring⟩
    have h := (hex (-1) t').2.2
    have := hE' t'
    have := hD (t' - 1)
    have hinj := MO136258C2.inj_of_exact (k (-1) t') (i (-1) (t' - 1)) h
    constructor
    intro a b
    apply hinj
    exact Subsingleton.elim _ _
