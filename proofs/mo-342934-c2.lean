import OMAStatements.S_mo_342934_c2
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_342934_c2

theorem OMA.solution : type_of% @OMA.S_mo_342934_c2.main := by
  intro I Y J _ A _ j q hj hk
  have bound : ∀ y : Y, ∃ f : {z : Y // ∀ i, q i (j z) = q i (j y)} → kernel q,
      Function.Injective f := by
    intro y
    let f : {z : Y // ∀ i, q i (j z) = q i (j y)} → kernel q :=
      fun z => ⟨j z.1 - j y, fun i => by rw [map_sub, z.2 i, sub_self]⟩
    refine ⟨f, ?_⟩
    intro z w h
    have he : j z.1 - j y = j w.1 - j y := congrArg Subtype.val h
    exact Subtype.ext (hj ((sub_left_inj.mp he)))
  refine ⟨bound, ?_⟩
  intro T _ u hu
  by_contra h
  obtain ⟨s⟩ := (inferInstance : Nonempty T)
  obtain ⟨f, hf⟩ := bound (u s)
  have he : ∀ t : T, ∀ i, q i (j (u t)) = q i (j (u s)) := by
    intro t i
    by_contra hn
    exact h ⟨i,t,s,hn⟩
  let g := fun t => f ⟨u t, he t⟩
  have hg : Function.Injective g := by
    intro t r heq
    exact hu (congrArg Subtype.val (hf heq))
  exact (not_infinite_iff_finite.mpr (Finite.of_injective g hg)) inferInstance
