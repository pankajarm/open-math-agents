import OMAStatements.S_mo_381258_c2
import Mathlib

namespace Ceiling
open OMA.S_mo_381258_c2

/-- Cantor's diagonal argument inside a structure. -/
lemma diagonal {M : Type} {E : M → M → Prop} {A P F : M} (hP : IsPower E P A)
    (hF : IsBijection E F A P) :
    ¬ ∃ D, ∀ x, E x D ↔ E x A ∧ ∃ y, E y P ∧ Maps E F x y ∧ ¬ E x y := by
  rintro ⟨D, hD⟩
  have hDP : E D P := (hP D).mpr fun w hw => ((hD w).mp hw).1
  obtain ⟨x, ⟨hxA, hxD⟩, -⟩ := hF.2 D hDP
  have hnot : ¬ E x D := by
    intro h
    obtain ⟨-, y, hyP, hxy, hn⟩ := (hD x).mp h
    have : y = D := (hF.1 x hxA).unique ⟨hyP, hxy⟩ ⟨hDP, hxD⟩
    exact hn (this ▸ h)
  exact hnot ((hD x).mpr ⟨hxA, D, hDP, hxD, hnot⟩)

/-- Removing finitely many elements from a set leaves a set. -/
lemma remove_finite {M : Type} {E : M → M → Prop} (hp : Pairing E) (hc : RelativeComplements E)
    (A : M) {T : Set M} (hT : T.Finite) : ∃ C, ∀ x, E x C ↔ E x A ∧ x ∉ T := by
  induction T, hT using Set.Finite.induction_on with
  | empty => exact ⟨A, by simp⟩
  | @insert a T _ _ ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨s, hs⟩ := hp a a
    obtain ⟨C', hC'⟩ := hc C s
    refine ⟨C', fun x => ?_⟩
    rw [hC', hC, hs, Set.mem_insert_iff]
    tauto

lemma infinite {M : Type} {E : M → M → Prop} {A P F : M} (hP : IsPower E P A)
    (hF : IsBijection E F A P) (hp : Pairing E) (hc : RelativeComplements E) :
    {x | E x A}.Infinite := by
  intro hfin
  apply diagonal hP hF
  obtain ⟨C, hC⟩ := remove_finite hp hc A
    (hfin.subset (t := {x | E x A ∧ ¬ ∃ y, E y P ∧ Maps E F x y ∧ ¬ E x y}) fun x hx => hx.1)
  refine ⟨C, fun x => ?_⟩
  rw [hC, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by_contra fun h => h2 ⟨h1, h⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => h.2 h2⟩

/-- In the one-point structure with a total relation every pair is the point itself. -/
lemma unit_pair (c a b : Unit) : IsPair (fun _ _ : Unit => True) c a b := fun _ => by simp

lemma unit_maps (F a b : Unit) : Maps (fun _ _ : Unit => True) F a b :=
  ⟨(), trivial, (), (), unit_pair _ _ _, unit_pair _ _ _, unit_pair _ _ _⟩

lemma one_point : ∃ E : Unit → Unit → Prop, Extensionality E ∧ Pairing E ∧ SetUnion E ∧ Power E ∧
      Composition E ∧ IntersectionRelations E ∧
      (∃ A P F, IsPower E P A ∧ IsBijection E F A P) ∧ ¬ RelativeComplements E := by
  refine ⟨fun _ _ => True, fun _ _ _ => rfl, fun a b => ⟨(), unit_pair _ _ _⟩,
    fun _ => ⟨(), fun _ => ⟨fun _ => ⟨(), trivial, trivial⟩, fun _ => trivial⟩⟩,
    fun _ => ⟨(), fun _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro Q S
    exact ⟨(), fun c => ⟨fun _ => ⟨(), (), (), unit_pair _ _ _, ⟨(), unit_pair _ _ _, trivial⟩,
      ⟨(), unit_pair _ _ _, trivial⟩⟩, fun _ => trivial⟩⟩
  · intro X
    exact ⟨(), fun c => ⟨fun _ => ⟨(), (), unit_pair _ _ _, trivial, trivial, (), trivial, trivial⟩,
      fun _ => trivial⟩⟩
  · refine ⟨(), (), (), fun _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩, ?_, ?_⟩
    · exact fun x _ => ⟨(), ⟨trivial, unit_maps _ _ _⟩, fun _ _ => rfl⟩
    · exact fun x _ => ⟨(), ⟨trivial, unit_maps _ _ _⟩, fun _ _ => rfl⟩
  · intro h
    obtain ⟨C, hC⟩ := h () ()
    exact ((hC ()).mp trivial).2 trivial

end Ceiling

theorem OMA.solution : type_of% @OMA.S_mo_381258_c2.main :=
  ⟨fun _ _ _ _ _ hP hF => ⟨Ceiling.diagonal hP hF, Ceiling.infinite hP hF⟩, Ceiling.one_point⟩
