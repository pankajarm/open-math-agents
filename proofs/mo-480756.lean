import OMAStatements.S_mo_480756
import Mathlib

namespace OMA.P480756

open CategoryTheory Limits

universe u v

theorem part1 {C : Type u} [Category.{v} C] {A B D E : C}
    (p : A ⟶ B) (q : A ⟶ D) (f : B ⟶ E) (g : D ⟶ E) (w : CommSq p q f g) :
    IsPullback p q f g ↔
      ∀ (T : C) (b : T ⟶ D), Function.Bijective (OMA.S_mo_480756.fiberMap w b) := by
  constructor
  · intro h T b
    constructor
    · rintro ⟨a1, h1⟩ ⟨a2, h2⟩ e
      simp only [OMA.S_mo_480756.fiberMap, Subtype.mk.injEq] at e
      exact Subtype.ext (h.hom_ext e (h1.trans h2.symm))
    · rintro ⟨c, hc⟩
      exact ⟨⟨h.lift c b hc, h.lift_snd _ _ _⟩, Subtype.ext (h.lift_fst _ _ _)⟩
  · intro H
    have key : ∀ s : PullbackCone f g, ∃ a : {a : s.pt ⟶ A // a ≫ q = s.snd},
        a.1 ≫ p = s.fst := fun s => by
      obtain ⟨a, ha⟩ := (H s.pt s.snd).2 ⟨s.fst, s.condition⟩
      exact ⟨a, congrArg Subtype.val ha⟩
    refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk w.w
      (fun s => (key s).choose.1) (fun s => (key s).choose_spec)
      (fun s => (key s).choose.2) ?_)
    intro s m h1 h2
    have := (H s.pt s.snd).1 (a₁ := ⟨m, h2⟩) (a₂ := (key s).choose) (by
      apply Subtype.ext
      simp only [OMA.S_mo_480756.fiberMap]
      rw [h1, (key s).choose_spec])
    exact congrArg Subtype.val this

end OMA.P480756

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_480756.main := by
  refine ⟨fun C _ A B D E p q f g w => OMA.P480756.part1 p q f g w, ?_⟩
  have hw : CommSq OMA.S_mo_480756.refineTopology OMA.S_mo_480756.refineTopology
      (𝟙 OMA.S_mo_480756.indiscreteBool) (𝟙 OMA.S_mo_480756.indiscreteBool) := ⟨rfl⟩
  refine ⟨hw, ?_, ?_⟩
  · intro b
    constructor
    · rintro ⟨a1, h1⟩ ⟨a2, h2⟩ _
      apply Subtype.ext
      ext x
      have := ConcreteCategory.congr_hom (h1.trans h2.symm) x
      exact this
    · rintro ⟨c, hc⟩
      refine ⟨⟨TopCat.ofHom ⟨fun x => (c x : Bool), continuous_of_discreteTopology⟩, ?_⟩, ?_⟩
      · simp only [Category.comp_id] at hc
        rw [← hc]
        rfl
      · rfl
  · intro h
    have hl := h.lift_fst (𝟙 _) (𝟙 _) rfl
    set l := h.lift (𝟙 OMA.S_mo_480756.indiscreteBool) (𝟙 _) rfl
    have hid : ∀ x, (l x : Bool) = x := fun x => ConcreteCategory.congr_hom hl x
    have hc : Continuous (fun x : OMA.S_mo_480756.indiscreteBool => (l x : OMA.S_mo_480756.discreteBool)) :=
      l.hom.continuous
    have ho : IsOpen ((fun x : OMA.S_mo_480756.indiscreteBool => (l x : OMA.S_mo_480756.discreteBool)) ⁻¹'
        ({true} : Set Bool)) := hc.isOpen_preimage _ (by trivial)
    have hp : ((fun x : OMA.S_mo_480756.indiscreteBool => (l x : OMA.S_mo_480756.discreteBool)) ⁻¹'
        ({true} : Set Bool)) = ({true} : Set Bool) := by
      ext x; simp only [hid]; exact Iff.rfl
    rw [hp] at ho
    rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h0
    · have : true ∈ ({true} : Set Bool) := rfl
      rw [h0] at this; exact this
    · have : false ∈ ({true} : Set Bool) := by rw [h0]; trivial
      simp at this
