import OMAStatements.S_mo_115799
import Mathlib

namespace OMA_H_S
open CategoryTheory CategoryTheory.Limits OMA.S_mo_115799

lemma term_iff {C : Type*} [Category C] (A : C) :
    terminalTest A ↔ Nonempty (IsTerminal A) := by
  constructor
  · intro h
    choose f _ hu using h
    exact ⟨IsTerminal.ofUniqueHom (fun X => f X) (fun X m => hu X m trivial)⟩
  · rintro ⟨h⟩ X
    exact ⟨h.from X, trivial, fun y _ => h.hom_ext _ _⟩

lemma valid_iff {C : Type*} [Category C] {X : C} (c : ProductCandidate X) :
    validCandidate c ↔ (¬ Nonempty (IsTerminal c.1) ∧ ¬ Nonempty (IsTerminal c.2.1) ∧
        Nonempty (IsLimit (BinaryFan.mk c.2.2.1 c.2.2.2))) := by
  unfold validCandidate
  rw [term_iff, term_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h
    choose m hm hu using h
    refine ⟨BinaryFan.IsLimit.mk _ (fun {Z} a b => m Z a b) (fun a b => (hm _ a b).1)
      (fun a b => (hm _ a b).2) (fun a b g h1 h2 => hu _ a b g ⟨h1, h2⟩)⟩
  · rintro ⟨h⟩ Z a b
    obtain ⟨l, h1, h2⟩ := BinaryFan.IsLimit.lift' h a b
    refine ⟨l, ⟨h1, h2⟩, fun y hy => ?_⟩
    apply BinaryFan.IsLimit.hom_ext h
    · exact hy.1.trans h1.symm
    · exact hy.2.trans h2.symm

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_115799.main := by
  intro C _ _ _ _ X candidates hall good
  have hg : ∀ c : OMA.S_mo_115799.ProductCandidate X, OMA.S_mo_115799.validCandidate c ↔ good c :=
    fun c => OMA_H_S.valid_iff c
  unfold OMA.S_mo_115799.factorSearch
  constructor
  · intro c hc
    have := List.find?_some hc
    exact (hg c).1 (of_decide_eq_true this)
  · rw [List.find?_eq_none]
    constructor
    · rintro h ⟨c, hc⟩
      exact h c (hall c) (decide_eq_true ((hg c).2 hc))
    · intro h c _ hc
      exact h ⟨c, (hg c).1 (of_decide_eq_true hc)⟩
