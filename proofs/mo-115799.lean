import OMAStatements.S_mo_115799
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_115799.Aux

open CategoryTheory CategoryTheory.Limits

theorem term_iff {C : Type*} [Category C] (A : C) : terminalTest A ↔ Nonempty (IsTerminal A) := by
  constructor
  · intro h
    exact ⟨IsTerminal.ofUniqueHom (fun X => (h X).choose) (fun X f => (h X).choose_spec.2 f trivial)⟩
  · rintro ⟨t⟩ X
    exact ⟨t.from X, trivial, fun f _ => t.hom_ext _ _⟩

theorem lim_iff {C : Type*} [Category C] {X A B : C} (f : X ⟶ A) (g : X ⟶ B) :
    (∀ (Z : C) (a : Z ⟶ A) (b : Z ⟶ B), ∃! m : Z ⟶ X, m ≫ f = a ∧ m ≫ g = b) ↔
      Nonempty (IsLimit (BinaryFan.mk f g)) := by
  constructor
  · intro h
    refine ⟨BinaryFan.IsLimit.mk _ (fun {T} a b => (h T a b).choose)
      (fun {T} a b => (h T a b).choose_spec.1.1) (fun {T} a b => (h T a b).choose_spec.1.2)
      (fun {T} a b m h1 h2 => (h T a b).choose_spec.2 m ⟨h1, h2⟩)⟩
  · rintro ⟨l⟩ Z a b
    obtain ⟨m, hm1, hm2⟩ := BinaryFan.IsLimit.lift' l a b
    refine ⟨m, ⟨hm1, hm2⟩, fun m' hm' => ?_⟩
    apply BinaryFan.IsLimit.hom_ext l
    · exact hm'.1.trans hm1.symm
    · exact hm'.2.trans hm2.symm

theorem solve {C : Type*} [Category C] [Fintype C]
    [∀ A B : C, Fintype (A ⟶ B)] [∀ A B : C, DecidableEq (A ⟶ B)]
    (X : C) (candidates : List (ProductCandidate X)) (hall : ∀ c, c ∈ candidates) :
    let good (c : ProductCandidate X) :=
      ¬ Nonempty (IsTerminal c.1) ∧ ¬ Nonempty (IsTerminal c.2.1) ∧
        Nonempty (IsLimit (BinaryFan.mk c.2.2.1 c.2.2.2))
    (∀ c : ProductCandidate X, factorSearch candidates = some c → good c) ∧
      (factorSearch candidates = none ↔ ¬ ∃ c : ProductCandidate X, good c) := by
  intro good
  have key : ∀ c : ProductCandidate X, validCandidate c ↔ good c := by
    intro c
    simp only [validCandidate, good, term_iff, lim_iff]
  refine ⟨fun c hc => ?_, ?_⟩
  · have := List.find?_some hc
    exact (key c).1 (of_decide_eq_true this)
  · unfold factorSearch
    rw [List.find?_eq_none]
    constructor
    · rintro h ⟨c, hc⟩
      exact h c (hall c) (decide_eq_true ((key c).2 hc))
    · intro h c _ hc
      exact h ⟨c, (key c).1 (of_decide_eq_true hc)⟩

end OMA.S_mo_115799.Aux

theorem OMA.solution : type_of% @OMA.S_mo_115799.main := by
  intro C _ _ _ _ X candidates hall
  exact OMA.S_mo_115799.Aux.solve X candidates hall
