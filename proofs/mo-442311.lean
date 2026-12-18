import OMAStatements.S_mo_442311
import Mathlib.SetTheory.Cardinal.Basic

namespace OMA.S_mo_442311.Proof

universe u v

private lemma wop_holds : WOP.{u} := by
  intro α
  refine ⟨WellOrderingRel, ?_⟩
  exact
    { irrefl := fun a => irrefl_of WellOrderingRel a
      trans := fun a b c => trans_of WellOrderingRel
      trichot := fun a b => trichotomous_of WellOrderingRel a b
      wf := IsWellFounded.wf }

private lemma cardLe_of_embedding {A : Type u} {B : Type v} (f : A ↪ B) : CardLe A B := by
  refine ⟨fun a b => f a = b, ⟨fun a => ⟨f a, rfl, fun _ h => h.symm⟩, ?_⟩⟩
  intro a₁ a₂ b h₁ h₂
  exact f.injective (h₁.trans h₂.symm)

private lemma cardComp_all (A B : Type u) : CardComp A B := by
  rcases le_total (Cardinal.mk A) (Cardinal.mk B) with h | h
  · change Nonempty (A ↪ B) at h
    rcases h with ⟨f⟩
    exact Or.inl (cardLe_of_embedding f)
  · change Nonempty (B ↪ A) at h
    rcases h with ⟨f⟩
    exact Or.inr (cardLe_of_embedding f)

private lemma dualCardLe_of_cardLe {A : Type u} {B : Type v} (h : CardLe A B) :
    DualCardLe A B := by
  classical
  by_cases hA : Nonempty A
  · rcases hA with ⟨a₀⟩
    rcases h with ⟨R, hfun, hinj⟩
    refine Or.inr ⟨fun b a => (∃ a', R a' b ∧ a = a') ∨ ((¬ ∃ a', R a' b) ∧ a = a₀), ?_, ?_⟩
    · intro b
      by_cases hex : ∃ a', R a' b
      · rcases hex with ⟨a', ha'⟩
        refine ⟨a', Or.inl ⟨a', ha', rfl⟩, fun a'' ha'' => ?_⟩
        rcases ha'' with ⟨a3, ha3, heq⟩ | ⟨hno, _⟩
        · rw [heq]; exact hinj a3 a' b ha3 ha'
        · exact absurd ⟨a', ha'⟩ hno
      · refine ⟨a₀, Or.inr ⟨hex, rfl⟩, fun a'' ha'' => ?_⟩
        rcases ha'' with ⟨a', ha', _⟩ | ⟨_, rfl⟩
        · exact absurd ⟨a', ha'⟩ hex
        · rfl
    · intro a
      rcases hfun a with ⟨b, hab, _⟩
      exact ⟨b, Or.inl ⟨a, hab, rfl⟩⟩
  · exact Or.inl (fun a => hA ⟨a⟩)

private lemma dualCardComp_all (A B : Type u) : DualCardComp A B := by
  rcases cardComp_all A B with h | h
  · exact Or.inl (dualCardLe_of_cardLe h)
  · exact Or.inr (dualCardLe_of_cardLe h)

private lemma genTrichotomy_of_exists_ne {κ : Type u} (h : ∃ i j : κ, i ≠ j) :
    GenTrichotomy κ := by
  intro F
  rcases h with ⟨i, j, hij⟩
  exact ⟨i, j, hij, cardComp_all (F i) (F j)⟩

private lemma dualGenTrichotomy_of_exists_ne {κ : Type u} (h : ∃ i j : κ, i ≠ j) :
    DualGenTrichotomy κ := by
  intro F
  rcases h with ⟨i, j, hij⟩
  exact ⟨i, j, hij, dualCardComp_all (F i) (F j)⟩

private lemma mono_gen {κ₁ κ₂ : Type u} (hle : CardLe κ₁ κ₂) :
    (GenTrichotomy κ₁ → GenTrichotomy κ₂) ∧
    (DualGenTrichotomy κ₁ → DualGenTrichotomy κ₂) := by
  rcases hle with ⟨R, hfun, hinj⟩
  choose f hf _ using hfun
  have hfinj : Function.Injective f := fun x y hxy => hinj x y (f y) (hxy ▸ hf x) (hf y)
  constructor
  · intro hG F
    rcases hG (fun i => F (f i)) with ⟨i, j, hij, hcomp⟩
    exact ⟨f i, f j, fun h => hij (hfinj h), hcomp⟩
  · intro hG F
    rcases hG (fun i => F (f i)) with ⟨i, j, hij, hcomp⟩
    exact ⟨f i, f j, fun h => hij (hfinj h), hcomp⟩

private lemma boundedBase_conseq (ι : Type u) (B : ι → Type u)
    (hBBC : BoundedBaseChoice ι B) :
    (∀ κ : Type u, ¬ CardLe κ ι → GenTrichotomy κ ∧ DualGenTrichotomy κ) ∧
    (GenTrichotomy (ι → Prop) ∧ DualGenTrichotomy (ι → Prop)) := by
  rcases hBBC.2 PUnit.{u + 1} with ⟨c₀, _, _, _⟩
  constructor
  · intro κ hnot
    have hex : ∃ i j : κ, i ≠ j := by
      by_contra hno
      apply hnot
      refine ⟨fun _ c => c = c₀, ⟨fun _ => ⟨c₀, rfl, fun _ h => h⟩, ?_⟩⟩
      intro a₁ a₂ _ _ _
      by_contra hne
      exact hno ⟨a₁, a₂, hne⟩
    exact ⟨genTrichotomy_of_exists_ne hex, dualGenTrichotomy_of_exists_ne hex⟩
  · have hex : ∃ i j : ι → Prop, i ≠ j := by
      refine ⟨fun _ => True, fun _ => False, fun heq => ?_⟩
      have h : True = False := congrFun heq c₀
      exact h ▸ trivial
    exact ⟨genTrichotomy_of_exists_ne hex, dualGenTrichotomy_of_exists_ne hex⟩

end OMA.S_mo_442311.Proof

theorem OMA.solution : type_of% @OMA.S_mo_442311.main := by
  intro _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ A B => OMA.S_mo_442311.Proof.cardComp_all A B,
      fun _ => OMA.S_mo_442311.Proof.wop_holds⟩
  · exact ⟨fun _ A B => OMA.S_mo_442311.Proof.dualCardComp_all A B,
      fun _ => OMA.S_mo_442311.Proof.wop_holds⟩
  · intro n hn
    refine ⟨fun _ => OMA.S_mo_442311.Proof.wop_holds, fun _ F => ?_⟩
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by have := congr_arg Fin.val h; simp at this,
      OMA.S_mo_442311.Proof.cardComp_all _ _⟩
  · intro n hn
    refine ⟨fun _ => OMA.S_mo_442311.Proof.wop_holds, fun _ F => ?_⟩
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by have := congr_arg Fin.val h; simp at this,
      OMA.S_mo_442311.Proof.dualCardComp_all _ _⟩
  · intro κ₁ κ₂ hle
    exact OMA.S_mo_442311.Proof.mono_gen hle
  · intro ι B hBBC
    exact OMA.S_mo_442311.Proof.boundedBase_conseq ι B hBBC
