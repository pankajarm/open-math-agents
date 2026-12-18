import OMAStatements.S_mo_425073
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_425073

noncomputable def ccEquiv (M : Type) [TopologicalSpace M] [LocallyConnectedSpace M] :
    FieldOn M ≃ (ConnectedComponents M → Bool) where
  toFun f := f.continuous.connectedComponentsLift
  invFun g := ⟨g ∘ ConnectedComponents.mk,
    (continuous_of_discreteTopology (f := g)).comp ConnectedComponents.continuous_coe⟩
  left_inv f := by
    ext x
    exact f.continuous.connectedComponentsLift_apply_coe x
  right_inv g := by
    funext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact Continuous.connectedComponentsLift_apply_coe _ x

theorem part1 (M : Type) [TopologicalSpace M] [CompactSpace M] [LocallyConnectedSpace M] :
    Finite (FieldOn M) ∧ Nat.card (FieldOn M) = 2 ^ Nat.card (ConnectedComponents M) := by
  refine ⟨Finite.of_equiv _ (ccEquiv M).symm, ?_⟩
  rw [Nat.card_congr (ccEquiv M), Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem part3 (M N A B : Type) [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (i : A → M) (j : B → M) (a : A → Bool) (b : B → Bool) :
    entry (e ∘ i) (e ∘ j) a b = entry i j a b := by
  unfold entry
  refine Nat.card_congr ?_
  exact {
    toFun := fun f => ⟨f.1.comp ⟨e, e.continuous⟩, fun x => f.2.1 x, fun y => f.2.2 y⟩
    invFun := fun f => ⟨f.1.comp ⟨e.symm, e.symm.continuous⟩, fun x => by
        simpa using f.2.1 x, fun y => by simpa using f.2.2 y⟩
    left_inv := fun f => by
      apply Subtype.ext; ext x; simp
    right_inv := fun f => by
      apply Subtype.ext; ext x; simp }

theorem fibre_const {A T : Type} [TopologicalSpace A] [TopologicalSpace T] [PreconnectedSpace T]
    (f : FieldOn (A × T)) (x : A) (s t : T) : f (x, s) = f (x, t) :=
  PreconnectedSpace.constant inferInstance
    (f := fun y => f (x, y)) (f.continuous.comp (Continuous.prodMk_right x))

theorem part4 (A T : Type) [TopologicalSpace A] [TopologicalSpace T] [PreconnectedSpace T]
    (s t : T) (a b : FieldOn A) :
    (a = b → entry (fun x => (x,s)) (fun x => (x,t)) a b = 1) ∧
    (a ≠ b → entry (fun x => (x,s)) (fun x => (x,t)) a b = 0) := by
  constructor
  · rintro rfl
    unfold entry
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨a.comp ContinuousMap.fst, fun x => rfl, fun y => rfl⟩, ?_⟩
    intro f
    apply Subtype.ext
    ext ⟨x, y⟩
    change f.1 (x, y) = a x
    rw [fibre_const f.1 x y s]
    exact f.2.1 x
  · intro hab
    unfold entry
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun f => hab ?_⟩
    ext x
    rw [← f.2.1 x, ← f.2.2 x]
    exact fibre_const f.1 x s t

theorem part5 (M N : Type) [TopologicalSpace M] [TopologicalSpace N] :
    Function.Bijective (fun f : FieldOn (M ⊕ N) =>
        ((⟨fun x => f (.inl x), f.continuous.comp continuous_inl⟩ : FieldOn M),
         (⟨fun y => f (.inr y), f.continuous.comp continuous_inr⟩ : FieldOn N))) := by
  constructor
  · intro f g h
    simp only [Prod.mk.injEq] at h
    ext x
    cases x with
    | inl x => exact congrArg (fun φ : FieldOn M => φ x) h.1
    | inr y => exact congrArg (fun φ : FieldOn N => φ y) h.2
  · rintro ⟨g, h⟩
    exact ⟨⟨Sum.elim g h, g.continuous.sumElim h.continuous⟩, rfl⟩

theorem part6 (M N A B D E : Type) [TopologicalSpace M] [TopologicalSpace N]
    (i : A → M) (j : B → M) (k : D → N) (l : E → N)
    (a : A → Bool) (b : B → Bool) (d : D → Bool) (e : E → Bool) :
    entry (Sum.map i k) (Sum.map j l) (Sum.elim a d) (Sum.elim b e) =
      entry i j a b * entry k l d e := by
  unfold entry
  rw [← Nat.card_prod]
  refine Nat.card_congr ?_
  exact {
    toFun := fun f => (⟨⟨fun x => f.1 (.inl x), f.1.continuous.comp continuous_inl⟩,
        fun x => f.2.1 (.inl x), fun y => f.2.2 (.inl y)⟩,
      ⟨⟨fun x => f.1 (.inr x), f.1.continuous.comp continuous_inr⟩,
        fun x => f.2.1 (.inr x), fun y => f.2.2 (.inr y)⟩)
    invFun := fun p => ⟨⟨Sum.elim p.1.1 p.2.1, p.1.1.continuous.sumElim p.2.1.continuous⟩,
      fun x => by cases x with
        | inl x => exact p.1.2.1 x
        | inr x => exact p.2.2.1 x,
      fun y => by cases y with
        | inl y => exact p.1.2.2 y
        | inr y => exact p.2.2.2 y⟩
    left_inv := fun f => by
      apply Subtype.ext; ext x; cases x <;> rfl
    right_inv := fun p => by
      rcases p with ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
      rfl }

theorem part2 (M N : Type) [TopologicalSpace M] [TopologicalSpace N]
    [CompactSpace M] [LocallyConnectedSpace M] [CompactSpace N] [LocallyConnectedSpace N] :
    Nat.card (FieldOn M) = Nat.card (FieldOn N) ↔
      Nat.card (ConnectedComponents M) = Nat.card (ConnectedComponents N) := by
  rw [(part1 M).2, (part1 N).2]
  exact ⟨fun h => Nat.pow_right_injective (le_refl 2) h, fun h => by rw [h]⟩

theorem cont_left {M N B : Type} [TopologicalSpace M] [TopologicalSpace N]
    (j : B → M) (k : B → N) : Continuous (left j k) :=
  continuous_quot_mk.comp continuous_inl

theorem cont_right {M N B : Type} [TopologicalSpace M] [TopologicalSpace N]
    (j : B → M) (k : B → N) : Continuous (right j k) :=
  continuous_quot_mk.comp continuous_inr

def glueMap {M N A B D : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace B]
    (i : A → M) (j : C(B,M)) (k : C(B,N)) (l : D → N) (a : A → Bool) (d : D → Bool)
    (p : Σ b : FieldOn B, Extends i j a b × Extends k l b d) :
    Extends (left j k ∘ i) (right j k ∘ l) a d :=
  ⟨⟨Quot.lift (Sum.elim p.2.1.1 p.2.2.1) (by
      rintro u v ⟨y, rfl, rfl⟩
      exact (p.2.1.2.2 y).trans (p.2.2.2.1 y).symm),
    continuous_quot_lift _ (p.2.1.1.continuous.sumElim p.2.2.1.continuous)⟩,
    fun x => p.2.1.2.1 x, fun y => p.2.2.2.2 y⟩

theorem glueMap_bij {M N A B D : Type} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace B]
    (i : A → M) (j : C(B,M)) (k : C(B,N)) (l : D → N) (a : A → Bool) (d : D → Bool) :
    Function.Bijective (glueMap i j k l a d) := by
  constructor
  · rintro ⟨b1, g1, h1⟩ ⟨b2, g2, h2⟩ H
    have H' := Subtype.ext_iff.mp H
    have hg : g1.1 = g2.1 := by
      ext m; exact DFunLike.congr_fun H' (left j k m)
    have hh : h1.1 = h2.1 := by
      ext n; exact DFunLike.congr_fun H' (right j k n)
    have hb : b1 = b2 := by
      ext y; rw [← g1.2.2 y, ← g2.2.2 y, hg]
    subst hb
    have e1 : g1 = g2 := Subtype.ext hg
    have e2 : h1 = h2 := Subtype.ext hh
    subst e1; subst e2; rfl
  · intro F
    let b : FieldOn B := ⟨fun y => F.1 (left j k (j y)),
      F.1.continuous.comp ((cont_left j k).comp j.continuous)⟩
    let g : Extends i j a b := ⟨⟨fun m => F.1 (left j k m), F.1.continuous.comp (cont_left j k)⟩,
      fun x => F.2.1 x, fun y => rfl⟩
    let h : Extends k l b d := ⟨⟨fun n => F.1 (right j k n), F.1.continuous.comp (cont_right j k)⟩,
      fun y => (congrArg F.1 (Quot.sound ⟨y, rfl, rfl⟩)).symm, fun y => F.2.2 y⟩
    refine ⟨⟨b, g, h⟩, ?_⟩
    apply Subtype.ext
    ext q
    induction q using Quot.ind with
    | mk u => rcases u with m | n <;> rfl

theorem part7 (M N A B D : Type) [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace B]
    [CompactSpace M] [LocallyConnectedSpace M] [CompactSpace N] [LocallyConnectedSpace N]
    [Fintype (FieldOn B)] (i : A → M) (j : C(B,M)) (k : C(B,N)) (l : D → N)
    (a : A → Bool) (d : D → Bool) :
    entry (left j k ∘ i) (right j k ∘ l) a d =
      ∑ b : FieldOn B, entry i j a b * entry k l b d := by
  have := (part1 M).1
  have := (part1 N).1
  have hfin : ∀ b : FieldOn B, Finite (Extends i j a b × Extends k l b d) := fun b => by
    unfold Extends; infer_instance
  unfold entry
  simp_rw [← Nat.card_prod]
  rw [← Nat.card_sigma]
  exact (Nat.card_congr (Equiv.ofBijective _ (glueMap_bij i j k l a d))).symm

end OMA.S_mo_425073

open OMA.S_mo_425073 in
theorem OMA.solution : type_of% @OMA.S_mo_425073.main :=
  ⟨part1, part2, part3, part4, part5, part6, part7⟩
