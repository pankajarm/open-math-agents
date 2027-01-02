import OMAStatements.S_mo_262130_c2
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Products.Basic

open OMA.S_mo_262130_c2 CategoryTheory
namespace Arities

variable {C : Type} [SmallCategory C] {s : Symbols C}

private theorem models : Universal s ↔ ∃ o : Ops s, Laws s o := by
  constructor
  · rintro ⟨ht,hp,he⟩
    unfold ExistsUnique at ht hp he
    choose e ht' te using ht
    choose pair hp' up using hp
    choose cur he' ue using he
    let o : Ops s := ⟨e, fun {x a b} => pair x a b, fun {x a b} => cur x a b⟩
    refine ⟨o, fun u => te _ u trivial, fun f g => (hp' _ _ _ f g).1,
      fun f g => (hp' _ _ _ f g).2, ?_, ?_, ?_⟩
    · intro x a b p
      exact (up _ _ _ _ _ p ⟨rfl,rfl⟩).symm
    · intro x a b f
      obtain ⟨p,hl,hr,ev⟩ := he' x a b f
      exact (congrArg (fun q => q ≫ s.ev a b) (up _ _ _ _ _ p ⟨hl,hr⟩).symm).trans ev
    · intro x a b h
      exact (ue _ _ _ _ h ⟨_,(hp' _ _ _ _ _).1,(hp' _ _ _ _ _).2,rfl⟩).symm
  · rintro ⟨o,L⟩
    refine ⟨fun x => ⟨o.bang x,trivial,fun u _ => L.one u⟩,?_,?_⟩
    · intro x a b f g
      refine ⟨o.pair f g,⟨L.left f g,L.right f g⟩,?_⟩
      rintro p ⟨hl,hr⟩
      exact (L.expand p).symm.trans (by rw [hl,hr])
    · intro x a b f
      refine ⟨o.curry f,⟨_,L.left _ _,L.right _ _,L.beta f⟩,?_⟩
      rintro h ⟨p,hl,hr,ev⟩
      have hp := L.expand p
      rw [hl,hr] at hp
      have eh : un s o h = f := by rw [un,hp,ev]
      rw [← eh,L.eta]

variable {o : Ops s}

private theorem pairing (L : Laws s o) {x y a b : C} (p : x ⟶ y) (u : y ⟶ a) (v : y ⟶ b) :
    p ≫ o.pair u v = o.pair (p ≫ u) (p ≫ v) := by
  have q := L.expand (p ≫ o.pair u v)
  rw [Category.assoc, Category.assoc, L.left, L.right] at q
  exact q.symm

private theorem applyAct (L : Laws s o) {a b x y z : C}
    (f : b ⟶ a) (g : x ⟶ y) (u : z ⟶ s.exp a x) (v : z ⟶ b) :
    o.pair (u ≫ action s o f g) v ≫ s.ev b y =
      o.pair u (v ≫ f) ≫ s.ev a x ≫ g := by
  let h := o.pair (s.fst (s.exp a x) b) (s.snd _ _ ≫ f) ≫ s.ev a x ≫ g
  have E := congrArg (fun w => o.pair u v ≫ w) (L.beta h)
  change o.pair u v ≫ o.pair (s.fst _ _ ≫ action s o f g) (s.snd _ _) ≫ s.ev b y =
    o.pair u v ≫ o.pair (s.fst _ _) (s.snd _ _ ≫ f) ≫ s.ev a x ≫ g at E
  rw [← Category.assoc,pairing L,← Category.assoc _ (s.fst _ _),L.left,L.right,
      ← Category.assoc (o.pair u v),pairing L,L.left,← Category.assoc _ (s.snd _ _),L.right] at E
  exact E

private theorem extAct (L : Laws s o) {x a b : C} (u v : x ⟶ s.exp a b)
    (h : ∀ (z : C) (p : z ⟶ x) (q : z ⟶ a),
     o.pair (p ≫ u) q ≫ s.ev a b = o.pair (p ≫ v) q ≫ s.ev a b) : u = v := by
  have e : un s o u = un s o v := h _ _ _
  exact (L.eta u).symm.trans ((congrArg o.curry e).trans (L.eta v))

private theorem idAct (L : Laws s o) (a x : C) :
    action s o (𝟙 a) (𝟙 x) = 𝟙 (s.exp a x) := by
  apply extAct L
  intro z p q
  rw [applyAct L,Category.comp_id,Category.comp_id,Category.comp_id]

private theorem compAct (L : Laws s o) {a b c x y z : C}
    (f : b ⟶ a) (h : c ⟶ b) (g : x ⟶ y) (k : y ⟶ z) :
    action s o f g ≫ action s o h k = action s o (h ≫ f) (g ≫ k) := by
  apply extAct L
  intro t p q
  rw [← Category.assoc p,applyAct L,← Category.assoc,applyAct L,applyAct L,
    Category.assoc q,Category.assoc,Category.assoc]

private def onSquares (L : Laws s o) : Core (Arrow C) × Core (Arrow C) ⥤ Arrow C where
  obj A := Arrow.mk (action s o A.1.of.hom A.2.of.hom)
  map {A B} u := Arrow.homMk
    (action s o u.1.iso.inv.right u.2.iso.hom.left)
    (action s o u.1.iso.inv.left u.2.iso.hom.right) (by
      simp only [Arrow.mk_hom,compAct L,Arrow.w])
  map_id A := by
    apply Arrow.hom_ext
    · exact idAct L _ _
    · exact idAct L _ _
  map_comp {A B D} u v := by
    apply Arrow.hom_ext
    · exact (compAct L u.1.iso.inv.right v.1.iso.inv.right
        u.2.iso.hom.left v.2.iso.hom.left).symm
    · exact (compAct L u.1.iso.inv.left v.1.iso.inv.left
        u.2.iso.hom.right v.2.iso.hom.right).symm

end Arities

open Arities in
theorem OMA.solution : type_of% @OMA.S_mo_262130_c2.main := by
  intro C _ s
  refine ⟨models,?_⟩
  intro o L
  exact ⟨idAct L,fun _ _ _ _ _ _ => compAct L,onSquares L,fun _ => rfl⟩
