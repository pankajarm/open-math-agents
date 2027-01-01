import OMAStatements.S_mo_308007_c2
import Mathlib

namespace Grpd308007
open CategoryTheory

variable {G H : Type} [Groupoid.{0} G] [Groupoid.{0} H]

def conn (G : Type) [Groupoid.{0} G] : Setoid G where
  r a b := Nonempty (a ⟶ b)
  iseqv := ⟨fun a => ⟨𝟙 a⟩, fun ⟨f⟩ => ⟨inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩

abbrev A {X : G} (l : X ⟶ X) : Aut X := (Groupoid.isoEquivHom X X).symm l

lemma A_hom {X : G} (l : X ⟶ X) : (A l).hom = l := rfl

lemma A_comp {X : G} (l m : X ⟶ X) : A (l ≫ m) = A m * A l := by
  apply Iso.ext; rfl

lemma mul_hom' {X : H} (x y : Aut X) : (x * y).hom = y.hom ≫ x.hom := rfl

lemma cancel4 {X Y Z W : H} (u : Y ⟶ X) (g : X ⟶ Z) (v : W ⟶ Z) :
    inv u ≫ (u ≫ g ≫ Groupoid.inv v) ≫ v = g := by simp

lemma A_id (X : G) : A (𝟙 X) = 1 := by
  apply Iso.ext; rfl

lemma A_inj {X : G} {l m : X ⟶ X} (h : A l = A m) : l = m := by
  have := congrArg Iso.hom h; exact this

noncomputable def γ (c : Quotient (conn G)) (a : G) (ha : Quotient.mk _ a = c) : c.out ⟶ a :=
  Classical.choice (by subst ha; exact Quotient.mk_out (s := conn G) a)

variable (e : G ≃ H) (hcomp : ∀ a b : G, Nonempty (a ⟶ b) ↔ Nonempty (e a ⟶ e b))
  (haut : ∀ a : G, Nonempty (Aut a ≃* Aut (e a)))

noncomputable def δ (c : Quotient (conn G)) (a : G) (ha : Quotient.mk _ a = c) :
    e c.out ⟶ e a :=
  Classical.choice ((hcomp _ _).mp ⟨γ c a ha⟩)

noncomputable def φ (c : Quotient (conn G)) : Aut c.out ≃* Aut (e c.out) :=
  Classical.choice (haut _)

noncomputable def aux (c : Quotient (conn G)) (a b : G) (ha : Quotient.mk _ a = c)
    (hb : Quotient.mk _ b = c) (f : a ⟶ b) : e a ⟶ e b :=
  inv (δ e hcomp c a ha) ≫ (φ e haut c (A (γ c a ha ≫ f ≫ inv (γ c b hb)))).hom ≫
    δ e hcomp c b hb

lemma aux_indep (c c' : Quotient (conn G)) (a b : G) (ha : Quotient.mk _ a = c)
    (hb : Quotient.mk _ b = c) (ha' : Quotient.mk _ a = c') (hb' : Quotient.mk _ b = c')
    (f : a ⟶ b) : aux e hcomp haut c a b ha hb f = aux e hcomp haut c' a b ha' hb' f := by
  subst ha; subst ha'; rfl

lemma eqc {a b : G} (f : a ⟶ b) : (Quotient.mk (conn G) b) = Quotient.mk _ a :=
  Quotient.sound ⟨inv f⟩

noncomputable def F : G ⥤ H where
  obj a := e a
  map {a b} f := aux e hcomp haut (Quotient.mk _ a) a b rfl (eqc f) f
  map_id a := by
    simp only [aux, Category.id_comp, IsIso.hom_inv_id, A_id, map_one]
    exact (congrArg _ (Category.id_comp _)).trans (IsIso.inv_hom_id (δ e hcomp _ a rfl))
  map_comp {a b d} f g := by
    rw [aux_indep e hcomp haut (Quotient.mk _ b) (Quotient.mk _ a) b d rfl (eqc g) (eqc f)
      ((eqc g).trans (eqc f))]
    simp only [aux]
    have : γ (Quotient.mk (conn G) a) a rfl ≫ (f ≫ g) ≫
        inv (γ (Quotient.mk (conn G) a) d ((eqc g).trans (eqc f))) =
        (γ (Quotient.mk (conn G) a) a rfl ≫ f ≫ inv (γ (Quotient.mk (conn G) a) b (eqc f))) ≫
        (γ (Quotient.mk (conn G) a) b (eqc f) ≫ g ≫
          inv (γ (Quotient.mk (conn G) a) d ((eqc g).trans (eqc f)))) := by simp
    rw [this, A_comp, map_mul, mul_hom']
    simp

lemma F_obj (a : G) : (F e hcomp haut).obj a = e a := rfl

lemma F_faithful : (F e hcomp haut).Faithful where
  map_injective {a b} f f' h := by
    change aux e hcomp haut _ a b rfl (eqc f) f = aux e hcomp haut _ a b rfl (eqc f') f' at h
    simp only [aux, cancel_epi, cancel_mono] at h
    have h2 := A_inj ((φ e haut _).injective (Iso.ext h))
    rw [cancel_epi] at h2
    exact (cancel_mono _).mp h2

lemma F_full : (F e hcomp haut).Full where
  map_surjective {a b} g := by
    obtain ⟨f0⟩ := (hcomp a b).mpr ⟨g⟩
    set c := Quotient.mk (conn G) a
    have hb : Quotient.mk (conn G) b = c := eqc f0
    let m : e c.out ⟶ e c.out := δ e hcomp c a rfl ≫ g ≫ Groupoid.inv (δ e hcomp c b hb)
    let l : c.out ⟶ c.out := ((φ e haut c).symm (A m)).hom
    refine ⟨inv (γ c a rfl) ≫ l ≫ γ c b hb, ?_⟩
    show aux e hcomp haut _ a b rfl (eqc (inv (γ c a rfl) ≫ l ≫ γ c b hb)) _ = g
    simp only [aux]
    have hl : γ c a rfl ≫ (inv (γ c a rfl) ≫ l ≫ γ c b hb) ≫ inv (γ c b (eqc
        (inv (γ c a rfl) ≫ l ≫ γ c b hb))) = l := by simp
    rw [hl]
    have : A l = (φ e haut c).symm (A m) := by
      apply Iso.ext; rfl
    rw [this, MulEquiv.apply_symm_apply, A_hom]
    exact cancel4 (H := H) (δ e hcomp c a rfl) g (δ e hcomp c b hb)

end Grpd308007

open CategoryTheory Grpd308007 in
theorem OMA.solution : type_of% @OMA.S_mo_308007_c2.main := by
  intro G H _ _ e
  constructor
  · rintro ⟨hcomp, haut⟩
    refine ⟨F e hcomp haut, fun a => rfl, ?_⟩
    have := F_faithful e hcomp haut
    have := F_full e hcomp haut
    have : (F e hcomp haut).EssSurj :=
      ⟨fun y => ⟨e.symm y, ⟨eqToIso (by rw [F_obj, e.apply_symm_apply])⟩⟩⟩
    exact { }
  · rintro ⟨F, hF, hEq⟩
    have hff : F.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful F
    refine ⟨fun a b => ⟨fun ⟨f⟩ => ⟨eqToHom (hF a).symm ≫ F.map f ≫ eqToHom (hF b)⟩,
      fun ⟨g⟩ => ⟨hff.preimage (eqToHom (hF a) ≫ g ≫ eqToHom (hF b).symm)⟩⟩, fun a => ?_⟩
    rw [← hF a]
    exact ⟨{ hff.isoEquiv with
      map_mul' := fun x y => by
        apply Iso.ext
        exact F.map_comp _ _ }⟩
