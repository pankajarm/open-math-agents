import OMAStatements.S_mo_84259
import Mathlib

namespace OMA_H_S
open CategoryTheory CategoryTheory.Bicategory OMA.S_mo_84259

variable {B : Type} [Bicategory.{0,0} B]

lemma zl {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (z : Zigzag g h) : Zigzag (f ≫ g) (f ≫ h) :=
  zigzag_obj_of_zigzag (Bicategory.precomp c f) z

lemma zr {a b c : B} {g h : a ⟶ b} (z : Zigzag g h) (f : b ⟶ c) : Zigzag (g ≫ f) (h ≫ f) :=
  zigzag_obj_of_zigzag (Bicategory.postcomp a f) z

lemma zi {a b : B} {g h : a ⟶ b} (e : g ≅ h) : Zigzag g h := Zigzag.of_hom e.hom

lemma cancel_mid {a b c : B} (f : a ⟶ b) (f' : b ⟶ c) (g' : c ⟶ b) (g : b ⟶ a)
    (h1 : Zigzag (f' ≫ g') (𝟙 b)) (h2 : Zigzag (f ≫ g) (𝟙 a)) :
    Zigzag ((f ≫ f') ≫ (g' ≫ g)) (𝟙 a) := by
  have e1 : (f ≫ f') ≫ (g' ≫ g) ≅ f ≫ ((f' ≫ g') ≫ g) :=
    α_ _ _ _ ≪≫ whiskerLeftIso f (α_ _ _ _).symm
  exact (zi e1).trans ((zl f (zr h1 g)).trans ((zl f (zi (λ_ g))).trans h2))

lemma etrans {a b c : B} (h : Equivalent a b) (k : Equivalent b c) : Equivalent a c := by
  obtain ⟨f, g, h1, h2⟩ := h
  obtain ⟨f', g', k1, k2⟩ := k
  exact ⟨f ≫ f', g' ≫ g, cancel_mid _ _ _ _ k1 h1, cancel_mid _ _ _ _ h2 k2⟩

lemma esymm {a b : B} (h : Equivalent a b) : Equivalent b a := by
  obtain ⟨f, g, h1, h2⟩ := h
  exact ⟨g, f, h2, h1⟩

lemma emap {C : Type} [Bicategory.{0,0} C] (G : B ⥤ᵖ C) {a b : B} (h : Equivalent a b) :
    Equivalent (G.obj a) (G.obj b) := by
  obtain ⟨f, g, h1, h2⟩ := h
  refine ⟨G.map f, G.map g, ?_, ?_⟩
  · exact (zi (G.mapComp f g).symm).trans ((zigzag_obj_of_zigzag (G.mapFunctor _ _) h1).trans (zi (G.mapId _)))
  · exact (zi (G.mapComp g f).symm).trans ((zigzag_obj_of_zigzag (G.mapFunctor _ _) h2).trans (zi (G.mapId _)))

def conj {a b b' a' : B} (u : a ⟶ b) (v : b' ⟶ a') : (b ⟶ b') ⥤ (a ⟶ a') :=
  Bicategory.precomp b' u ⋙ Bicategory.postcomp a v

def K1 {a b b' a' : B} (v : b' ⟶ a') : (a ⟶ b) ⥤ ((b ⟶ b') ⥤ (a ⟶ a')) where
  obj u := conj u v
  map η := { app := fun h => (η ▷ h) ▷ v
             naturality := fun h k θ => by
               dsimp [conj, Bicategory.precomp, Bicategory.postcomp]
               rw [← comp_whiskerRight, ← comp_whiskerRight, whisker_exchange] }
  map_id u := by
    ext h
    dsimp [conj, Bicategory.precomp, Bicategory.postcomp]
    simp
  map_comp η θ := by
    ext h
    dsimp [conj, Bicategory.precomp, Bicategory.postcomp]
    simp

def K2 {a b b' a' : B} (u : a ⟶ b) : (b' ⟶ a') ⥤ ((b ⟶ b') ⥤ (a ⟶ a')) where
  obj v := conj u v
  map η := { app := fun h => (u ≫ h) ◁ η
             naturality := fun h k θ => by
               dsimp [conj, Bicategory.precomp, Bicategory.postcomp]
               rw [whisker_exchange] }
  map_id u := by
    ext h
    dsimp [conj, Bicategory.precomp, Bicategory.postcomp]
    simp
  map_comp η θ := by
    ext h
    dsimp [conj, Bicategory.precomp, Bicategory.postcomp]
    simp

lemma conj_inv {a b b' a' : B} (u : a ⟶ b) (v : b' ⟶ a') (u' : b ⟶ a) (v' : a' ⟶ b')
    (h1 : Zigzag (u' ≫ u) (𝟙 b)) (h2 : Zigzag (v ≫ v') (𝟙 b')) :
    Zigzag (conj u v ⋙ conj u' v') (𝟭 (b ⟶ b')) := by
  have e1 : conj u v ⋙ conj u' v' ≅ conj (u' ≫ u) (v ≫ v') :=
    NatIso.ofComponents (fun h => by
      change (u' ≫ ((u ≫ h) ≫ v)) ≫ v' ≅ ((u' ≫ u) ≫ h) ≫ (v ≫ v')
      exact whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _).symm v) v' ≪≫ α_ _ _ _)
      (fun θ => by
        dsimp [conj, Bicategory.precomp, Bicategory.postcomp]
        simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
        bicategory)
  have e2 : conj (𝟙 b) (𝟙 b') ≅ 𝟭 (b ⟶ b') :=
    NatIso.ofComponents (fun h => by
      change (𝟙 b ≫ h) ≫ 𝟙 b' ≅ h
      exact ρ_ _ ≪≫ λ_ _)
      (fun θ => by
        dsimp [conj, Bicategory.precomp, Bicategory.postcomp]
        simp)
  exact (Zigzag.of_hom e1.hom).trans ((zigzag_obj_of_zigzag (K1 (v ≫ v')) h1).trans
    ((zigzag_obj_of_zigzag (K2 (𝟙 b)) h2).trans (Zigzag.of_hom e2.hom)))

lemma conj_weak (W : LocalTheory) {a b b' a' : B} (u : a ⟶ b) (v : b' ⟶ a') (u' : b ⟶ a) (v' : a' ⟶ b')
    (h1 : Zigzag (u' ≫ u) (𝟙 b)) (h2 : Zigzag (v ≫ v') (𝟙 b'))
    (h3 : Zigzag (u ≫ u') (𝟙 a)) (h4 : Zigzag (v' ≫ v) (𝟙 a')) :
    W.weak (conj u v) :=
  W.inverse _ (conj u' v') (conj_inv u v u' v' h1 h2) (conj_inv u' v' u v h3 h4)

def nat {C : Type} [Bicategory.{0,0} C] (G : B ⥤ᵖ C) {a b b' a' : B} (u : a ⟶ b) (v : b' ⟶ a') :
    conj u v ⋙ G.mapFunctor a a' ⟶ G.mapFunctor b b' ⋙ conj (G.map u) (G.map v) where
  app h := (G.mapComp (u ≫ h) v).hom ≫ (G.mapComp u h).hom ▷ G.map v
  naturality h k θ := by
    change G.map₂ ((u ◁ θ) ▷ v) ≫ (G.mapComp (u ≫ k) v).hom ≫ (G.mapComp u k).hom ▷ G.map v =
      ((G.mapComp (u ≫ h) v).hom ≫ (G.mapComp u h).hom ▷ G.map v) ≫ (G.map u ◁ G.map₂ θ) ▷ G.map v
    rw [G.map₂_whisker_right, G.map₂_whisker_left]
    simp

end OMA_H_S

open CategoryTheory CategoryTheory.Bicategory OMA.S_mo_84259 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_84259.main := by
  intro A B C _ _ _ W F G
  refine ⟨?_, ?_, ?_⟩
  · intro hF hG
    refine ⟨fun x y => ?_, fun z => ?_⟩
    · exact (W.cancel (F.mapFunctor x y) (G.mapFunctor _ _)).1 (hF.1 _ _) (hG.1 _ _)
    · obtain ⟨y, hy⟩ := hG.2 z
      obtain ⟨x, hx⟩ := hF.2 y
      exact ⟨x, etrans (emap G hx) hy⟩
  · intro hF hH
    refine ⟨fun b b' => ?_, fun z => ?_⟩
    · obtain ⟨a, u, u', h1, h2⟩ := hF.2 b
      obtain ⟨a', v', v, k1, k2⟩ := hF.2 b'
      have w1 : W.weak (G.mapFunctor (F.obj a) (F.obj a')) :=
        (W.cancel (F.mapFunctor a a') (G.mapFunctor _ _)).2.1 (hF.1 _ _) (hH.1 _ _)
      have c1 : W.weak (conj u v) := conj_weak W u v u' v' h2 k2 h1 k1
      have m : ∀ {p q : B} (f : p ⟶ q) (g : q ⟶ p), Zigzag (f ≫ g) (𝟙 p) →
          Zigzag (G.map f ≫ G.map g) (𝟙 (G.obj p)) := fun f g h =>
        (zi (G.mapComp f g).symm).trans ((zigzag_obj_of_zigzag (G.mapFunctor _ _) h).trans (zi (G.mapId _)))
      have c2 : W.weak (conj (G.map u) (G.map v)) :=
        conj_weak W _ _ (G.map u') (G.map v') (m _ _ h2) (m _ _ k2) (m _ _ h1) (m _ _ k1)
      have w2 := (W.cancel (conj u v) (G.mapFunctor _ _)).1 c1 w1
      have w3 := (W.deform (nat G u v)).1 w2
      exact (W.cancel (G.mapFunctor b b') (conj (G.map u) (G.map v))).2.2 c2 w3
    · obtain ⟨a, ha⟩ := hH.2 z
      exact ⟨F.obj a, ha⟩
  · intro hG hH
    refine ⟨fun x y => ?_, fun b => ?_⟩
    · exact (W.cancel (F.mapFunctor x y) (G.mapFunctor _ _)).2.2 (hG.1 _ _) (hH.1 _ _)
    · obtain ⟨a, ha⟩ := hH.2 (G.obj b)
      refine ⟨a, ?_⟩
      change Equivalent (G.obj (F.obj a)) (G.obj b) at ha
      obtain ⟨p, q, h1, h2⟩ := ha
      obtain ⟨f, hf⟩ := W.onto _ (hG.1 (F.obj a) b) p
      obtain ⟨g, hg⟩ := W.onto _ (hG.1 b (F.obj a)) q
      change Zigzag (G.map f) p at hf
      change Zigzag (G.map g) q at hg
      refine ⟨f, g, W.reflect _ (hG.1 _ _) _ _ ?_, W.reflect _ (hG.1 _ _) _ _ ?_⟩
      · exact (zi (G.mapComp f g)).trans ((zr hf _).trans ((zl p hg).trans (h1.trans (zi (G.mapId _).symm))))
      · exact (zi (G.mapComp g f)).trans ((zr hg _).trans ((zl q hf).trans (h2.trans (zi (G.mapId _).symm))))
