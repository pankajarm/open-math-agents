import OMAStatements.S_mo_379129_c2
import Mathlib

namespace GerbePt
open CategoryTheory OMA.S_mo_379129_c2

variable {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (F : X ⥤ Y)

lemma faithful [F.EssSurj] : ((Functor.whiskeringLeft X Y FintypeCat.{0}).obj F).Faithful where
  map_injective {W W'} s t h := by
    ext1
    funext y
    have hx := congrArg (fun r => NatTrans.app r (F.objPreimage y)) h
    change s.app (F.obj _) = t.app (F.obj _) at hx
    rw [← cancel_epi (W.map (F.objObjPreimageIso y).hom), s.naturality, t.naturality, hx]

lemma full [F.EssSurj] [F.Full] : ((Functor.whiskeringLeft X Y FintypeCat.{0}).obj F).Full where
  map_surjective {W W'} s := by
    let σ : ∀ x : X, W.obj (F.obj x) ⟶ W'.obj (F.obj x) := fun x => s.app x
    have hs : ∀ {x x' : X} (g : F.obj x ⟶ F.obj x'),
        W.map g ≫ σ x' = σ x ≫ W'.map g := by
      intro x x' g
      obtain ⟨f, rfl⟩ := F.map_surjective g
      exact s.naturality f
    refine ⟨{ app := fun y => W.map (F.objObjPreimageIso y).inv ≫ σ (F.objPreimage y) ≫
                W'.map (F.objObjPreimageIso y).hom
              naturality := ?_ }, ?_⟩
    · intro y y' g
      have h := hs ((F.objObjPreimageIso y).hom ≫ g ≫ (F.objObjPreimageIso y').inv)
      rw [← cancel_mono (W'.map (F.objObjPreimageIso y').inv),
        ← cancel_epi (W.map (F.objObjPreimageIso y).hom)]
      simp only [Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
      simpa only [Category.assoc] using h
    · ext1
      funext x
      change W.map _ ≫ σ _ ≫ W'.map _ = σ x
      rw [← hs, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

lemma conn [F.EssSurj] [F.Full] (W : Y ⥤ FintypeCat.{0}) :
    ConnectedCover (F ⋙ W) ↔ ConnectedCover W := by
  constructor
  · rintro ⟨⟨x, ⟨a⟩⟩, h⟩
    refine ⟨⟨F.obj x, ⟨a⟩⟩, fun y y' a a' => ?_⟩
    obtain ⟨g, hg⟩ := h (F.objPreimage y) (F.objPreimage y')
      (W.map (F.objObjPreimageIso y).inv a) (W.map (F.objObjPreimageIso y').inv a')
    refine ⟨(F.objObjPreimageIso y).inv ≫ F.map g ≫ (F.objObjPreimageIso y').hom, ?_⟩
    rw [Functor.map_comp, Functor.map_comp]
    change W.map _ (W.map (F.map g) (W.map _ a)) = a'
    change W.map (F.map g) _ = _ at hg
    rw [hg]
    change (W.map _ ≫ W.map _) a' = a'
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rfl
  · rintro ⟨⟨y, ⟨a⟩⟩, h⟩
    refine ⟨⟨F.objPreimage y, ⟨W.map (F.objObjPreimageIso y).inv a⟩⟩, fun x x' a a' => ?_⟩
    obtain ⟨g, hg⟩ := h (F.obj x) (F.obj x') a a'
    obtain ⟨f, rfl⟩ := F.map_surjective g
    exact ⟨f, hg⟩

lemma map_eq (V : X ⥤ FintypeCat.{0})
    (hV : ∀ (x : X) (k : x ⟶ x), F.map k = 𝟙 (F.obj x) → V.map k = 𝟙 (V.obj x))
    {x x' : X} (p q : x ⟶ x') (h : F.map p = F.map q) : V.map p = V.map q := by
  have h1 := hV x (p ≫ inv q) (by rw [Functor.map_comp, h, ← Functor.map_comp]; simp)
  rw [Functor.map_comp, Functor.map_inv] at h1
  rw [← cancel_mono (inv (V.map q)), h1, IsIso.hom_inv_id]

/-- The covering of `Y` obtained from a covering of `X` on which the kernel of `F` acts trivially. -/
noncomputable def descend [F.EssSurj] [F.Full] (V : X ⥤ FintypeCat.{0})
    (hV : ∀ (x : X) (k : x ⟶ x), F.map k = 𝟙 (F.obj x) → V.map k = 𝟙 (V.obj x)) :
    Y ⥤ FintypeCat.{0} where
  obj y := V.obj (F.objPreimage y)
  map {y y'} g := V.map (F.preimage
    ((F.objObjPreimageIso y).hom ≫ g ≫ (F.objObjPreimageIso y').inv))
  map_id y := by
    rw [← V.map_id]
    exact map_eq F V hV _ _ (by simp)
  map_comp f g := by
    rw [← V.map_comp]
    exact map_eq F V hV _ _ (by simp)

noncomputable def descendIso [F.EssSurj] [F.Full] (V : X ⥤ FintypeCat.{0})
    (hV : ∀ (x : X) (k : x ⟶ x), F.map k = 𝟙 (F.obj x) → V.map k = 𝟙 (V.obj x)) :
    F ⋙ descend F V hV ≅ V :=
  NatIso.ofComponents (fun x => V.mapIso ((Groupoid.isoEquivHom _ _).symm
      (F.preimage (F.objObjPreimageIso (F.obj x)).hom)))
    (by
      intro x x' f
      change V.map _ ≫ V.map _ = V.map _ ≫ V.map _
      rw [← V.map_comp, ← V.map_comp]
      exact map_eq F V hV _ _ (by simp))

end GerbePt

open GerbePt CategoryTheory OMA.S_mo_379129_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_379129_c2.main := by
  intro X Y _ _ F hs hf
  refine ⟨⟨full F, faithful F⟩, conn F, fun V => ⟨?_, fun hV => ⟨_, ⟨descendIso F V hV⟩⟩⟩⟩
  rintro ⟨W, ⟨e⟩⟩ x k hk
  have h := e.hom.naturality k
  change W.map (F.map k) ≫ _ = _ at h
  rw [hk, W.map_id, Category.id_comp] at h
  rw [← cancel_epi (e.hom.app x), ← h, Category.comp_id]
