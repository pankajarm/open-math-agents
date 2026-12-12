import OMAStatements.S_mo_188261
import Mathlib

-- Credit: @pankajarm
-- Proof: the Bousfield-Kan coend with under-category nerve weights is identified (co-Yoneda)
-- with the diagonal of the Grothendieck-nerve bisimplicial set, naturally in the diagram;
-- weak equivalences are invariant under composition with isomorphisms.

open CategoryTheory CategoryTheory.Limits Opposite Simplicial OMA.S_mo_188261

universe u

noncomputable section
namespace OMA.P188261

variable {C : Type u} [SmallCategory C]

def underToEl (F : C ⥤ Type u) (c : C) (x : F.obj c) : Under c ⥤ F.Elements where
  obj d := ⟨d.right, F.map d.hom x⟩
  map {d e} g := ⟨g.right, by
    change (F.map d.hom ≫ F.map g.right) x = F.map e.hom x
    rw [← F.map_comp, Under.w g]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma el_eqToHom_val {F : C ⥤ Type u} {p q : F.Elements} (h : p = q) :
    (eqToHom h).val = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

lemma elFunctorExt {D : Type*} [Category D] {F : C ⥤ Type u} (G1 G2 : D ⥤ F.Elements)
    (h1 : G1 ⋙ CategoryOfElements.π F = G2 ⋙ CategoryOfElements.π F)
    (h2 : ∀ d, HEq (G1.obj d).2 (G2.obj d).2) : G1 = G2 := by
  have hobj : ∀ d, G1.obj d = G2.obj d := fun d =>
    Sigma.ext (Functor.congr_obj h1 d) (h2 d)
  refine CategoryTheory.Functor.ext hobj ?_
  intro a b f
  apply CategoryOfElements.ext
  have := Functor.congr_hom h1 f
  simp only [CategoryOfElements.comp_val, el_eqToHom_val]
  exact this

lemma under_eqToHom_right {c : C} {p q : Under c} (h : p = q) :
    (eqToHom h).right = eqToHom (congrArg Comma.right h) := by
  subst h; rfl

lemma underFunctorExt {D : Type*} [Category D] {c : C} (G1 G2 : D ⥤ Under c)
    (h1 : G1 ⋙ Under.forget c = G2 ⋙ Under.forget c)
    (h2 : ∀ d, HEq (G1.obj d).hom (G2.obj d).hom) :
    G1 = G2 := by
  have key : ∀ {A B : C} (hr : A = B) (f : c ⟶ A) (g : c ⟶ B), HEq f g → f ≫ eqToHom hr = g := by
    intro A B hr f g hfg
    subst hr
    simpa using eq_of_heq hfg
  have hobj : ∀ d, G1.obj d = G2.obj d := fun d =>
    StructuredArrow.obj_ext _ _ (Functor.congr_obj h1 d) (key (Functor.congr_obj h1 d) _ _ (h2 d))
  refine CategoryTheory.Functor.ext hobj ?_
  intro a b f
  apply Under.UnderMorphism.ext
  have := Functor.congr_hom h1 f
  simp only [Under.comp_right, under_eqToHom_right]
  exact this

lemma underToEl_mapElements {F G : C ⥤ Type u} (α : F ⟶ G) (c : C) (x : F.obj c) :
    underToEl F c x ⋙ NatTrans.mapElements α = underToEl G c (α.app c x) := by
  apply elFunctorExt
  · rfl
  · intro d
    apply heq_of_eq
    exact (NatTrans.naturality_apply α d.hom x)

lemma underMap_underToEl (F : C ⥤ Type u) {c c' : C} (f : c ⟶ c') (x : F.obj c) :
    Under.map f ⋙ underToEl F c x = underToEl F c' (F.map f x) := by
  apply elFunctorExt
  · rfl
  · intro d
    apply heq_of_eq
    exact (Functor.map_comp_apply F f d.hom x)

variable (X : C ⥤ SSet.{u})

def leg (c : C) : ((homotopyColimitKernel X).obj (op c)).obj c ⟶
    diagonal (grothendieckNerves X) where
  app n := ↾(fun p => (p.1 : ComposableArrows (Under c) n.unop.len) ⋙ underToEl (X.flip.obj n) c p.2)
  naturality n m θ := by
    ext ⟨F', x⟩
    have := underToEl_mapElements (X.flip.map θ) c x
    change (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ F' ⋙
        underToEl (X.flip.obj m) c ((X.flip.map θ).app c x) =
      (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ (F' ⋙ underToEl (X.flip.obj n) c x) ⋙
        NatTrans.mapElements (X.flip.map θ)
    rw [← this]
    rfl

def cowedgeGN : Cowedge (homotopyColimitKernel X) :=
  Cowedge.mk (diagonal (grothendieckNerves X)) (leg X) (by
    intro i j f
    ext n ⟨F', x⟩
    have := underMap_underToEl (X.flip.obj n) f x
    change (F' ⋙ Under.map f) ⋙ underToEl (X.flip.obj n) i x =
      F' ⋙ underToEl (X.flip.obj n) j ((X.flip.obj n).map f x)
    rw [← this]
    rfl)

def liftU {n : ℕ} {F : C ⥤ Type u} (G : ComposableArrows F.Elements n) :
    Fin (n + 1) ⥤ Under (G.obj 0).1 where
  obj i := Under.mk (G.map (homOfLE (Fin.zero_le i))).val
  map {i j} g := Under.homMk (G.map g).val (by
    change (G.map _ ≫ G.map g).val = _
    rw [← G.map_comp]
    rfl)
  map_id _ := by
    apply Under.UnderMorphism.ext
    exact congrArg Subtype.val (G.map_id _)
  map_comp _ _ := by
    apply Under.UnderMorphism.ext
    exact congrArg Subtype.val (G.map_comp _ _)

lemma liftU_spec {n : ℕ} {F : C ⥤ Type u} (G : ComposableArrows F.Elements n) :
    liftU G ⋙ underToEl F (G.obj 0).1 (G.obj 0).2 = G := by
  apply elFunctorExt
  · rfl
  · intro i
    apply heq_of_eq
    exact (G.map (homOfLE (Fin.zero_le i))).property

variable {X} in
lemma cond_apply (s : Cowedge (homotopyColimitKernel X)) {c c' : C} (f : c ⟶ c')
    (n : simplexIndex) (L : ComposableArrows (Under c') n.unop.len) (y : (X.obj c).obj n) :
    (s.π c).app n (L ⋙ Under.map f, y) = (s.π c').app n (L, (X.map f).app n y) := by
  have h2 := NatTrans.congr_app (Cowedge.condition s f) n
  let p : (((homotopyColimitKernel X).obj (op c')).obj c).obj n := (L, y)
  exact congrArg (fun g => (TypeCat.Hom.hom g) p) h2

variable {X} in
def descGN (s : Cowedge (homotopyColimitKernel X)) : diagonal (grothendieckNerves X) ⟶ s.pt where
  app n := ↾(fun G => (s.π (G.obj 0).1).app n (liftU G, (G.obj 0).2))
  naturality n m θ := by
    ext G
    let Φ : Fin (m.unop.len + 1) ⥤ Fin (n.unop.len + 1) :=
      (SimplexCategory.toCat.map θ.unop).toFunctor
    let G' : ComposableArrows (X.flip.obj m).Elements m.unop.len :=
      Φ ⋙ G ⋙ NatTrans.mapElements (X.flip.map θ)
    let f : (G.obj 0).1 ⟶ (G'.obj 0).1 := (G.map (homOfLE (Fin.zero_le (Φ.obj 0)))).val
    have hL : Φ ⋙ liftU G = liftU G' ⋙ Under.map f := by
      refine underFunctorExt _ _ rfl ?_
      · intro i
        apply heq_of_eq
        change (G.map (homOfLE (Fin.zero_le (Φ.obj i)))).val =
          (G.map (homOfLE (Fin.zero_le (Φ.obj 0))) ≫
            G.map (Φ.map (homOfLE (Fin.zero_le i)))).val
        rw [← G.map_comp]
        rfl
    have hx : (X.map f).app m ((X.obj (G.obj 0).1).map θ (G.obj 0).2) = (G'.obj 0).2 := by
      rw [NatTrans.naturality_apply]
      change (X.obj _).map θ ((X.flip.obj n).map f (G.obj 0).2) = _
      have hp : (X.flip.obj n).map f (G.obj 0).2 = (G.obj (Φ.obj 0)).2 :=
        (G.map (homOfLE (Fin.zero_le (Φ.obj 0)))).property
      rw [hp]
      rfl
    change (s.π (G'.obj 0).1).app m (liftU G', (G'.obj 0).2) =
      s.pt.map θ ((s.π (G.obj 0).1).app n (liftU G, (G.obj 0).2))
    let p : (((homotopyColimitKernel X).obj (op (G.obj 0).1)).obj (G.obj 0).1).obj n :=
      (liftU G, (G.obj 0).2)
    have e1 := cond_apply s f m (liftU G') ((X.obj (G.obj 0).1).map θ (G.obj 0).2)
    have e2 := NatTrans.naturality_apply (s.π (G.obj 0).1) θ p
    calc (s.π (G'.obj 0).1).app m (liftU G', (G'.obj 0).2)
        = (s.π (G'.obj 0).1).app m (liftU G', (X.map f).app m
            ((X.obj (G.obj 0).1).map θ (G.obj 0).2)) := by rw [hx]
      _ = (s.π (G.obj 0).1).app m (liftU G' ⋙ Under.map f,
            (X.obj (G.obj 0).1).map θ (G.obj 0).2) := e1.symm
      _ = (s.π (G.obj 0).1).app m (Φ ⋙ liftU G,
            (X.obj (G.obj 0).1).map θ (G.obj 0).2) :=
          congrArg (fun L : ComposableArrows (Under (G.obj 0).1) m.unop.len =>
            (s.π (G.obj 0).1).app m (L, (X.obj (G.obj 0).1).map θ (G.obj 0).2)) hL.symm
      _ = _ := e2


def isColimitGN : IsColimit (cowedgeGN X) :=
  Multicofork.IsColimit.mk _ (fun s => descGN s)
    (by
      intro s i
      change C at i
      ext n ⟨F', x⟩
      let G := F' ⋙ underToEl (X.flip.obj n) i x
      let f : i ⟶ (F'.obj 0).right := (F'.obj 0).hom
      have hL : liftU G ⋙ Under.map f = F' := by
        refine underFunctorExt _ _ rfl ?_
        intro j
        apply heq_of_eq
        exact Under.w (F'.map (homOfLE (Fin.zero_le j)))
      change (s.π (F'.obj 0).right).app n (liftU G, (X.flip.obj n).map f x) = (s.π i).app n (F', x)
      calc (s.π (F'.obj 0).right).app n (liftU G, (X.flip.obj n).map f x)
          = (s.π i).app n (liftU G ⋙ Under.map f, x) := (cond_apply s f n (liftU G) x).symm
        _ = _ := congrArg (fun L : ComposableArrows (Under i) n.unop.len =>
            (s.π i).app n (L, x)) hL)
    (by
      intro s m hm
      ext n G
      change ComposableArrows (X.flip.obj n).Elements n.unop.len at G
      let p : (((homotopyColimitKernel X).obj (op (G.obj 0).1)).obj (G.obj 0).1).obj n :=
        (liftU G, (G.obj 0).2)
      have h := congrArg (fun g => TypeCat.Hom.hom g p) (NatTrans.congr_app (hm (G.obj 0).1) n)
      exact (congrArg (fun H => (m.app n) H) (liftU_spec G)).symm.trans h)

def hocolimIso : coend (homotopyColimitKernel X) ≅ diagonal (grothendieckNerves X) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimitGN X)

lemma ι_hocolimIso (c : C) :
    coend.ι (homotopyColimitKernel X) c ≫ (hocolimIso X).hom = leg X c :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ _

lemma ι_hocolimIso_assoc' (c : C) {Z : SSet.{u}} (g : diagonal (grothendieckNerves X) ⟶ Z) :
    coend.ι (homotopyColimitKernel X) c ≫ (hocolimIso X).hom ≫ g = leg X c ≫ g := by
  rw [← Category.assoc, ι_hocolimIso]


def psiIso : diagonal (grothendieckNerves (vertices X)) ≅ (grothendieckNerves X).obj (op ⦋0⦌) where
  hom := { app n := ↾(fun G => G), naturality := fun n m θ => rfl }
  inv := { app n := ↾(fun G => G), naturality := fun n m θ => rfl }

lemma ι_hocolimMap {Y : C ⥤ SSet.{u}} (f : X ⟶ Y) (c : C) :
    coend.ι (homotopyColimitKernel X) c ≫ homotopyColimitMap f =
      (MonoidalCategory.whiskerLeft (underNerves.obj (op c)) (f.app c) :
        ((homotopyColimitKernel X).obj (op c)).obj c ⟶ ((homotopyColimitKernel Y).obj (op c)).obj c)
        ≫ coend.ι (homotopyColimitKernel Y) c :=
  coend.ι_map _ _

lemma hocolimMap_eq' :
    homotopyColimitMap (includeVertices X) ≫ (hocolimIso X).hom =
      (hocolimIso (vertices X) ≪≫ psiIso X).hom ≫ diagonalComparison X := by
  apply coend.hom_ext
  intro c
  rw [Iso.trans_hom]
  erw [← Category.assoc, ι_hocolimMap, Category.assoc, ι_hocolimIso]
  simp only [Category.assoc]
  rw [ι_hocolimIso_assoc']
  ext n ⟨F', x⟩
  have := underToEl_mapElements (X.flip.map (fromZero n)) c x
  change F' ⋙ underToEl (X.flip.obj n) c ((X.flip.map (fromZero n)).app c x) =
    (F' ⋙ underToEl (X.flip.obj (op ⦋0⦌)) c x) ⋙ NatTrans.mapElements (X.flip.map (fromZero n))
  rw [← this]
  rfl

lemma hocolimMap_eq :
    homotopyColimitMap (includeVertices X) =
      (hocolimIso (vertices X) ≪≫ psiIso X).hom ≫ diagonalComparison X ≫ (hocolimIso X).inv := by
  have h := (Iso.eq_comp_inv (hocolimIso X)).2 (hocolimMap_eq' X)
  exact h.trans (Category.assoc _ _ _)


lemma pcm_comp {A B D : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    pathComponentsMap (f ≫ g) = pathComponentsMap g ∘ pathComponentsMap f := by
  funext q
  induction q with
  | mk x => rfl

lemma pcm_id (A : TopCat.{u}) : pathComponentsMap (𝟙 A) = id := by
  funext q
  induction q with
  | mk x => rfl

lemma pcm_iso {A B : TopCat.{u}} (e : A ≅ B) : Function.Bijective (pathComponentsMap e.hom) := by
  have h1 : pathComponentsMap e.inv ∘ pathComponentsMap e.hom = id := by
    rw [← pcm_comp, e.hom_inv_id, pcm_id]
  have h2 : pathComponentsMap e.hom ∘ pathComponentsMap e.inv = id := by
    rw [← pcm_comp, e.inv_hom_id, pcm_id]
  exact ⟨Function.LeftInverse.injective (congrFun h1), Function.RightInverse.surjective (congrFun h2)⟩

lemma bhgm_comp {A B D : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ D) (n : ℕ) (x : A) :
    basedHomotopyGroupMap (f ≫ g) n x =
      basedHomotopyGroupMap g n (f x) ∘ basedHomotopyGroupMap f n x := by
  funext q
  induction q using Quotient.inductionOn with
  | h p => rfl

lemma bhgm_id_bij {A : TopCat.{u}} (g : A ⟶ A) (hg : g = 𝟙 A) (n : ℕ) (x : A) :
    Function.Bijective (basedHomotopyGroupMap g n x) := by
  subst hg
  have : basedHomotopyGroupMap (𝟙 A) n x = id := by
    funext q
    induction q using Quotient.inductionOn with
    | h p => rfl
  rw [this]
  exact Function.bijective_id

lemma bhgm_iso {A B : TopCat.{u}} (e : A ≅ B) (n : ℕ) (x : A) :
    Function.Bijective (basedHomotopyGroupMap e.hom n x) := by
  have h1 := bhgm_id_bij (e.hom ≫ e.inv) e.hom_inv_id n x
  rw [bhgm_comp] at h1
  have h2 := bhgm_id_bij (e.inv ≫ e.hom) e.inv_hom_id n (e.hom x)
  rw [bhgm_comp] at h2
  have hx : e.inv (e.hom x) = x := by
    change (e.hom ≫ e.inv) x = x
    rw [e.hom_inv_id]; rfl
  have h3 := h2.2.of_comp
  have key : ∀ y : A, y = x → Function.Surjective (basedHomotopyGroupMap e.hom n y) →
      Function.Surjective (basedHomotopyGroupMap e.hom n x) := by
    rintro y rfl h
    exact h
  exact ⟨h1.1.of_comp, key _ hx h3⟩

lemma bhgm_transport {A B : TopCat.{u}} (g : A ⟶ B) (n : ℕ) {y x : A} (h : y = x) :
    Function.Bijective (basedHomotopyGroupMap g n y) →
      Function.Bijective (basedHomotopyGroupMap g n x) := by
  subst h; exact id

lemma bij_congr {A B : TopCat.{u}} {h h' : A ⟶ B} (e : h = h') (n : ℕ) (x : A) :
    Function.Bijective (basedHomotopyGroupMap h n x) ↔
      Function.Bijective (basedHomotopyGroupMap h' n x) := by
  subst e; rfl

lemma bij_map_comp {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) (n : ℕ) (x : SSet.toTop.obj A) :
    Function.Bijective (basedHomotopyGroupMap (SSet.toTop.map (f ≫ g)) n x) ↔
      Function.Bijective (basedHomotopyGroupMap (SSet.toTop.map g) n (SSet.toTop.map f x) ∘
        basedHomotopyGroupMap (SSet.toTop.map f) n x) := by
  rw [bij_congr (SSet.toTop.map_comp f g), bhgm_comp]

lemma we_iso_comp {A B D : SSet.{u}} (e : A ≅ B) (g : B ⟶ D) :
    isWeakEquivalence (e.hom ≫ g) ↔ isWeakEquivalence g := by
  let E := SSet.toTop.mapIso e
  unfold isWeakEquivalence
  simp only [Functor.map_comp, pcm_comp]
  have hE : Function.Bijective (pathComponentsMap (SSet.toTop.map e.hom)) := pcm_iso E
  rw [Function.Bijective.of_comp_iff _ hE]
  apply and_congr_right
  intro _
  constructor
  · intro hn n hn0 y
    have h1 := (bij_map_comp _ _ n _).1 (hn n hn0 (E.inv y))
    have h2 := (Function.Bijective.of_comp_iff _ (bhgm_iso E n (E.inv y))).1 h1
    have hy : E.hom (E.inv y) = y := by
      change (E.inv ≫ E.hom) y = y
      rw [E.inv_hom_id]; rfl
    exact bhgm_transport _ n hy h2
  · intro hn n hn0 y
    exact (bij_map_comp _ _ n _).2
      ((Function.Bijective.of_comp_iff _ (bhgm_iso E n y)).2 (hn n hn0 _))

lemma we_comp_iso {A B D : SSet.{u}} (g : A ⟶ B) (e : B ≅ D) :
    isWeakEquivalence (g ≫ e.hom) ↔ isWeakEquivalence g := by
  let E := SSet.toTop.mapIso e
  unfold isWeakEquivalence
  simp only [Functor.map_comp, pcm_comp]
  have hE : Function.Bijective (pathComponentsMap (SSet.toTop.map e.hom)) := pcm_iso E
  rw [Function.Bijective.of_comp_iff' hE]
  apply and_congr_right
  intro _
  constructor
  · intro hn n hn0 y
    exact (Function.Bijective.of_comp_iff' (bhgm_iso E n _) _).1
      ((bij_map_comp _ _ n _).1 (hn n hn0 y))
  · intro hn n hn0 y
    exact (bij_map_comp _ _ n _).2
      ((Function.Bijective.of_comp_iff' (bhgm_iso E n _) _).2 (hn n hn0 y))

theorem solution_aux {C : Type u} [SmallCategory C] (X : C ⥤ SSet.{u})
    (_ : ∀ c, SSet.KanComplex (X.obj c)) :
    isWeakEquivalence (homotopyColimitMap (includeVertices X)) ↔
      isWeakEquivalence (diagonalComparison X) := by
  have h := hocolimMap_eq X
  rw [h]
  exact (we_iso_comp (hocolimIso (vertices X) ≪≫ psiIso X)
    (diagonalComparison X ≫ (hocolimIso X).inv)).trans
    (we_comp_iso (diagonalComparison X) (hocolimIso X).symm)

end OMA.P188261
end

theorem OMA.solution : type_of% @OMA.S_mo_188261.main := fun X hX =>
  OMA.P188261.solution_aux X hX
