import OMAStatements.S_mo_445166

open OMA.S_mo_445166

namespace OMA.P_mo_445166

universe u

/-! ### Helper lemmas for `PshHom` and `PshIso` -/

private lemma pshHom_ext {C : SmallCat.{u}} {F G : Psh C} {α β : PshHom F G}
    (h : ∀ (X : C.Obj) (x : F.obj X), α.app X x = β.app X x) : α = β := by
  cases α with
  | mk a₁ n₁ =>
    cases β with
    | mk a₂ n₂ =>
      have ha : a₁ = a₂ := funext fun X => funext fun x => h X x
      subst ha
      rfl

private lemma pshHom_id_comp {C : SmallCat.{u}} {F G : Psh C} (α : PshHom F G) :
    PshHom.comp (PshHom.id G) α = α := rfl

private lemma pshHom_comp_id {C : SmallCat.{u}} {F G : Psh C} (α : PshHom F G) :
    PshHom.comp α (PshHom.id F) = α := rfl

private lemma pshHom_comp_assoc {C : SmallCat.{u}} {F G H K : Psh C}
    (γ : PshHom H K) (β : PshHom G H) (α : PshHom F G) :
    PshHom.comp (PshHom.comp γ β) α = PshHom.comp γ (PshHom.comp β α) := rfl

private def pshAdjComp {C D E : SmallCat.{u}}
    {L₁ : PshFunctor C D} {R₁ : PshFunctor D C} (adj₁ : PshAdjunction L₁ R₁)
    {L₂ : PshFunctor D E} {R₂ : PshFunctor E D} (adj₂ : PshAdjunction L₂ R₂) :
    PshAdjunction (PshFunctor.comp L₂ L₁) (PshFunctor.comp R₁ R₂) where
  homEquivTo α := adj₁.homEquivTo (adj₂.homEquivTo α)
  homEquivInv β := adj₂.homEquivInv (adj₁.homEquivInv β)
  left_inv α := (congrArg adj₂.homEquivInv (adj₁.left_inv (adj₂.homEquivTo α))).trans (adj₂.left_inv α)
  right_inv β := (congrArg adj₁.homEquivTo (adj₂.right_inv (adj₁.homEquivInv β))).trans (adj₁.right_inv β)
  naturality_left u α :=
    (congrArg adj₁.homEquivTo (adj₂.naturality_left (L₁.map u) α)).trans
      (adj₁.naturality_left u (adj₂.homEquivTo α))
  naturality_right v α :=
    (congrArg adj₁.homEquivTo (adj₂.naturality_right v α)).trans
      (adj₁.naturality_right (R₂.map v) (adj₂.homEquivTo α))

private def pshAdjId (C : SmallCat.{u}) :
    PshAdjunction (PshFunctor.id C) (PshFunctor.id C) where
  homEquivTo α := α
  homEquivInv β := β
  left_inv _ := rfl
  right_inv _ := rfl
  naturality_left _ _ := rfl
  naturality_right _ _ := rfl

/-- Uniqueness of left adjoints: given `L₁ ⊣ R₁`, `L₂ ⊣ R₂`, and `R₁ ≅ R₂`, we get `L₁ ≅ L₂`. -/
private def leftAdjUnique {C D : SmallCat.{u}}
    {L₁ L₂ : PshFunctor C D} {R₁ R₂ : PshFunctor D C}
    (adj₁ : PshAdjunction L₁ R₁) (adj₂ : PshAdjunction L₂ R₂)
    (e : PshNatIso R₁ R₂) : PshNatIso L₁ L₂ where
  app F :=
    let toH : PshHom (L₁.obj F) (L₂.obj F) :=
      adj₁.homEquivInv (PshHom.comp (e.app (L₂.obj F)).invHom (adj₂.homEquivTo (PshHom.id (L₂.obj F))))
    let invH : PshHom (L₂.obj F) (L₁.obj F) :=
      adj₂.homEquivInv (PshHom.comp (e.app (L₁.obj F)).toHom (adj₁.homEquivTo (PshHom.id (L₁.obj F))))
    { toHom := toH
      invHom := invH
      left_inv := by
        have h : adj₁.homEquivTo (PshHom.comp invH toH) = adj₁.homEquivTo (PshHom.id (L₁.obj F)) := by
          rw [adj₁.naturality_right, adj₁.right_inv]
          have h1 : PshHom.comp (R₁.map invH) (e.app (L₂.obj F)).invHom =
              PshHom.comp (e.app (L₁.obj F)).invHom (R₂.map invH) := by
            have hn := e.naturality invH
            have h2 := congrArg (fun x => PshHom.comp (e.app (L₁.obj F)).invHom (PshHom.comp x (e.app (L₂.obj F)).invHom)) hn
            simp only [pshHom_comp_assoc] at h2
            rw [← pshHom_comp_assoc (e.app (L₁.obj F)).invHom (e.app (L₁.obj F)).toHom,
              (e.app (L₁.obj F)).left_inv, pshHom_id_comp,
              (e.app (L₂.obj F)).right_inv, pshHom_comp_id] at h2
            exact h2
          rw [← pshHom_comp_assoc, h1, pshHom_comp_assoc]
          have h2 : PshHom.comp (R₂.map invH) (adj₂.homEquivTo (PshHom.id (L₂.obj F))) =
              adj₂.homEquivTo invH := by
            rw [← adj₂.naturality_right, pshHom_comp_id]
          rw [h2, adj₂.right_inv, ← pshHom_comp_assoc, (e.app (L₁.obj F)).left_inv, pshHom_id_comp]
        calc PshHom.comp invH toH = adj₁.homEquivInv (adj₁.homEquivTo (PshHom.comp invH toH)) :=
              (adj₁.left_inv _).symm
          _ = adj₁.homEquivInv (adj₁.homEquivTo (PshHom.id (L₁.obj F))) := congrArg adj₁.homEquivInv h
          _ = PshHom.id (L₁.obj F) := adj₁.left_inv _
      right_inv := by
        have h : adj₂.homEquivTo (PshHom.comp toH invH) = adj₂.homEquivTo (PshHom.id (L₂.obj F)) := by
          rw [adj₂.naturality_right, adj₂.right_inv]
          rw [← pshHom_comp_assoc, ← e.naturality toH, pshHom_comp_assoc]
          have h2 : PshHom.comp (R₁.map toH) (adj₁.homEquivTo (PshHom.id (L₁.obj F))) =
              adj₁.homEquivTo toH := by
            rw [← adj₁.naturality_right, pshHom_comp_id]
          rw [h2, adj₁.right_inv, ← pshHom_comp_assoc, (e.app (L₂.obj F)).right_inv, pshHom_id_comp]
        calc PshHom.comp toH invH = adj₂.homEquivInv (adj₂.homEquivTo (PshHom.comp toH invH)) :=
              (adj₂.left_inv _).symm
          _ = adj₂.homEquivInv (adj₂.homEquivTo (PshHom.id (L₂.obj F))) := congrArg adj₂.homEquivInv h
          _ = PshHom.id (L₂.obj F) := adj₂.left_inv _ }
  naturality {F G} α := by
    have h : adj₁.homEquivTo (PshHom.comp
        (adj₁.homEquivInv (PshHom.comp (e.app (L₂.obj G)).invHom (adj₂.homEquivTo (PshHom.id (L₂.obj G)))))
        (L₁.map α)) =
      adj₁.homEquivTo (PshHom.comp (L₂.map α)
        (adj₁.homEquivInv (PshHom.comp (e.app (L₂.obj F)).invHom (adj₂.homEquivTo (PshHom.id (L₂.obj F)))))) := by
      rw [adj₁.naturality_left, adj₁.right_inv, adj₁.naturality_right, adj₁.right_inv]
      have h1 : PshHom.comp (R₁.map (L₂.map α)) (e.app (L₂.obj F)).invHom =
          PshHom.comp (e.app (L₂.obj G)).invHom (R₂.map (L₂.map α)) := by
        have hn := e.naturality (L₂.map α)
        have h2 := congrArg (fun x => PshHom.comp (e.app (L₂.obj G)).invHom (PshHom.comp x (e.app (L₂.obj F)).invHom)) hn
        simp only [pshHom_comp_assoc] at h2
        rw [← pshHom_comp_assoc (e.app (L₂.obj G)).invHom (e.app (L₂.obj G)).toHom,
          (e.app (L₂.obj G)).left_inv, pshHom_id_comp,
          (e.app (L₂.obj F)).right_inv, pshHom_comp_id] at h2
        exact h2
      rw [← pshHom_comp_assoc, h1, pshHom_comp_assoc, pshHom_comp_assoc]
      rw [← adj₂.naturality_right, pshHom_comp_id]
      rw [← pshHom_id_comp (L₂.map α), adj₂.naturality_left]
    calc _ = adj₁.homEquivInv (adj₁.homEquivTo _) := (adj₁.left_inv _).symm
      _ = adj₁.homEquivInv (adj₁.homEquivTo _) := congrArg adj₁.homEquivInv h
      _ = _ := adj₁.left_inv _

/-- Uniqueness of right adjoints: given `L ⊣ R₁` and `L ⊣ R₂`, we get `R₁ ≅ R₂`. -/
private def rightAdjUnique {C D : SmallCat.{u}}
    {L : PshFunctor C D} {R₁ R₂ : PshFunctor D C}
    (adj₁ : PshAdjunction L R₁) (adj₂ : PshAdjunction L R₂) : PshNatIso R₁ R₂ where
  app G :=
    let toH : PshHom (R₁.obj G) (R₂.obj G) :=
      adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G)))
    let invH : PshHom (R₂.obj G) (R₁.obj G) :=
      adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G)))
    { toHom := toH
      invHom := invH
      left_inv := by
        rw [← adj₁.naturality_left]
        have h : PshHom.comp (adj₂.homEquivInv (PshHom.id (R₂.obj G))) (L.map toH) =
            adj₁.homEquivInv (PshHom.id (R₁.obj G)) := by
          have h2 : adj₂.homEquivTo (PshHom.comp (adj₂.homEquivInv (PshHom.id (R₂.obj G))) (L.map toH)) =
              adj₂.homEquivTo (adj₁.homEquivInv (PshHom.id (R₁.obj G))) := by
            rw [adj₂.naturality_left, adj₂.right_inv, pshHom_id_comp]
          calc _ = adj₂.homEquivInv (adj₂.homEquivTo _) := (adj₂.left_inv _).symm
            _ = adj₂.homEquivInv (adj₂.homEquivTo _) := congrArg adj₂.homEquivInv h2
            _ = _ := adj₂.left_inv _
        rw [h, adj₁.right_inv]
      right_inv := by
        rw [← adj₂.naturality_left]
        have h : PshHom.comp (adj₁.homEquivInv (PshHom.id (R₁.obj G))) (L.map invH) =
            adj₂.homEquivInv (PshHom.id (R₂.obj G)) := by
          have h2 : adj₁.homEquivTo (PshHom.comp (adj₁.homEquivInv (PshHom.id (R₁.obj G))) (L.map invH)) =
              adj₁.homEquivTo (adj₂.homEquivInv (PshHom.id (R₂.obj G))) := by
            rw [adj₁.naturality_left, adj₁.right_inv, pshHom_id_comp]
          calc _ = adj₁.homEquivInv (adj₁.homEquivTo _) := (adj₁.left_inv _).symm
            _ = adj₁.homEquivInv (adj₁.homEquivTo _) := congrArg adj₁.homEquivInv h2
            _ = _ := adj₁.left_inv _
        rw [h, adj₂.right_inv] }
  naturality {G₁ G₂} v := by
    rw [← adj₂.naturality_left, ← adj₂.naturality_right]
    congr 1
    have h : adj₁.homEquivTo (PshHom.comp (adj₁.homEquivInv (PshHom.id (R₁.obj G₂))) (L.map (R₁.map v))) =
        adj₁.homEquivTo (PshHom.comp v (adj₁.homEquivInv (PshHom.id (R₁.obj G₁)))) := by
      rw [adj₁.naturality_left, adj₁.right_inv, pshHom_id_comp,
        adj₁.naturality_right, adj₁.right_inv, pshHom_comp_id]
    calc _ = adj₁.homEquivInv (adj₁.homEquivTo _) := (adj₁.left_inv _).symm
      _ = adj₁.homEquivInv (adj₁.homEquivTo _) := congrArg adj₁.homEquivInv h
      _ = _ := adj₁.left_inv _

private def pshNatIsoRefl {C D : SmallCat.{u}} (Φ : PshFunctor C D) : PshNatIso Φ Φ where
  app F := ⟨PshHom.id (Φ.obj F), PshHom.id (Φ.obj F), rfl, rfl⟩
  naturality _ := rfl

/-! ### Part 1: Triple adjunction `f_! ⊣ f^* ⊣ f_*` and functoriality -/

private def adjLanPullback {C D : SmallCat.{u}} (f : CatFunctor C D) :
    PshAdjunction (pshLan f) (pshPullback f) where
  homEquivTo {F G} α :=
    { app := fun c x => α.app (f.obj c) (Quot.mk (LanRel f F (f.obj c)) ⟨c, (D.id (f.obj c), x)⟩)
      naturality := fun {c₁ c₂} u x => by
        have hrel : LanRel f F (f.obj c₁) ⟨c₁, (D.id (f.obj c₁), F.map u x)⟩
            ⟨c₂, (D.comp (f.map u) (D.id (f.obj c₁)), x)⟩ :=
          LanRel.step u (D.id (f.obj c₁)) x
        have hq : Quot.mk (LanRel f F (f.obj c₁)) ⟨c₁, (D.id (f.obj c₁), F.map u x)⟩ =
            Quot.mk (LanRel f F (f.obj c₁)) ⟨c₂, (D.comp (D.id (f.obj c₂)) (f.map u), x)⟩ := by
          rw [D.id_comp]
          have h := Quot.sound hrel
          rw [D.comp_id] at h
          exact h
        rw [hq]
        exact α.naturality (f.map u) (Quot.mk (LanRel f F (f.obj c₂)) ⟨c₂, (D.id (f.obj c₂), x)⟩) }
  homEquivInv {F G} β :=
    { app := fun d =>
        Quot.lift (fun r => G.map r.2.1 (β.app r.1 r.2.2))
          (by
            intro a b hab
            cases hab with
            | step u h x =>
              exact (congrArg (G.map h) (β.naturality u x)).trans (G.map_comp (f.map u) h (β.app _ x)).symm)
      naturality := fun {d₁ d₂} w q => by
        induction q using Quot.ind with
        | _ r =>
          exact G.map_comp r.2.1 w (β.app r.1 r.2.2) }
  left_inv {F G} α := by
    apply pshHom_ext
    intro d q
    induction q using Quot.ind with
    | _ r =>
      have hnat := α.naturality r.2.1 (Quot.mk (LanRel f F (f.obj r.1)) ⟨r.1, (D.id (f.obj r.1), r.2.2)⟩)
      exact hnat.symm.trans (congrArg (α.app d) (by
        change Quot.mk (LanRel f F d) ⟨r.1, (D.comp (D.id (f.obj r.1)) r.2.1, r.2.2)⟩ =
          Quot.mk (LanRel f F d) r
        rw [D.id_comp]))
  right_inv {F G} β := by
    apply pshHom_ext
    intro c x
    dsimp [pshPullback]
    rw [G.map_id]
  naturality_left _ _ := rfl
  naturality_right _ _ := rfl

private def adjPullbackRan {C D : SmallCat.{u}} (f : CatFunctor C D) :
    PshAdjunction (pshPullback f) (pshRan f) where
  homEquivTo {F G} α :=
    { app := fun d y =>
        { app := fun c h => α.app c (F.map h y)
          naturality := fun {c₁ c₂} u h =>
            (congrArg (α.app c₁) (F.map_comp h (f.map u) y)).trans (α.naturality u (F.map h y)) }
      naturality := fun {d₁ d₂} w y => by
        apply pshHom_ext
        intro c h
        exact congrArg (α.app c) (F.map_comp w h y).symm }
  homEquivInv {F G} β :=
    { app := fun c x => (β.app (f.obj c) x).app c (D.id (f.obj c))
      naturality := fun {c₁ c₂} u x => by
        dsimp [pshPullback]
        have hn := congrArg (fun η => η.app c₁ (D.id (f.obj c₁))) (β.naturality (f.map u) x)
        dsimp [pshRan, PshHom.comp, pshPullback, yonedaMap] at hn
        rw [D.comp_id] at hn
        rw [hn]
        have hnat := (β.app (f.obj c₂) x).naturality u (D.id (f.obj c₂))
        dsimp [pshPullback, yoneda] at hnat
        rw [D.id_comp] at hnat
        exact hnat }
  left_inv {F G} α := by
    apply pshHom_ext
    intro c x
    exact congrArg (α.app c) (F.map_id (f.obj c) x)
  right_inv {F G} β := by
    apply pshHom_ext
    intro d y
    apply pshHom_ext
    intro c h
    have hn := congrArg (fun η => η.app c (D.id (f.obj c))) (β.naturality h y)
    exact hn.trans (congrArg ((β.app d y).app c) (D.comp_id h))
  naturality_left u α := by
    apply pshHom_ext
    intro d y
    apply pshHom_ext
    intro c h
    exact congrArg (α.app c) (u.naturality h y)
  naturality_right _ _ := rfl

private theorem part1_triple_and_functoriality :
    (∀ {C D : SmallCat.{u}} (f : CatFunctor C D),
        Nonempty (PshAdjunction (pshLan f) (pshPullback f)) ∧
        Nonempty (PshAdjunction (pshPullback f) (pshRan f))) ∧
     (∀ C : SmallCat.{u},
        pshPullback (CatFunctor.id C) = PshFunctor.id C ∧
        Nonempty (PshNatIso (pshLan (CatFunctor.id C)) (PshFunctor.id C)) ∧
        Nonempty (PshNatIso (pshRan (CatFunctor.id C)) (PshFunctor.id C))) ∧
     (∀ {C D E : SmallCat.{u}} (g : CatFunctor D E) (f : CatFunctor C D),
        pshPullback (CatFunctor.comp g f) = PshFunctor.comp (pshPullback f) (pshPullback g) ∧
        Nonempty (PshNatIso (pshLan (CatFunctor.comp g f))
          (PshFunctor.comp (pshLan g) (pshLan f))) ∧
        Nonempty (PshNatIso (pshRan (CatFunctor.comp g f))
          (PshFunctor.comp (pshRan g) (pshRan f)))) := by
  refine ⟨fun f => ⟨⟨adjLanPullback f⟩, ⟨adjPullbackRan f⟩⟩, fun C => ⟨rfl, ?_, ?_⟩, fun g f => ⟨rfl, ?_, ?_⟩⟩
  · exact ⟨leftAdjUnique (adjLanPullback (CatFunctor.id C)) (pshAdjId C) (pshNatIsoRefl (PshFunctor.id C))⟩
  · exact ⟨rightAdjUnique (adjPullbackRan (CatFunctor.id C)) (pshAdjId C)⟩
  · exact ⟨leftAdjUnique (adjLanPullback (CatFunctor.comp g f))
      (pshAdjComp (adjLanPullback f) (adjLanPullback g))
      (pshNatIsoRefl (PshFunctor.comp (pshPullback f) (pshPullback g)))⟩
  · exact ⟨rightAdjUnique (adjPullbackRan (CatFunctor.comp g f))
      (pshAdjComp (adjPullbackRan g) (adjPullbackRan f))⟩

/-! ### Part 2: Universal property of `Psh (C × D)` as `Psh C ⊗ Psh D` in `Pr^L` -/

private abbrev ExtRaw {C D E : SmallCat.{u}}
    (B : CatToPshFunctor (ProdCat C D) E) (F : Psh (ProdCat C D)) (e : E.Obj) : Type u :=
  Σ p : (ProdCat C D).Obj, (B.obj p).obj e × F.obj p

private inductive ExtRel {C D E : SmallCat.{u}}
    (B : CatToPshFunctor (ProdCat C D) E) (F : Psh (ProdCat C D)) (e : E.Obj) :
    ExtRaw B F e → ExtRaw B F e → Prop where
  | step : ∀ {p₁ p₂ : (ProdCat C D).Obj} (m : (ProdCat C D).Hom p₁ p₂)
      (b : (B.obj p₁).obj e) (x : F.obj p₂),
      ExtRel B F e ⟨p₁, (b, F.map m x)⟩ ⟨p₂, ((B.map m).app e b, x)⟩

private def extLeftFun {C D E : SmallCat.{u}}
    (B : CatToPshFunctor (ProdCat C D) E) : PshFunctor (ProdCat C D) E where
  obj F :=
    { obj := fun e => Quot (ExtRel B F e)
      map := fun {e₁ e₂} w =>
        Quot.lift (fun r => Quot.mk (ExtRel B F e₁) ⟨r.1, ((B.obj r.1).map w r.2.1, r.2.2)⟩)
          (by
            intro a b hab
            cases hab with
            | step m b x =>
              dsimp
              rw [← (B.map m).naturality w b]
              exact Quot.sound (ExtRel.step m ((B.obj _).map w b) x))
      map_id := fun e q => by
        induction q using Quot.ind with
        | _ r =>
          change Quot.mk (ExtRel B F e) ⟨r.1, ((B.obj r.1).map (E.id e) r.2.1, r.2.2)⟩ =
            Quot.mk (ExtRel B F e) r
          rw [(B.obj r.1).map_id]
      map_comp := fun g₁ g₂ q => by
        induction q using Quot.ind with
        | _ r =>
          change Quot.mk (ExtRel B F _) ⟨r.1, ((B.obj r.1).map (E.comp g₁ g₂) r.2.1, r.2.2)⟩ =
            Quot.mk (ExtRel B F _) ⟨r.1, ((B.obj r.1).map g₂ ((B.obj r.1).map g₁ r.2.1), r.2.2)⟩
          rw [(B.obj r.1).map_comp] }
  map {F G} α :=
    { app := fun e =>
        Quot.lift (fun r => Quot.mk (ExtRel B G e) ⟨r.1, (r.2.1, α.app r.1 r.2.2)⟩)
          (by
            intro a b hab
            cases hab with
            | step m b x =>
              dsimp
              rw [α.naturality m x]
              exact Quot.sound (ExtRel.step m b (α.app _ x)))
      naturality := fun _ q => by
        induction q using Quot.ind with
        | _ r => rfl }
  map_id F := by
    apply pshHom_ext
    intro e q
    induction q using Quot.ind with
    | _ r => rfl
  map_comp β α := by
    apply pshHom_ext
    intro e q
    induction q using Quot.ind with
    | _ r => rfl

private def extRightFun {C D E : SmallCat.{u}}
    (B : CatToPshFunctor (ProdCat C D) E) : PshFunctor E (ProdCat C D) where
  obj G :=
    { obj := fun p => PshHom (B.obj p) G
      map := fun m η => PshHom.comp η (B.map m)
      map_id := fun p η => by
        rw [B.map_id, pshHom_comp_id]
      map_comp := fun g f η => by
        rw [B.map_comp, pshHom_comp_assoc] }
  map α :=
    { app := fun _ η => PshHom.comp α η
      naturality := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private def extAdj {C D E : SmallCat.{u}}
    (B : CatToPshFunctor (ProdCat C D) E) :
    PshAdjunction (extLeftFun B) (extRightFun B) where
  homEquivTo {F G} α :=
    { app := fun p x =>
        { app := fun e b => α.app e (Quot.mk (ExtRel B F e) ⟨p, (b, x)⟩)
          naturality := fun w b => α.naturality w (Quot.mk (ExtRel B F _) ⟨p, (b, x)⟩) }
      naturality := fun {p₁ p₂} m x => by
        apply pshHom_ext
        intro e b
        dsimp [extRightFun, PshHom.comp]
        exact congrArg (α.app e) (Quot.sound (ExtRel.step m b x)) }
  homEquivInv {F G} β :=
    { app := fun e =>
        Quot.lift (fun r => (β.app r.1 r.2.2).app e r.2.1)
          (by
            intro a b hab
            cases hab with
            | step m b x =>
              dsimp
              exact congrArg (fun η => η.app e b) (β.naturality m x))
      naturality := fun {e₁ e₂} w q => by
        induction q using Quot.ind with
        | _ r =>
          dsimp [extLeftFun]
          exact (β.app r.1 r.2.2).naturality w r.2.1 }
  left_inv {F G} α := by
    apply pshHom_ext
    intro e q
    induction q using Quot.ind with
    | _ r => rfl
  right_inv {F G} β := by
    apply pshHom_ext
    intro p x
    apply pshHom_ext
    intro e b
    rfl
  naturality_left _ _ := rfl
  naturality_right _ _ := rfl

private def yonedaEquivTo {C D : SmallCat.{u}} (F : Psh (ProdCat C D))
    (p : (ProdCat C D).Obj) (x : F.obj p) :
    PshHom (extProd (yoneda C p.1) (yoneda D p.2)) F where
  app _ m := F.map m x
  naturality u m := F.map_comp m u x

private def yonedaEquivInv {C D : SmallCat.{u}} (F : Psh (ProdCat C D))
    (p : (ProdCat C D).Obj) (η : PshHom (extProd (yoneda C p.1) (yoneda D p.2)) F) :
    F.obj p :=
  η.app p (C.id p.1, D.id p.2)

private lemma yoneda_left_inv {C D : SmallCat.{u}} (F : Psh (ProdCat C D))
    (p : (ProdCat C D).Obj) (x : F.obj p) :
    yonedaEquivInv F p (yonedaEquivTo F p x) = x :=
  F.map_id p x

private lemma yoneda_right_inv {C D : SmallCat.{u}} (F : Psh (ProdCat C D))
    (p : (ProdCat C D).Obj) (η : PshHom (extProd (yoneda C p.1) (yoneda D p.2)) F) :
    yonedaEquivTo F p (yonedaEquivInv F p η) = η := by
  apply pshHom_ext
  intro q m
  dsimp [yonedaEquivTo, yonedaEquivInv]
  rw [← η.naturality m (C.id p.1, D.id p.2)]
  dsimp [extProd, yoneda]
  rw [C.id_comp, D.id_comp]
  rfl

private theorem part2_tensor_universal (C D E : SmallCat.{u}) :
    PshTensorUniversal C D E := by
  constructor
  · intro B
    refine ⟨⟨extLeftFun B, extRightFun B, extAdj B⟩, fun p => ?_, ?_⟩
    · refine
        { toHom :=
            { app := fun e =>
                Quot.lift (fun r => (B.map r.2.2).app e r.2.1)
                  (by
                    intro a b hab
                    cases hab with
                    | step m b h =>
                      dsimp [extProd, yoneda]
                      have hc := congrArg (fun η => η.app e b) (B.map_comp h m)
                      exact hc)
              naturality := fun {e₁ e₂} w q => by
                induction q using Quot.ind with
                | _ r =>
                  dsimp [extLeftFun]
                  exact (B.map r.2.2).naturality w r.2.1 }
          invHom :=
            { app := fun e b =>
                Quot.mk (ExtRel B (extProd (yoneda C p.1) (yoneda D p.2)) e)
                  ⟨p, (b, (C.id p.1, D.id p.2))⟩
              naturality := fun _ _ => rfl }
          left_inv := by
            apply pshHom_ext
            intro e q
            induction q using Quot.ind with
            | _ r =>
              dsimp [PshHom.comp]
              have h := Quot.sound (ExtRel.step (B := B) (F := extProd (yoneda C p.1) (yoneda D p.2))
                (e := e) r.2.2 r.2.1 (C.id p.1, D.id p.2))
              dsimp [extProd, yoneda] at h
              rw [C.id_comp, D.id_comp] at h
              exact h.symm
          right_inv := by
            apply pshHom_ext
            intro e b
            dsimp [PshHom.comp]
            exact congrArg (fun η => η.app e b) (B.map_id p) }
    · intro p q m
      apply pshHom_ext
      intro e r
      induction r using Quot.ind with
      | _ s =>
        dsimp [PshHom.comp, extLeftFun, extProdMap, yonedaMap]
        exact congrArg (fun η => η.app e s.2.1) (B.map_comp m s.2.2)
  · intro M₁ M₂ _ ⟨e0, he⟩
    let e : ∀ p : (ProdCat C D).Obj,
        PshIso (M₁.leftFun.obj (extProd (yoneda C p.1) (yoneda D p.2)))
          (M₂.leftFun.obj (extProd (yoneda C p.1) (yoneda D p.2))) := e0
    -- Build natural iso M₁.rightAdj ≅ M₂.rightAdj via Yoneda + adjunctions + e
    let rIso : PshNatIso M₁.rightAdj M₂.rightAdj :=
      { app := fun G =>
          { toHom :=
              { app := fun p x =>
                  yonedaEquivInv (M₂.rightAdj.obj G) p
                    (M₂.adj.homEquivTo
                      (PshHom.comp (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G) p x))
                        (e p).invHom))
                naturality := fun {p₁ p₂} m x => by
                  have h1 : yonedaEquivTo (M₁.rightAdj.obj G) p₁ ((M₁.rightAdj.obj G).map m x) =
                      PshHom.comp (yonedaEquivTo (M₁.rightAdj.obj G) p₂ x)
                        (extProdMap (yonedaMap m.1) (yonedaMap m.2)) := by
                    apply pshHom_ext
                    intro q h
                    dsimp [yonedaEquivTo, PshHom.comp, extProdMap, yonedaMap]
                    exact ((M₁.rightAdj.obj G).map_comp m h x).symm
                  rw [h1]
                  have h2 : M₁.adj.homEquivInv (PshHom.comp (yonedaEquivTo (M₁.rightAdj.obj G) p₂ x)
                        (extProdMap (yonedaMap m.1) (yonedaMap m.2))) =
                      PshHom.comp (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G) p₂ x))
                        (M₁.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2))) := by
                    have h3 : M₁.adj.homEquivTo (PshHom.comp (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G) p₂ x))
                          (M₁.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2)))) =
                        PshHom.comp (yonedaEquivTo (M₁.rightAdj.obj G) p₂ x)
                          (extProdMap (yonedaMap m.1) (yonedaMap m.2)) := by
                      rw [M₁.adj.naturality_left, M₁.adj.right_inv]
                    calc _ = M₁.adj.homEquivInv (M₁.adj.homEquivTo _) := congrArg M₁.adj.homEquivInv h3.symm
                      _ = _ := M₁.adj.left_inv _
                  rw [h2, pshHom_comp_assoc]
                  have he_inv : PshHom.comp (M₁.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2))) (e p₁).invHom =
                      PshHom.comp (e p₂).invHom (M₂.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2))) := by
                    have hn := he m
                    dsimp [restrictExtYoneda] at hn
                    have h3 := congrArg (fun u => PshHom.comp (e p₂).invHom (PshHom.comp u (e p₁).invHom)) hn
                    simp only [pshHom_comp_assoc] at h3
                    rw [← pshHom_comp_assoc (e p₂).invHom (e p₂).toHom,
                      (e p₂).left_inv, pshHom_id_comp,
                      (e p₁).right_inv, pshHom_comp_id] at h3
                    exact h3
                  rw [he_inv, ← pshHom_comp_assoc, M₂.adj.naturality_left]
                  dsimp [yonedaEquivInv, PshHom.comp, extProdMap, yonedaMap]
                  rw [C.comp_id, D.comp_id]
                  have hnat := (M₂.adj.homEquivTo
                    (PshHom.comp (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G) p₂ x))
                      (e p₂).invHom)).naturality m (C.id p₂.1, D.id p₂.2)
                  dsimp [extProd, yoneda] at hnat
                  rw [C.id_comp, D.id_comp] at hnat
                  exact hnat }
            invHom :=
              { app := fun p x =>
                  yonedaEquivInv (M₁.rightAdj.obj G) p
                    (M₁.adj.homEquivTo
                      (PshHom.comp (M₂.adj.homEquivInv (yonedaEquivTo (M₂.rightAdj.obj G) p x))
                        (e p).toHom))
                naturality := fun {p₁ p₂} m x => by
                  have h1 : yonedaEquivTo (M₂.rightAdj.obj G) p₁ ((M₂.rightAdj.obj G).map m x) =
                      PshHom.comp (yonedaEquivTo (M₂.rightAdj.obj G) p₂ x)
                        (extProdMap (yonedaMap m.1) (yonedaMap m.2)) := by
                    apply pshHom_ext
                    intro q h
                    dsimp [yonedaEquivTo, PshHom.comp, extProdMap, yonedaMap]
                    exact ((M₂.rightAdj.obj G).map_comp m h x).symm
                  rw [h1]
                  have h2 : M₂.adj.homEquivInv (PshHom.comp (yonedaEquivTo (M₂.rightAdj.obj G) p₂ x)
                        (extProdMap (yonedaMap m.1) (yonedaMap m.2))) =
                      PshHom.comp (M₂.adj.homEquivInv (yonedaEquivTo (M₂.rightAdj.obj G) p₂ x))
                        (M₂.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2))) := by
                    have h3 : M₂.adj.homEquivTo (PshHom.comp (M₂.adj.homEquivInv (yonedaEquivTo (M₂.rightAdj.obj G) p₂ x))
                          (M₂.leftFun.map (extProdMap (yonedaMap m.1) (yonedaMap m.2)))) =
                        PshHom.comp (yonedaEquivTo (M₂.rightAdj.obj G) p₂ x)
                          (extProdMap (yonedaMap m.1) (yonedaMap m.2)) := by
                      rw [M₂.adj.naturality_left, M₂.adj.right_inv]
                    calc _ = M₂.adj.homEquivInv (M₂.adj.homEquivTo _) := congrArg M₂.adj.homEquivInv h3.symm
                      _ = _ := M₂.adj.left_inv _
                  rw [h2, pshHom_comp_assoc]
                  have hn := he m
                  dsimp [restrictExtYoneda] at hn
                  rw [← hn, ← pshHom_comp_assoc, M₁.adj.naturality_left]
                  dsimp [yonedaEquivInv, PshHom.comp, extProdMap, yonedaMap]
                  rw [C.comp_id, D.comp_id]
                  have hnat := (M₁.adj.homEquivTo
                    (PshHom.comp (M₂.adj.homEquivInv (yonedaEquivTo (M₂.rightAdj.obj G) p₂ x))
                      (e p₂).toHom)).naturality m (C.id p₂.1, D.id p₂.2)
                  dsimp [extProd, yoneda] at hnat
                  rw [C.id_comp, D.id_comp] at hnat
                  exact hnat }
            left_inv := by
              apply pshHom_ext
              intro p x
              change yonedaEquivInv (M₁.rightAdj.obj G) p
                (M₁.adj.homEquivTo
                  (PshHom.comp (M₂.adj.homEquivInv (yonedaEquivTo (M₂.rightAdj.obj G) p
                    (yonedaEquivInv (M₂.rightAdj.obj G) p
                      (M₂.adj.homEquivTo
                        (PshHom.comp (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G) p x))
                          (e p).invHom)))))
                    (e p).toHom)) = x
              rw [yoneda_right_inv, M₂.adj.left_inv, pshHom_comp_assoc,
                (e p).left_inv, pshHom_comp_id, M₁.adj.right_inv, yoneda_left_inv]
            right_inv := by
              apply pshHom_ext
              intro p x
              change yonedaEquivInv (M₂.rightAdj.obj G) p
                (M₂.adj.homEquivTo
                  (PshHom.comp (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G) p
                    (yonedaEquivInv (M₁.rightAdj.obj G) p
                      (M₁.adj.homEquivTo
                        (PshHom.comp (M₂.adj.homEquivInv (yonedaEquivTo (M₂.rightAdj.obj G) p x))
                          (e p).toHom)))))
                    (e p).invHom)) = x
              rw [yoneda_right_inv, M₁.adj.left_inv, pshHom_comp_assoc,
                (e p).right_inv, pshHom_comp_id, M₂.adj.right_inv, yoneda_left_inv] }
        naturality := fun {G₁ G₂} v => by
          apply pshHom_ext
          intro p x
          change yonedaEquivInv (M₂.rightAdj.obj G₂) p
            (M₂.adj.homEquivTo
              (PshHom.comp (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G₂) p ((M₁.rightAdj.map v).app p x)))
                (e p).invHom)) =
            (M₂.rightAdj.map v).app p (yonedaEquivInv (M₂.rightAdj.obj G₁) p
              (M₂.adj.homEquivTo
                (PshHom.comp (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G₁) p x))
                  (e p).invHom)))
          have h1 : yonedaEquivTo (M₁.rightAdj.obj G₂) p ((M₁.rightAdj.map v).app p x) =
              PshHom.comp (M₁.rightAdj.map v) (yonedaEquivTo (M₁.rightAdj.obj G₁) p x) := by
            apply pshHom_ext
            intro q m
            dsimp [yonedaEquivTo, PshHom.comp]
            exact ((M₁.rightAdj.map v).naturality m x).symm
          rw [h1]
          have h2 : M₁.adj.homEquivInv (PshHom.comp (M₁.rightAdj.map v) (yonedaEquivTo (M₁.rightAdj.obj G₁) p x)) =
              PshHom.comp v (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G₁) p x)) := by
            have h3 : M₁.adj.homEquivTo (PshHom.comp v (M₁.adj.homEquivInv (yonedaEquivTo (M₁.rightAdj.obj G₁) p x))) =
                PshHom.comp (M₁.rightAdj.map v) (yonedaEquivTo (M₁.rightAdj.obj G₁) p x) := by
              rw [M₁.adj.naturality_right, M₁.adj.right_inv]
            calc _ = M₁.adj.homEquivInv (M₁.adj.homEquivTo _) := congrArg M₁.adj.homEquivInv h3.symm
              _ = _ := M₁.adj.left_inv _
          rw [h2, pshHom_comp_assoc, M₂.adj.naturality_right]
          rfl }
    exact ⟨leftAdjUnique M₁.adj M₂.adj rIso⟩

/-! ### Part 3: Strong symmetric monoidal structure on `P^*` and Mac Lane coherence -/

private theorem part3_pullback_symmetric_monoidal :
    (∀ {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D')
        (F' : Psh C') (G' : Psh D'),
        (pshPullback (CatFunctor.prod f g)).obj (extProd F' G') =
        extProd ((pshPullback f).obj F') ((pshPullback g).obj G')) ∧
     (∀ {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D')
        {F₁ F₂ : Psh C'} {G₁ G₂ : Psh D'} (α : PshHom F₁ F₂) (β : PshHom G₁ G₂),
        (pshPullback (CatFunctor.prod f g)).map (extProdMap α β) =
        extProdMap ((pshPullback f).map α) ((pshPullback g).map β)) ∧
     (∀ {A B C D : SmallCat.{u}} (F : Psh A) (G : Psh B) (H : Psh C) (K : Psh D)
        (a : A.Obj) (b : B.Obj) (c : C.Obj) (d : D.Obj)
        (x : (((extProd (extProd (extProd F G) H) K).obj (((a, b), c), d)))),
        (extAssocIso F G (extProd H K)).toHom.app ((a, b), (c, d))
          ((extAssocIso (extProd F G) H K).toHom.app (((a, b), c), d) x) =
        (extProdMap (PshHom.id F) (extAssocIso G H K).toHom).app (a, ((b, c), d))
          ((extAssocIso F (extProd G H) K).toHom.app ((a, (b, c)), d)
            ((extProdMap (extAssocIso F G H).toHom (PshHom.id K)).app (((a, b), c), d) x))) ∧
     (∀ {A B : SmallCat.{u}} (F : Psh A) (G : Psh B) (a : A.Obj) (b : B.Obj)
        (x : (extProd (extProd F (yoneda UnitCat.{u} PUnit.unit)) G).obj ((a, PUnit.unit), b)),
        (extProdMap (extRightUnitorIso F).toHom (PshHom.id G)).app ((a, PUnit.unit), b) x =
        (extProdMap (PshHom.id F) (extLeftUnitorIso G).toHom).app (a, (PUnit.unit, b))
          ((extAssocIso F (yoneda UnitCat.{u} PUnit.unit) G).toHom.app ((a, PUnit.unit), b) x)) ∧
     (∀ {A B : SmallCat.{u}} (F : Psh A) (G : Psh B) (a : A.Obj) (b : B.Obj)
        (x : (extProd F G).obj (a, b)),
        (extSwapIso G F).toHom.app (b, a) ((extSwapIso F G).toHom.app (a, b) x) = x) ∧
     (∀ {A B C : SmallCat.{u}} (F : Psh A) (G : Psh B) (H : Psh C)
        (a : A.Obj) (b : B.Obj) (c : C.Obj)
        (x : (extProd (extProd F G) H).obj ((a, b), c)),
        (extAssocIso G H F).toHom.app ((b, c), a)
          ((extSwapIso F (extProd G H)).toHom.app (a, (b, c))
            ((extAssocIso F G H).toHom.app ((a, b), c) x)) =
        (extProdMap (PshHom.id G) (extSwapIso F H).toHom).app (b, (a, c))
          ((extAssocIso G F H).toHom.app ((b, a), c)
            ((extProdMap (extSwapIso F G).toHom (PshHom.id H)).app ((a, b), c) x))) :=
  ⟨fun _ _ _ _ => rfl, fun {_ _ _ _} _ _ {_ _ _ _} _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl,
   fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-! ### Part 4: Strong symmetric monoidal structure on `P_(!)` -/

private def lanProdIso {C C' D D' : SmallCat.{u}}
    (f : CatFunctor C C') (g : CatFunctor D D') (F : Psh C) (G : Psh D) :
    PshIso ((pshLan (CatFunctor.prod f g)).obj (extProd F G))
      (extProd ((pshLan f).obj F) ((pshLan g).obj G)) where
  toHom :=
    { app := fun p =>
        Quot.lift (fun r =>
            (Quot.mk (LanRel f F p.1) ⟨r.1.1, (r.2.1.1, r.2.2.1)⟩,
             Quot.mk (LanRel g G p.2) ⟨r.1.2, (r.2.1.2, r.2.2.2)⟩))
          (by
            intro a b hab
            cases hab with
            | step u h x =>
              exact Prod.ext
                (Quot.sound (LanRel.step u.1 h.1 x.1))
                (Quot.sound (LanRel.step u.2 h.2 x.2)))
      naturality := fun _ q => by
        induction q using Quot.ind with
        | _ r => rfl }
  invHom :=
    { app := fun p xy =>
        Quot.lift
          (fun r₁ =>
            Quot.lift
              (fun r₂ =>
                Quot.mk (LanRel (CatFunctor.prod f g) (extProd F G) p)
                  ⟨(r₁.1, r₂.1), ((r₁.2.1, r₂.2.1), (r₁.2.2, r₂.2.2))⟩)
              (by
                intro a₂ b₂ h₂
                cases h₂ with
                | step u₂ h₂ x₂ =>
                  have hst := Quot.sound (LanRel.step (f := CatFunctor.prod f g) (F := extProd F G) (d := p)
                    (c₁ := (r₁.1, _)) (c₂ := (r₁.1, _))
                    (C.id r₁.1, u₂) (r₁.2.1, h₂) (r₁.2.2, x₂))
                  dsimp [extProd, CatFunctor.prod] at hst
                  rw [F.map_id, f.map_id, C'.id_comp] at hst
                  exact hst)
              xy.2)
          (by
            intro a₁ b₁ h₁
            cases h₁ with
            | step u₁ h₁ x₁ =>
              induction xy.2 using Quot.ind with
              | _ r₂ =>
                have hst := Quot.sound (LanRel.step (f := CatFunctor.prod f g) (F := extProd F G) (d := p)
                  (c₁ := (_, r₂.1)) (c₂ := (_, r₂.1))
                  (u₁, D.id r₂.1) (h₁, r₂.2.1) (x₁, r₂.2.2))
                dsimp [extProd, CatFunctor.prod] at hst
                rw [G.map_id, g.map_id, D'.id_comp] at hst
                exact hst)
          xy.1
      naturality := fun _ xy => by
        rcases xy with ⟨q₁, q₂⟩
        induction q₁ using Quot.ind with
        | _ r₁ =>
          induction q₂ using Quot.ind with
          | _ r₂ => rfl }
  left_inv := by
    apply pshHom_ext
    intro p q
    induction q using Quot.ind with
    | _ r => rfl
  right_inv := by
    apply pshHom_ext
    intro p xy
    rcases xy with ⟨q₁, q₂⟩
    induction q₁ using Quot.ind with
    | _ r₁ =>
      induction q₂ using Quot.ind with
      | _ r₂ => rfl

private theorem part4_lan_symmetric_monoidal :
    (∀ {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D'),
        ∃ μ : ∀ (F : Psh C) (G : Psh D),
          PshIso ((pshLan (CatFunctor.prod f g)).obj (extProd F G))
            (extProd ((pshLan f).obj F) ((pshLan g).obj G)),
        ∀ {F₁ F₂ : Psh C} {G₁ G₂ : Psh D} (α : PshHom F₁ F₂) (β : PshHom G₁ G₂),
          PshHom.comp (μ F₂ G₂).toHom ((pshLan (CatFunctor.prod f g)).map (extProdMap α β)) =
          PshHom.comp (extProdMap ((pshLan f).map α) ((pshLan g).map β)) (μ F₁ G₁).toHom) ∧
     (∀ {C : SmallCat.{u}} (F : Psh C),
        Nonempty (PshIso ((pshLan (prodLeftUnitor C)).obj
          (extProd (yoneda UnitCat.{u} PUnit.unit) F)) F)) ∧
     (∀ {C D : SmallCat.{u}} (F : Psh C) (G : Psh D),
        Nonempty (PshIso ((pshLan (prodSwap C D)).obj (extProd F G)) (extProd G F))) := by
  refine ⟨fun f g => ⟨lanProdIso f g, fun α β => ?_⟩, fun {C} F => ⟨?_⟩, fun {C D} F G => ⟨?_⟩⟩
  · apply pshHom_ext
    intro p q
    induction q using Quot.ind with
    | _ r => rfl
  · refine
      { toHom :=
          { app := fun c =>
              Quot.lift (fun r => F.map r.2.1 r.2.2.2)
                (by
                  intro a b hab
                  cases hab with
                  | step u h x =>
                    dsimp [extProd, prodLeftUnitor]
                    exact (F.map_comp u.2 h x.2).symm)
            naturality := fun w q => by
              induction q using Quot.ind with
              | _ r =>
                dsimp [pshLan]
                exact F.map_comp r.2.1 w r.2.2.2 }
        invHom :=
          { app := fun c x =>
              Quot.mk (LanRel (prodLeftUnitor C) (extProd (yoneda UnitCat.{u} PUnit.unit) F) c)
                ⟨(PUnit.unit, c), (C.id c, (PUnit.unit, x))⟩
            naturality := fun {c₁ c₂} w x => by
              dsimp [pshLan]
              have h := Quot.sound (LanRel.step (f := prodLeftUnitor C)
                (F := extProd (yoneda UnitCat.{u} PUnit.unit) F) (d := c₁)
                (c₁ := (PUnit.unit, c₁)) (c₂ := (PUnit.unit, c₂))
                (PUnit.unit, w) (C.id c₁) (PUnit.unit, x))
              dsimp [extProd, prodLeftUnitor] at h
              rw [C.comp_id] at h
              exact h.trans (congrArg (fun k => Quot.mk (LanRel (prodLeftUnitor C)
                (extProd (yoneda UnitCat.{u} PUnit.unit) F) c₁)
                ⟨(PUnit.unit, c₂), (k, (PUnit.unit, x))⟩) (C.id_comp w).symm) }
        left_inv := by
          apply pshHom_ext
          intro c q
          induction q using Quot.ind with
          | _ r =>
            dsimp [PshHom.comp]
            have h := Quot.sound (LanRel.step (f := prodLeftUnitor C)
              (F := extProd (yoneda UnitCat.{u} PUnit.unit) F) (d := c)
              (c₁ := (PUnit.unit, c)) (c₂ := r.1)
              (PUnit.unit, r.2.1) (C.id c) (PUnit.unit, r.2.2.2))
            dsimp [extProd, prodLeftUnitor] at h
            rw [C.comp_id] at h
            exact h
        right_inv := by
          apply pshHom_ext
          intro c x
          dsimp [PshHom.comp]
          exact F.map_id c x }
  · refine
      { toHom :=
          { app := fun p =>
              Quot.lift (fun r => (G.map r.2.1.1 r.2.2.2, F.map r.2.1.2 r.2.2.1))
                (by
                  intro a b hab
                  cases hab with
                  | step u h x =>
                    dsimp [extProd, prodSwap]
                    exact Prod.ext (G.map_comp u.2 h.1 x.2).symm (F.map_comp u.1 h.2 x.1).symm)
            naturality := fun w q => by
              induction q using Quot.ind with
              | _ r =>
                dsimp [pshLan, extProd]
                exact Prod.ext (G.map_comp r.2.1.1 w.1 r.2.2.2) (F.map_comp r.2.1.2 w.2 r.2.2.1) }
        invHom :=
          { app := fun p xy =>
              Quot.mk (LanRel (prodSwap C D) (extProd F G) p)
                ⟨(p.2, p.1), ((D.id p.1, C.id p.2), (xy.2, xy.1))⟩
            naturality := fun {p₁ p₂} w xy => by
              dsimp [pshLan, extProd]
              have h := Quot.sound (LanRel.step (f := prodSwap C D) (F := extProd F G) (d := p₁)
                (c₁ := (p₁.2, p₁.1)) (c₂ := (p₂.2, p₂.1))
                (w.2, w.1) (D.id p₁.1, C.id p₁.2) (xy.2, xy.1))
              dsimp [extProd, prodSwap] at h
              rw [D.comp_id, C.comp_id] at h
              exact h.trans (congrArg (fun k => Quot.mk (LanRel (prodSwap C D) (extProd F G) p₁)
                ⟨(p₂.2, p₂.1), (k, (xy.2, xy.1))⟩) (Prod.ext (D.id_comp w.1).symm (C.id_comp w.2).symm)) }
        left_inv := by
          apply pshHom_ext
          intro p q
          induction q using Quot.ind with
          | _ r =>
            dsimp [PshHom.comp]
            have h := Quot.sound (LanRel.step (f := prodSwap C D) (F := extProd F G) (d := p)
              (c₁ := (p.2, p.1)) (c₂ := r.1)
              (r.2.1.2, r.2.1.1) (D.id p.1, C.id p.2) (r.2.2.1, r.2.2.2))
            dsimp [extProd, prodSwap] at h
            rw [D.comp_id, C.comp_id] at h
            exact h
        right_inv := by
          apply pshHom_ext
          intro p xy
          dsimp [PshHom.comp]
          exact Prod.ext (G.map_id p.1 xy.1) (F.map_id p.2 xy.2) }

/-! ### Part 5: `P_(*)` lax comparison and non-strongness counterexample -/

private def ranLaxComp {C C' D D' : SmallCat.{u}}
    (f : CatFunctor C C') (g : CatFunctor D D') (F : Psh C) (G : Psh D) :
    PshHom (extProd ((pshRan f).obj F) ((pshRan g).obj G))
      ((pshRan (CatFunctor.prod f g)).obj (extProd F G)) where
  app _ η :=
    { app := fun q m => (η.1.app q.1 m.1, η.2.app q.2 m.2)
      naturality := fun u m =>
        Prod.ext (η.1.naturality u.1 m.1) (η.2.naturality u.2 m.2) }
  naturality _ _ := rfl

private theorem part5_ran_lax_and_counterexample :
    (∀ {C C' D D' : SmallCat.{u}} (f : CatFunctor C C') (g : CatFunctor D D'),
        ∃ ρ : ∀ (F : Psh C) (G : Psh D),
          PshHom (extProd ((pshRan f).obj F) ((pshRan g).obj G))
            ((pshRan (CatFunctor.prod f g)).obj (extProd F G)),
        ∀ {F₁ F₂ : Psh C} {G₁ G₂ : Psh D} (α : PshHom F₁ F₂) (β : PshHom G₁ G₂),
          PshHom.comp ((pshRan (CatFunctor.prod f g)).map (extProdMap α β)) (ρ F₁ G₁) =
          PshHom.comp (ρ F₂ G₂) (extProdMap ((pshRan f).map α) ((pshRan g).map β))) ∧
     (∀ {C D : SmallCat.{u}} (f : CatFunctor C D),
        ∃ M : PrRMor C D, M.rightFun = pshRan f ∧ M.leftAdj = pshPullback f) ∧
     ¬ Nonempty (PshIso
        (extProd ((pshRan emptyToUnit.{u}).obj (emptyPsh EmptyCat.{u}))
          ((pshRan (CatFunctor.id UnitCat.{u})).obj (emptyPsh UnitCat.{u})))
        ((pshRan (CatFunctor.prod emptyToUnit.{u} (CatFunctor.id UnitCat.{u}))).obj
          (extProd (emptyPsh EmptyCat.{u}) (emptyPsh UnitCat.{u})))) := by
  refine ⟨fun f g => ⟨ranLaxComp f g, fun _ _ => rfl⟩,
    fun f => ⟨⟨pshRan f, pshPullback f, adjPullbackRan f⟩, rfl, rfl⟩, ?_⟩
  rintro ⟨iso⟩
  let rhsElem : ((pshRan (CatFunctor.prod emptyToUnit.{u} (CatFunctor.id UnitCat.{u}))).obj
      (extProd (emptyPsh EmptyCat.{u}) (emptyPsh UnitCat.{u}))).obj (PUnit.unit, PUnit.unit) :=
    { app := fun p _ => PEmpty.elim p.1
      naturality := fun {p _} _ _ => PEmpty.elim p.1 }
  let lhsElem := iso.invHom.app (PUnit.unit, PUnit.unit) rhsElem
  exact PEmpty.elim (lhsElem.2.app PUnit.unit PUnit.unit)

end OMA.P_mo_445166

theorem OMA.solution : type_of% @OMA.S_mo_445166.main :=
  ⟨OMA.P_mo_445166.part1_triple_and_functoriality,
   OMA.P_mo_445166.part2_tensor_universal,
   OMA.P_mo_445166.part3_pullback_symmetric_monoidal,
   OMA.P_mo_445166.part4_lan_symmetric_monoidal,
   OMA.P_mo_445166.part5_ran_lax_and_counterexample⟩
