import OMAStatements.S_mo_234550
import Mathlib
-- Credit: @pankajarm

namespace OMA.X209w5b

open OMA.S_mo_234550

universe u

/-! Part 1: thinness via Cantor -/

theorem thin (C : CatObj.{u}) (HC : HasSmallColimits C) {A B : C.Obj}
    (f g : C.Hom A B) : f = g := by
  classical
  by_contra hfg
  let I := Σ X : C.Obj, Σ Y : C.Obj, C.Hom X Y
  let K := HC.coprod (fun _ : I => A)
  let χ : Set I → I := fun s => ⟨K.obj, B, K.desc (fun i => if i ∈ s then f else g)⟩
  apply Function.cantor_injective χ
  intro s t hst
  have h2 := (Sigma.mk.inj_iff.mp hst).2
  have h3 := (Sigma.mk.inj_iff.mp (eq_of_heq h2)).2
  have h0 := eq_of_heq h3
  ext i
  have h1 := congrArg (fun m => C.comp m (K.inl i)) h0
  simp only [K.fac] at h1
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all

section P1

variable {QCat MCat : CatObj.{u}} (HQ : HasSmallColimits QCat) (ι : FunctorObj QCat MCat)

/-- the coproduct defining the coherator -/
def QK (X : MCat.Obj) :=
  HQ.coprod (fun p : Σ A : QCat.Obj, MCat.Hom (ι.mapObj A) X => p.1)

/-- the coherator functor -/
def QF : FunctorObj MCat QCat where
  mapObj X := (QK HQ ι X).obj
  mapHom {X Y} k := (QK HQ ι X).desc (fun p => (QK HQ ι Y).inl ⟨p.1, MCat.comp k p.2⟩)
  map_id _ := thin _ HQ _ _
  map_comp _ _ := thin _ HQ _ _

/-- the adjunction -/
def adjQ (Hι : PreservesColimits ι HQ) : Adjunction ι (QF HQ ι) where
  homEquiv {A X} f := (QK HQ ι X).inl ⟨A, f⟩
  homEquivInv {A X} g := MCat.comp
    (Hι.presCoprod (fun p : Σ A : QCat.Obj, MCat.Hom (ι.mapObj A) X => p.1)
      (fun p => p.2)).1 (ι.mapHom g)
  left_inv {A X} f := (Hι.presCoprod
      (fun p : Σ A : QCat.Obj, MCat.Hom (ι.mapObj A) X => p.1) (fun p => p.2)).2.1 ⟨A, f⟩
  right_inv _ := thin _ HQ _ _
  nat_left _ _ := thin _ HQ _ _
  nat_right _ _ := thin _ HQ _ _

theorem part1 : (∀ (QCat MCat : CatObj.{u}) (HQ : HasSmallColimits QCat)
       (G : GeneratingSetData QCat HQ) (CW : CoWellPoweredData QCat)
       (ι : FunctorObj QCat MCat) (Hι : PreservesColimits ι HQ),
      ∃ (Q : FunctorObj MCat QCat) (_ : Adjunction ι Q),
        (∀ (Q' : FunctorObj MCat QCat), Adjunction ι Q' → Nonempty (NatIso Q Q')) ∧
        (IsFullFaithful ι → Nonempty (NatIso (idFunctor QCat) (compFunctor Q ι)))) := by
  intro QCat MCat HQ _ _ ι Hι
  refine ⟨QF HQ ι, adjQ HQ ι Hι, ?_, ?_⟩
  · intro Q' adj'
    exact ⟨⟨fun X => ⟨(QK HQ ι X).desc (fun p => adj'.homEquiv p.2),
      (QK HQ ι X).inl ⟨Q'.mapObj X, adj'.homEquivInv (QCat.id _)⟩,
      thin _ HQ _ _, thin _ HQ _ _⟩, fun _ => thin _ HQ _ _⟩⟩
  · intro hff
    exact ⟨⟨fun A => ⟨(QK HQ ι (ι.mapObj A)).inl ⟨A, MCat.id _⟩,
      (QK HQ ι (ι.mapObj A)).desc (fun p => Classical.choose (hff p.2)),
      thin _ HQ _ _, thin _ HQ _ _⟩, fun _ => thin _ HQ _ _⟩⟩

end P1

/-! Part 3 -/

section P3

variable {χ C : CatObj.{u}}

theorem cart_id (p : FunctorObj χ C) (X : χ.Obj) : IsCartesian p (χ.id X) := by
  intro Z ψ h hh
  refine ⟨ψ, ?_, χ.id_comp ψ, fun u' _ hu2 => ?_⟩
  · rw [← hh, p.map_id, C.id_comp]
  · rw [χ.id_comp] at hu2; exact hu2

theorem cart_comp (p : FunctorObj χ C) {X Y Z : χ.Obj} {φ : χ.Hom X Y} {φ' : χ.Hom Y Z}
    (hφ : IsCartesian p φ) (hφ' : IsCartesian p φ') : IsCartesian p (χ.comp φ' φ) := by
  intro W ψ h hh
  rw [p.map_comp, C.assoc] at hh
  obtain ⟨u', hu'1, hu'2, hu'3⟩ := hφ' ψ (C.comp (p.mapHom φ) h) hh
  obtain ⟨u, hu1, hu2, hu3⟩ := hφ u' h hu'1.symm
  refine ⟨u, hu1, ?_, ?_⟩
  · rw [χ.assoc, hu2, hu'2]
  · intro v hv1 hv2
    apply hu3 v hv1
    apply hu'3
    · rw [p.map_comp, hv1]
    · rw [← χ.assoc]; exact hv2

theorem famEq {V : C.Obj} (J : Type u) (W Xs : J → C.Obj) (w : ∀ j, C.Hom (W j) V)
    (φs : ∀ j, C.Hom (Xs j) V) (hEq : ∀ j, Xs j = W j)
    (hc : ∀ j, C.comp (φs j) (cast (congrArg (C.Hom (W j)) (hEq j).symm) (C.id (W j))) = w j) :
    (⟨J, Xs, φs⟩ : CoverFam C V) = ⟨J, W, w⟩ := by
  have : Xs = W := funext hEq
  subst this
  have : φs = w := by
    funext j
    rw [← hc j, cast_eq, C.comp_id]
  subst this
  rfl

theorem castHom {Xo W' Y' : C.Obj} (hEq : Xo = W') (φ' : C.Hom Xo Y') (w' : C.Hom W' Y')
    (hc : C.comp φ' (cast (congrArg (C.Hom W') hEq.symm) (C.id W')) = w') :
    ∃ c : C.Hom Xo W', C.comp w' c = φ' := by
  subst hEq
  rw [cast_eq, C.comp_id] at hc
  exact ⟨C.id _, by rw [← hc, C.comp_id]⟩

/-- inherited site -/
def Sχ (S : GrothSite C) (F : FibredCat C) : GrothSite F.total where
  IsCover 𝒰 := InheritedCover S F 𝒰
  id_cover X := by
    refine ⟨fun _ => cart_id _ _, ?_⟩
    show S.IsCover ⟨PUnit, fun _ => F.proj.mapObj X, fun _ => F.proj.mapHom (F.total.id X)⟩
    simp only [F.proj.map_id]
    exact S.id_cover _
  pb_cover := by
    intro U V f 𝒰 h𝒰
    obtain ⟨𝒲, h𝒲, hlift⟩ := S.pb_cover (F.proj.mapHom f) _ h𝒰.2
    refine ⟨⟨𝒲.Idx, fun j => (F.cartLift V (𝒲.mor j)).1,
      fun j => (F.cartLift V (𝒲.mor j)).2.1⟩,
      ⟨fun j => (F.cartLift V (𝒲.mor j)).2.2.2.1, ?_⟩, ?_⟩
    · show S.IsCover ⟨𝒲.Idx, fun j => F.proj.mapObj (F.cartLift V (𝒲.mor j)).1,
        fun j => F.proj.mapHom (F.cartLift V (𝒲.mor j)).2.1⟩
      rw [famEq 𝒲.Idx 𝒲.dom _ 𝒲.mor _ (fun j => (F.cartLift V (𝒲.mor j)).2.2.1)
        (fun j => (F.cartLift V (𝒲.mor j)).2.2.2.2)]
      exact h𝒲
    · intro j
      obtain ⟨i, g', hg'⟩ := hlift j
      obtain ⟨c, hc⟩ := castHom (F.cartLift V (𝒲.mor j)).2.2.1 _ _
        (F.cartLift V (𝒲.mor j)).2.2.2.2
      obtain ⟨u, _, hu2, _⟩ := h𝒰.1 i (F.total.comp f (F.cartLift V (𝒲.mor j)).2.1)
        (C.comp g' c) (by
          rw [F.proj.map_comp, ← C.assoc, ← hg', C.assoc, hc])
      exact ⟨i, u, hu2.symm⟩
  trans_cover := by
    intro U 𝒰 h𝒰 𝒱 h𝒱
    refine ⟨fun p => cart_comp _ ((h𝒱 p.1).1 p.2) (h𝒰.1 p.1), ?_⟩
    show S.IsCover ⟨Σ i : 𝒰.Idx, (𝒱 i).Idx, fun p => F.proj.mapObj ((𝒱 p.1).dom p.2),
      fun p => F.proj.mapHom (F.total.comp (𝒰.mor p.1) ((𝒱 p.1).mor p.2))⟩
    simp only [F.proj.map_comp]
    exact S.trans_cover _ h𝒰.2 (fun i => ⟨(𝒱 i).Idx, fun j => F.proj.mapObj ((𝒱 i).dom j),
      fun j => F.proj.mapHom ((𝒱 i).mor j)⟩) (fun i => (h𝒱 i).2)

/-- pulled back structure sheaf -/
def Oχ (F : FibredCat C) (O : RingPresheaf C) : RingPresheaf F.total where
  ring X := O.ring (F.proj.mapObj X)
  res φ := O.res (F.proj.mapHom φ)
  res_id U x := by rw [F.proj.map_id]; exact O.res_id _ x
  res_comp f g x := by rw [F.proj.map_comp]; exact O.res_comp _ _ x

theorem part3 : (∀ (C : CatObj.{u}) (S : GrothSite C) (F : FibredCat C) (O : RingPresheaf C),
      ∃ (Sχ : GrothSite F.total) (Oχ : RingPresheaf F.total),
        (∀ (X : F.total.Obj) (𝒰 : CoverFam F.total X),
          Sχ.IsCover 𝒰 ↔ InheritedCover S F 𝒰) ∧
        (∀ (X : F.total.Obj) (𝒰 : CoverFam F.total X), Sχ.IsCover 𝒰 →
          S.IsCover ⟨𝒰.Idx, fun i => F.proj.mapObj (𝒰.dom i), fun i => F.proj.mapHom (𝒰.mor i)⟩) ∧
        (∀ (X : F.total.Obj) (𝒰 : CoverFam C (F.proj.mapObj X)), S.IsCover 𝒰 →
          ∃ (𝒱 : CoverFam F.total X), Sχ.IsCover 𝒱 ∧
            ∀ j : 𝒱.Idx, ∃ (i : 𝒰.Idx) (g : C.Hom (F.proj.mapObj (𝒱.dom j)) (𝒰.dom i)),
              F.proj.mapHom (𝒱.mor j) = C.comp (𝒰.mor i) g) ∧
        (∃ hring : ∀ X, Oχ.ring X = O.ring (F.proj.mapObj X),
          ∀ {X Y : F.total.Obj} (φ : F.total.Hom X Y) (a : (Oχ.ring Y).Carrier),
            cast (congrArg CommRingObj.Carrier (hring X)) ((Oχ.res φ).toFun a) =
            (O.res (F.proj.mapHom φ)).toFun (cast (congrArg CommRingObj.Carrier (hring Y)) a))) := by
  intro C S F O
  refine ⟨Sχ S F, Oχ F O, fun _ _ => Iff.rfl, fun _ _ h => h.2, ?_, ⟨fun _ => rfl, ?_⟩⟩
  · intro X 𝒰 h𝒰
    refine ⟨⟨𝒰.Idx, fun j => (F.cartLift X (𝒰.mor j)).1,
      fun j => (F.cartLift X (𝒰.mor j)).2.1⟩,
      ⟨fun j => (F.cartLift X (𝒰.mor j)).2.2.2.1, ?_⟩, ?_⟩
    · show S.IsCover ⟨𝒰.Idx, fun j => F.proj.mapObj (F.cartLift X (𝒰.mor j)).1,
        fun j => F.proj.mapHom (F.cartLift X (𝒰.mor j)).2.1⟩
      rw [famEq 𝒰.Idx 𝒰.dom _ 𝒰.mor _ (fun j => (F.cartLift X (𝒰.mor j)).2.2.1)
        (fun j => (F.cartLift X (𝒰.mor j)).2.2.2.2)]
      exact h𝒰
    · intro j
      obtain ⟨c, hc⟩ := castHom (F.cartLift X (𝒰.mor j)).2.2.1 _ _
        (F.cartLift X (𝒰.mor j)).2.2.2.2
      exact ⟨j, c, hc.symm⟩
  · intro X Y φ a
    rfl

end P3

/-! Part 2 -/

section P2

variable {C D E : CatObj.{u}}

theorem adj_inv_natA {L : FunctorObj C D} {R : FunctorObj D C} (adj : Adjunction L R)
    {A B : C.Obj} {X : D.Obj} (g : C.Hom B (R.mapObj X)) (h : C.Hom A B) :
    adj.homEquivInv (C.comp g h) = D.comp (adj.homEquivInv g) (L.mapHom h) := by
  conv_lhs => rw [← adj.right_inv g]
  rw [← adj.nat_left, adj.left_inv]

theorem adj_inv_natX {L : FunctorObj C D} {R : FunctorObj D C} (adj : Adjunction L R)
    {A : C.Obj} {X Y : D.Obj} (k : D.Hom X Y) (g : C.Hom A (R.mapObj X)) :
    adj.homEquivInv (C.comp (R.mapHom k) g) = D.comp k (adj.homEquivInv g) := by
  conv_lhs => rw [← adj.right_inv g]
  rw [← adj.nat_right, adj.left_inv]

/-- symmetric iso -/
def isoSymm' {X Y : C.Obj} (i : IsoObj C X Y) : IsoObj C Y X :=
  ⟨i.invHom, i.toHom, i.to_inv, i.inv_to⟩

theorem assoc_swap {W X X' Y Z : C.Obj} (a : C.Hom Y Z) (b : C.Hom X Y) (c : C.Hom W X)
    (d : C.Hom X' Y) (e : C.Hom W X') (hh : C.comp b c = C.comp d e) :
    C.comp (C.comp a b) c = C.comp (C.comp a d) e := by
  rw [C.assoc, hh, C.assoc]

theorem iso_cancel_left {A B Z : C.Obj} (i : IsoObj C A B) {f f' : C.Hom Z A}
    (h : C.comp i.toHom f = C.comp i.toHom f') : f = f' := by
  have := congrArg (C.comp i.invHom) h
  rwa [← C.assoc, ← C.assoc, i.inv_to, C.id_comp, C.id_comp] at this

theorem iso_cancel_right {A B Z : C.Obj} (i : IsoObj C A B) {f f' : C.Hom B Z}
    (h : C.comp f i.toHom = C.comp f' i.toHom) : f = f' := by
  have := congrArg (fun m => C.comp m i.invHom) h
  simp only [C.assoc, i.to_inv, C.comp_id] at this
  exact this

theorem iso_aux3 {A B W : C.Obj} (i : IsoObj C A B) (g : C.Hom B W) :
    C.comp (C.comp g i.toHom) i.invHom = g := by
  rw [C.assoc, i.to_inv, C.comp_id]

theorem iso_aux1 {A B W : C.Obj} (i : IsoObj C A B) (g : C.Hom A W) :
    C.comp (C.comp g i.invHom) i.toHom = g := by
  rw [C.assoc, i.inv_to, C.comp_id]

theorem iso_aux2 {A B W V : C.Obj} (i : IsoObj C A B) (b : C.Hom A W) (a : C.Hom W V) :
    C.comp (C.comp a (C.comp b i.invHom)) i.toHom = C.comp a b := by
  rw [C.assoc, C.assoc, i.inv_to, C.comp_id]

theorem natIso_inv_nat {F G : FunctorObj C D} (θ : NatIso F G) {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (θ.app Y).invHom (G.mapHom f) = D.comp (F.mapHom f) (θ.app X).invHom := by
  refine iso_cancel_right (θ.app X) ?_
  show D.comp (D.comp (θ.app Y).invHom (G.mapHom f)) (θ.app X).toHom =
    D.comp (D.comp (F.mapHom f) (θ.app X).invHom) (θ.app X).toHom
  rw [iso_aux1, D.assoc, ← θ.natural f, ← D.assoc, (θ.app Y).inv_to, D.id_comp]

theorem natIso_of_bij {R R' : FunctorObj D C}
    (fn : ∀ {A : C.Obj} {X : D.Obj}, C.Hom A (R.mapObj X) → C.Hom A (R'.mapObj X))
    (inv : ∀ {A : C.Obj} {X : D.Obj}, C.Hom A (R'.mapObj X) → C.Hom A (R.mapObj X))
    (hl : ∀ {A : C.Obj} {X : D.Obj} (g : C.Hom A (R.mapObj X)), inv (fn g) = g)
    (hr : ∀ {A : C.Obj} {X : D.Obj} (g : C.Hom A (R'.mapObj X)), fn (inv g) = g)
    (hA : ∀ {A B : C.Obj} {X : D.Obj} (g : C.Hom B (R.mapObj X)) (h : C.Hom A B),
      fn (C.comp g h) = C.comp (fn g) h)
    (hX : ∀ {A : C.Obj} {X Y : D.Obj} (k : D.Hom X Y) (g : C.Hom A (R.mapObj X)),
      fn (C.comp (R.mapHom k) g) = C.comp (R'.mapHom k) (fn g)) :
    Nonempty (NatIso R R') := by
  have hIA : ∀ {A B : C.Obj} {X : D.Obj} (g : C.Hom B (R'.mapObj X)) (h : C.Hom A B),
      inv (C.comp g h) = C.comp (inv g) h := by
    intro A B X g h
    conv_lhs => rw [← hr g, ← hA, hl]
  refine ⟨⟨fun X => ⟨fn (C.id _), inv (C.id _), ?_, ?_⟩, ?_⟩⟩
  · rw [← hIA, C.id_comp, hl]
  · rw [← hA, C.id_comp, hr]
  · intro X Y k
    show C.comp (fn (C.id _)) (R.mapHom k) = C.comp (R'.mapHom k) (fn (C.id _))
    rw [← hA, C.id_comp, ← C.comp_id (R.mapHom k), hX]

theorem part2a {Q₁ M₁ Q₂ M₂ : CatObj.{u}}
    {ι₁ : FunctorObj Q₁ M₁} {ι₂ : FunctorObj Q₂ M₂}
    {Q₁R : FunctorObj M₁ Q₁} {Q₂R : FunctorObj M₂ Q₂}
    (a1 : Adjunction ι₁ Q₁R) (a2 : Adjunction ι₂ Q₂R)
    {fPull : FunctorObj M₁ M₂} {fPush : FunctorObj M₂ M₁}
    (af : Adjunction fPull fPush)
    {fPullQC : FunctorObj Q₁ Q₂}
    (θ : NatIso (compFunctor fPull ι₁) (compFunctor ι₂ fPullQC))
    {fPushQC : FunctorObj Q₂ Q₁} (aqc : Adjunction fPullQC fPushQC) :
    Nonempty (NatIso (compFunctor Q₁R fPush) (compFunctor fPushQC Q₂R)) := by
  refine natIso_of_bij
    (fun {A} {_} g => aqc.homEquiv (a2.homEquiv
      (M₂.comp (af.homEquivInv (a1.homEquivInv g)) (θ.app A).invHom)))
    (fun {A} {_} g => a1.homEquiv (af.homEquiv
      (M₂.comp (a2.homEquivInv (aqc.homEquivInv g)) (θ.app A).toHom))) ?_ ?_ ?_ ?_
  · intro A X g
    simp only [aqc.left_inv, a2.left_inv]
    erw [iso_aux1 (θ.app A)]
    simp only [af.right_inv]
    exact a1.right_inv g
  · intro A X g
    simp only [a1.left_inv, af.left_inv]
    erw [iso_aux3 (θ.app A)]
    simp only [a2.right_inv]
    exact aqc.right_inv g
  · intro A B X g h
    dsimp only [compFunctor] at g ⊢
    rw [adj_inv_natA a1, adj_inv_natA af, M₂.assoc]
    have := natIso_inv_nat θ h
    simp only [compFunctor] at this
    rw [← this, ← M₂.assoc]
    erw [a2.nat_left, aqc.nat_left]
  · intro A X Y k g
    dsimp only [compFunctor] at g ⊢
    rw [adj_inv_natX a1, adj_inv_natX af, M₂.assoc, a2.nat_right, aqc.nat_right]

/-- symmetric iso -/
def isoSymm {X Y : C.Obj} (i : IsoObj C X Y) : IsoObj C Y X :=
  ⟨i.invHom, i.toHom, i.to_inv, i.inv_to⟩

/-- symmetric nat iso -/
def natSymm {F G : FunctorObj C D} (θ : NatIso F G) : NatIso G F :=
  ⟨fun X => isoSymm (θ.app X), fun f => natIso_inv_nat θ f⟩

/-- composite iso -/
def isoTrans {X Y Z : C.Obj} (i : IsoObj C X Y) (j : IsoObj C Y Z) : IsoObj C X Z :=
  ⟨C.comp j.toHom i.toHom, C.comp i.invHom j.invHom,
    by rw [C.assoc, ← C.assoc j.invHom, j.inv_to, C.id_comp, i.inv_to],
    by rw [C.assoc, ← C.assoc i.toHom, i.to_inv, C.id_comp, j.to_inv]⟩

/-- composite nat iso -/
def natTrans' {F G H : FunctorObj C D} (θ : NatIso F G) (ψ : NatIso G H) : NatIso F H :=
  ⟨fun X => isoTrans (θ.app X) (ψ.app X), fun f => by
    show D.comp (D.comp (ψ.app _).toHom (θ.app _).toHom) _ =
      D.comp _ (D.comp (ψ.app _).toHom (θ.app _).toHom)
    rw [D.assoc, θ.natural, ← D.assoc, ψ.natural, D.assoc]⟩

/-- image of an iso -/
def mapIso (K : FunctorObj C D) {X Y : C.Obj} (i : IsoObj C X Y) :
    IsoObj D (K.mapObj X) (K.mapObj Y) :=
  ⟨K.mapHom i.toHom, K.mapHom i.invHom,
    by rw [← K.map_comp, i.inv_to, K.map_id], by rw [← K.map_comp, i.to_inv, K.map_id]⟩

/-- whiskering -/
def whiskerL (K : FunctorObj D E) {F G : FunctorObj C D} (θ : NatIso F G) :
    NatIso (compFunctor K F) (compFunctor K G) :=
  ⟨fun X => mapIso K (θ.app X), fun f => by
    show E.comp (K.mapHom (θ.app _).toHom) (K.mapHom (F.mapHom f)) =
      E.comp (K.mapHom (G.mapHom f)) (K.mapHom (θ.app _).toHom)
    rw [← K.map_comp, ← K.map_comp, θ.natural]⟩

theorem faithful_of {F : FunctorObj C D} {K : FunctorObj D C}
    (θ : NatIso (idFunctor C) (compFunctor K F)) {X Y : C.Obj} (f f' : C.Hom X Y)
    (h : F.mapHom f = F.mapHom f') : f = f' := by
  have e1 := θ.natural f
  have e2 := θ.natural f'
  have e3 : C.comp (θ.app Y).toHom f = C.comp (θ.app Y).toHom f' := by
    have : (compFunctor K F).mapHom f = (compFunctor K F).mapHom f' := by
      show K.mapHom (F.mapHom f) = K.mapHom (F.mapHom f'); rw [h]
    exact e1.trans (this ▸ e2.symm)
  exact iso_cancel_left (θ.app Y) e3

/-- adjunction from an equivalence -/
theorem adj_of_equiv (Ev : CatEquiv C D) : Nonempty (Adjunction Ev.fwd Ev.bwd) := by
  classical
  let η := Ev.unitIso
  let ε := Ev.counitIso
  have fwdF : ∀ {X Y : C.Obj} (f f' : C.Hom X Y), Ev.fwd.mapHom f = Ev.fwd.mapHom f' → f = f' :=
    fun f f' h => faithful_of η f f' h
  have bwdF : ∀ {X Y : D.Obj} (f f' : D.Hom X Y), Ev.bwd.mapHom f = Ev.bwd.mapHom f' → f = f' :=
    fun f f' h => faithful_of (natSymm ε) f f' h
  have bwdFull : ∀ {X Y : D.Obj} (g : C.Hom (Ev.bwd.mapObj Y) (Ev.bwd.mapObj X)),
      ∃ f : D.Hom Y X, Ev.bwd.mapHom f = g := by
    intro X Y g
    refine ⟨D.comp (ε.app X).toHom (D.comp (Ev.fwd.mapHom g) (ε.app Y).invHom), ?_⟩
    apply fwdF
    have n := ε.natural (D.comp (ε.app X).toHom (D.comp (Ev.fwd.mapHom g) (ε.app Y).invHom))
    have n' : D.comp (ε.app X).toHom (Ev.fwd.mapHom (Ev.bwd.mapHom
        (D.comp (ε.app X).toHom (D.comp (Ev.fwd.mapHom g) (ε.app Y).invHom)))) =
        D.comp (ε.app X).toHom (Ev.fwd.mapHom g) :=
      n.trans (iso_aux2 (ε.app Y) (Ev.fwd.mapHom g) (ε.app X).toHom)
    exact iso_cancel_left (ε.app X) n'
  let he : ∀ {A : C.Obj} {X : D.Obj}, D.Hom (Ev.fwd.mapObj A) X → C.Hom A (Ev.bwd.mapObj X) :=
    fun {A} {_} f => C.comp (Ev.bwd.mapHom f) (η.app A).toHom
  have inj : ∀ {A : C.Obj} {X : D.Obj}, Function.Injective (@he A X) := by
    intro A X f f' h
    exact bwdF _ _ (iso_cancel_right (η.app A) h)
  have surj : ∀ {A : C.Obj} {X : D.Obj}, Function.Surjective (@he A X) := by
    intro A X g
    obtain ⟨f, hf⟩ := bwdFull (C.comp g (η.app A).invHom)
    refine ⟨f, ?_⟩
    show C.comp (Ev.bwd.mapHom f) (η.app A).toHom = g
    rw [hf]
    exact iso_aux1 (η.app A) g
  refine ⟨⟨he, fun g => Function.surjInv surj g, ?_, ?_, ?_, ?_⟩⟩
  · intro A X f
    exact inj (Function.surjInv_eq surj _)
  · intro A X g
    exact Function.surjInv_eq surj g
  · intro A B X h f
    have := η.natural h
    show C.comp (Ev.bwd.mapHom (D.comp f (Ev.fwd.mapHom h))) (η.app A).toHom =
      C.comp (C.comp (Ev.bwd.mapHom f) (η.app B).toHom) h
    rw [Ev.bwd.map_comp]
    exact assoc_swap _ _ _ _ _ this.symm
  · intro A X Y k f
    show C.comp (Ev.bwd.mapHom (D.comp k f)) (η.app A).toHom =
      C.comp (Ev.bwd.mapHom k) (C.comp (Ev.bwd.mapHom f) (η.app A).toHom)
    rw [Ev.bwd.map_comp]
    exact C.assoc _ _ _

theorem part2 : (∀ (Q₁ M₁ Q₂ M₂ : CatObj.{u})
       (ι₁ : FunctorObj Q₁ M₁) (ι₂ : FunctorObj Q₂ M₂)
       (Q₁R : FunctorObj M₁ Q₁) (Q₂R : FunctorObj M₂ Q₂)
       (_ : Adjunction ι₁ Q₁R) (_ : Adjunction ι₂ Q₂R)
       (fPull : FunctorObj M₁ M₂) (fPush : FunctorObj M₂ M₁)
       (_ : Adjunction fPull fPush)
       (fPullQC : FunctorObj Q₁ Q₂)
       (_ : NatIso (compFunctor fPull ι₁) (compFunctor ι₂ fPullQC)),
      (∀ (fPushQC : FunctorObj Q₂ Q₁), Adjunction fPullQC fPushQC →
        Nonempty (NatIso (compFunctor Q₁R fPush) (compFunctor fPushQC Q₂R))) ∧
      (∀ (E : CatEquiv Q₁ Q₂), E.fwd = fPullQC →
        Nonempty (NatIso Q₂R (compFunctor E.fwd (compFunctor Q₁R fPush))))) := by
  intro Q₁ M₁ Q₂ M₂ ι₁ ι₂ Q₁R Q₂R a1 a2 fPull fPush af fPullQC θ
  refine ⟨fun fPushQC aqc => part2a a1 a2 af θ aqc, ?_⟩
  intro E hE
  subst hE
  obtain ⟨aE⟩ := adj_of_equiv E
  obtain ⟨N⟩ := part2a a1 a2 af θ aE
  let Eps : NatIso Q₂R (compFunctor E.fwd (compFunctor E.bwd Q₂R)) :=
    ⟨fun X => isoSymm (E.counitIso.app (Q₂R.mapObj X)),
      fun k => natIso_inv_nat E.counitIso (Q₂R.mapHom k)⟩
  exact ⟨natTrans' Eps (whiskerL E.fwd (natSymm N))⟩

end P2

end OMA.X209w5b

theorem OMA.solution : type_of% @OMA.S_mo_234550.main :=
  ⟨OMA.X209w5b.part1, OMA.X209w5b.part2, OMA.X209w5b.part3⟩
