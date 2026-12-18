import OMAStatements.S_mo_507760

namespace OMA.P_mo_507760

open OMA.S_mo_507760

universe u

/-! ### Part 1 & Part 2: Abstract Retract Argument -/

lemma pshNat_ext {I : Cat.{0}} {F G : Presheaf I} {α β : PShNat F G}
    (h : ∀ a x, α.app a x = β.app a x) : α = β := by
  cases α; cases β
  congr
  funext a x
  exact h a x

lemma pshNatComp_assoc {I : Cat.{0}} {A B C D : Presheaf I}
    (f : PShNat A B) (g : PShNat B C) (h : PShNat C D) :
    pshNatComp (pshNatComp f g) h = pshNatComp f (pshNatComp g h) := rfl

lemma isBijective_of_retract {α β α' β' : Type}
    (f : α → β) (f' : α' → β')
    (sA : α → α') (rA : α' → α) (hA : ∀ x, rA (sA x) = x)
    (sB : β → β') (rB : β' → β) (hB : ∀ y, rB (sB y) = y)
    (h1 : ∀ x, f' (sA x) = sB (f x))
    (h2 : ∀ x', f (rA x') = rB (f' x'))
    (hf' : IsBijective f') :
    IsBijective f := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ h
    have hs : f' (sA x₁) = f' (sA x₂) := by rw [h1, h1, h]
    have hEq := hf'.1 _ _ hs
    rw [← hA x₁, ← hA x₂, hEq]
  · intro y
    rcases hf'.2 (sB y) with ⟨x', hx'⟩
    refine ⟨rA x', ?_⟩
    rw [h2, hx', hB]

def pshPushoutMap {I : Cat.{0}} {Z X Y X' Y' : Presheaf I}
    {u : PShNat Z X} {v : PShNat Z Y} {u' : PShNat Z X'} {v' : PShNat Z Y'}
    (fX : PShNat X X') (fY : PShNat Y Y')
    (hX : ∀ a z, fX.app a (u.app a z) = u'.app a z)
    (hY : ∀ a z, fY.app a (v.app a z) = v'.app a z) :
    PShNat (pshPushout u v) (pshPushout u' v') :=
  pshPushoutDesc
    { app := fun a x => Quot.mk _ (Sum.inl (fX.app a x))
      natural := fun f x => by
        show Quot.mk _ (Sum.inl (fX.app _ (X.map f x))) = Quot.mk _ (Sum.inl (X'.map f (fX.app _ x)))
        rw [fX.natural] }
    { app := fun a y => Quot.mk _ (Sum.inr (fY.app a y))
      natural := fun f y => by
        show Quot.mk _ (Sum.inr (fY.app _ (Y.map f y))) = Quot.mk _ (Sum.inr (Y'.map f (fY.app _ y)))
        rw [fY.natural] }
    (fun a z => by
      dsimp only
      rw [hX a z, hY a z]
      exact Quot.sound (PushoutRel.glue z))

lemma part1 (n : Nat) (S : GlobularCellSystem.{u} n) (S00 : PShMor S.Upsilon → Prop)
    (hS00 : ∀ f, EqualDimPasting S f → S00 f)
    (i j k : Fin (n + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1) :
    IsLocalEquiv S00 (pastingMap S i j k hij hik).hom := by
  let m : Fin (n + 1) := if j.1 ≤ k.1 then k else j
  have hjm : j.1 ≤ m.1 := by
    dsimp only [m]
    split
    · assumption
    · exact Nat.le_refl j.1
  have hkm : k.1 ≤ m.1 := by
    dsimp only [m]
    split
    · exact Nat.le_refl k.1
    · omega
  have him : i.1 < m.1 := Nat.lt_of_lt_of_le hij hjm
  let P := S.cellPushout i j k hij hik
  let Q := S.cellPushout i m m him him
  have h_emb_comm : S.G.comp (S.tgtIncl i j hij) (S.G.comp (S.embed j m hjm) Q.inl) =
      S.G.comp (S.srcIncl i k hik) (S.G.comp (S.embed k m hkm) Q.inr) := by
    rw [← S.G.comp_assoc, S.embed_tgt, ← S.G.comp_assoc, S.embed_src, Q.comm]
  let embP : S.G.Hom P.apex Q.apex :=
    P.desc (S.G.comp (S.embed j m hjm) Q.inl) (S.G.comp (S.embed k m hkm) Q.inr) h_emb_comm
  have h_ret_comm : S.G.comp (S.tgtIncl i m him) (S.G.comp (S.retract j m hjm) P.inl) =
      S.G.comp (S.srcIncl i m him) (S.G.comp (S.retract k m hkm) P.inr) := by
    rw [← S.G.comp_assoc, S.retract_tgt i j m hij hjm, ← S.G.comp_assoc,
        S.retract_src i k m hik hkm, P.comm]
  let retP : S.G.Hom Q.apex P.apex :=
    Q.desc (S.G.comp (S.retract j m hjm) P.inl) (S.G.comp (S.retract k m hkm) P.inr) h_ret_comm
  have h_ret_emb : S.G.comp embP retP = S.G.id P.apex := by
    have h1 : S.G.comp P.inl (S.G.comp embP retP) = P.inl := by
      rw [← S.G.comp_assoc, P.desc_inl, S.G.comp_assoc, Q.desc_inl, ← S.G.comp_assoc,
          S.retract_embed, S.G.id_comp]
    have h2 : S.G.comp P.inr (S.G.comp embP retP) = P.inr := by
      rw [← S.G.comp_assoc, P.desc_inr, S.G.comp_assoc, Q.desc_inr, ← S.G.comp_assoc,
          S.retract_embed, S.G.id_comp]
    have h3 := P.desc_uniq P.inl P.inr P.comm (S.G.comp embP retP) h1 h2
    have h4 := P.desc_uniq P.inl P.inr P.comm (S.G.id P.apex) (S.G.comp_id P.inl) (S.G.comp_id P.inr)
    exact h3.trans h4.symm
  let embD : PShNat (pastingMap S i j k hij hik).dom (pastingMap S i m m him him).dom :=
    pshPushoutMap (S.nu.map (S.embed j m hjm)) (S.nu.map (S.embed k m hkm))
      (fun a z => by rw [← S.nu.map_comp, S.embed_tgt])
      (fun a z => by rw [← S.nu.map_comp, S.embed_src])
  let retD : PShNat (pastingMap S i m m him him).dom (pastingMap S i j k hij hik).dom :=
    pshPushoutMap (S.nu.map (S.retract j m hjm)) (S.nu.map (S.retract k m hkm))
      (fun a z => by rw [← S.nu.map_comp, S.retract_tgt])
      (fun a z => by rw [← S.nu.map_comp, S.retract_src])
  have h_retD_embD : ∀ a x, retD.app a (embD.app a x) = x := by
    intro a x
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl u =>
        show Quot.mk _ (Sum.inl ((S.nu.map (S.retract j m hjm)).app a ((S.nu.map (S.embed j m hjm)).app a u))) = _
        rw [← S.nu.map_comp, S.retract_embed, S.nu.map_id]
      | inr v =>
        show Quot.mk _ (Sum.inr ((S.nu.map (S.retract k m hkm)).app a ((S.nu.map (S.embed k m hkm)).app a v))) = _
        rw [← S.nu.map_comp, S.retract_embed, S.nu.map_id]
  have h_nat_emb : pshNatComp embD (pastingMap S i m m him him).hom =
      pshNatComp (pastingMap S i j k hij hik).hom (S.nu.map embP) := by
    apply pshNat_ext
    intro a x
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl u =>
        show (S.nu.map Q.inl).app a ((S.nu.map (S.embed j m hjm)).app a u) =
          (S.nu.map embP).app a ((S.nu.map P.inl).app a u)
        rw [← S.nu.map_comp, ← S.nu.map_comp, P.desc_inl]
      | inr v =>
        show (S.nu.map Q.inr).app a ((S.nu.map (S.embed k m hkm)).app a v) =
          (S.nu.map embP).app a ((S.nu.map P.inr).app a v)
        rw [← S.nu.map_comp, ← S.nu.map_comp, P.desc_inr]
  have h_nat_ret : pshNatComp retD (pastingMap S i j k hij hik).hom =
      pshNatComp (pastingMap S i m m him him).hom (S.nu.map retP) := by
    apply pshNat_ext
    intro a x
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl u =>
        show (S.nu.map P.inl).app a ((S.nu.map (S.retract j m hjm)).app a u) =
          (S.nu.map retP).app a ((S.nu.map Q.inl).app a u)
        rw [← S.nu.map_comp, ← S.nu.map_comp, Q.desc_inl]
      | inr v =>
        show (S.nu.map P.inr).app a ((S.nu.map (S.retract k m hkm)).app a v) =
          (S.nu.map retP).app a ((S.nu.map Q.inr).app a v)
        rw [← S.nu.map_comp, ← S.nu.map_comp, Q.desc_inr]
  intro F hF
  have hQ_bij : IsBijective (fun g : PShNat (pastingMap S i m m him him).cod F =>
      pshNatComp (pastingMap S i m m him him).hom g) :=
    hF (pastingMap S i m m him him) (hS00 _ ⟨i, m, him, rfl⟩)
  exact isBijective_of_retract
    (fun g : PShNat (pastingMap S i j k hij hik).cod F => pshNatComp (pastingMap S i j k hij hik).hom g)
    (fun g : PShNat (pastingMap S i m m him him).cod F => pshNatComp (pastingMap S i m m him him).hom g)
    (fun g => pshNatComp (S.nu.map retP) g)
    (fun g' => pshNatComp (S.nu.map embP) g')
    (fun g => pshNat_ext fun a x =>
      congrArg (g.app a) ((S.nu.map_comp embP retP a x).symm.trans
        ((congrArg (fun φ => (S.nu.map φ).app a x) h_ret_emb).trans (S.nu.map_id P.apex a x))))
    (fun g => pshNatComp retD g)
    (fun g' => pshNatComp embD g')
    (fun g => pshNat_ext fun a x => by
      show g.app a (retD.app a (embD.app a x)) = g.app a x
      rw [h_retD_embD])
    (fun g => pshNat_ext fun a x => by
      have h := congrArg (fun (φ : PShNat (pastingMap S i m m him him).dom (pastingMap S i j k hij hik).cod) => g.app a (φ.app a x)) h_nat_ret.symm
      exact h)
    (fun g' => pshNat_ext fun a x => by
      have h := congrArg (fun (φ : PShNat (pastingMap S i j k hij hik).dom (pastingMap S i m m him him).cod) => g'.app a (φ.app a x)) h_nat_emb.symm
      exact h)
    hQ_bij

lemma part2 (n : Nat) (S : GlobularCellSystem.{u} n) (A : PShMor S.Upsilon → Prop)
    (F : Presheaf S.Upsilon) :
    IsLocal (fun f => A f ∨ EqualDimPasting S f) F ↔
    IsLocal (fun f => A f ∨ GeneralPasting S f) F := by
  constructor
  · intro hL m hm
    rcases hm with hA | ⟨i, j, k, hij, hik, rfl⟩
    · exact hL m (Or.inl hA)
    · exact part1 n S (fun f => A f ∨ EqualDimPasting S f) (fun _ hf => Or.inr hf) i j k hij hik F hL
  · intro hL m hm
    rcases hm with hA | ⟨i, m', him, rfl⟩
    · exact hL m (Or.inl hA)
    · exact hL _ (Or.inr ⟨i, m', m', him, him, rfl⟩)

/-! ### Part 3: Concrete Gaunt 2-Category (`PosetCat`) Realization for `n = 2` -/

lemma posetFunctor_ext {A B : PosetCat} {F G : PosetFunctor A B}
    (ho : ∀ x, F.obj x = G.obj x)
    (hm : ∀ x y (f : A.Hom x y),
      (ho x ▸ ho y ▸ F.map1 f : B.Hom (G.obj x) (G.obj y)) = G.map1 f) :
    F = G := by
  cases F with | mk Fo Fm _ _ _ =>
  cases G with | mk Go Gm _ _ _ =>
  have hobj : Fo = Go := funext ho
  subst hobj
  have hmap : @Fm = @Gm := by
    funext x y f
    exact hm x y f
  subst hmap
  rfl

lemma map2_cast {W : PosetCat} {x₁ x₂ y₁ y₂ : W.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {f g : W.Hom x₁ y₁} (h : W.le2 f g) :
    W.le2 (hx ▸ hy ▸ f : W.Hom x₂ y₂) (hx ▸ hy ▸ g : W.Hom x₂ y₂) := by
  subst hx; subst hy; exact h

lemma posetFunctor_eq_map1 {A B : PosetCat} {F G : PosetFunctor A B} (h : F = G)
    {x y : A.Obj} (f : A.Hom x y) :
    (congrArg (fun H : PosetFunctor A B => H.obj x) h ▸
     congrArg (fun H : PosetFunctor A B => H.obj y) h ▸ F.map1 f : B.Hom (G.obj x) (G.obj y)) = G.map1 f := by
  subst h; rfl

lemma cast_symm_cancel {W : PosetCat} {x₁ x₂ y₁ y₂ : W.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (f : W.Hom x₁ y₁) :
    (hx.symm ▸ hy.symm ▸ (hx ▸ hy ▸ f : W.Hom x₂ y₂) : W.Hom x₁ y₁) = f := by
  subst hx; subst hy; rfl

lemma posetFunctor_ext_heq {A B : PosetCat} {F G : PosetFunctor A B}
    (ho : ∀ x, F.obj x = G.obj x)
    (hm : ∀ x y (f : A.Hom x y), HEq (F.map1 f) (G.map1 f)) :
    F = G := by
  cases F with | mk Fo Fm _ _ _ =>
  cases G with | mk Go Gm _ _ _ =>
  have hobj : Fo = Go := funext ho
  subst hobj
  have hmap : @Fm = @Gm := by
    funext x y f
    exact eq_of_heq (hm x y f)
  subst hmap
  rfl

lemma heq_id1 {W : PosetCat} {x y : W.Obj} (h : x = y) :
    HEq (W.id1 x) (W.id1 y) := by
  subst h; rfl

lemma heq_cast2 {W : PosetCat} {x₁ x₂ y₁ y₂ : W.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (f : W.Hom x₁ y₁) :
    HEq (hx ▸ hy ▸ f : W.Hom x₂ y₂) f := by
  subst hx; subst hy; rfl

def unitCat : Cat.{0} where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

inductive Obj3 | o0 | o1 | o2

def C0 : PosetCat where
  Obj := Unit
  Hom _ _ := Unit
  id1 _ := ()
  comp1 _ _ := ()
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  comp1_assoc _ _ _ := rfl
  le2 _ _ := True
  le2_refl _ := trivial
  le2_trans _ _ := trivial
  le2_antisymm _ _ := rfl
  comp1_mono _ _ := trivial

def C1Hom : Bool → Bool → Type
  | false, false => Unit
  | true, true => Unit
  | false, true => Unit
  | true, false => Empty

def C1Comp : {x y z : Bool} → C1Hom x y → C1Hom y z → C1Hom x z
  | false, false, false, _, _ => ()
  | false, false, true, _, _ => ()
  | false, true, true, _, _ => ()
  | true, true, true, _, _ => ()
  | _, true, false, _, g => Empty.elim g
  | true, false, _, f, _ => Empty.elim f

def C1 : PosetCat where
  Obj := Bool
  Hom := C1Hom
  id1 x := match x with | false => () | true => ()
  comp1 := C1Comp
  id1_comp1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_id1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  le2 _ _ := True
  le2_refl _ := trivial
  le2_trans _ _ := trivial
  le2_antisymm {x y} {f g} _ _ := by
    cases x <;> cases y <;> first | (cases f; cases g; rfl) | exact Empty.elim f
  comp1_mono _ _ := trivial

def C2Hom : Bool → Bool → Type
  | false, false => Unit
  | true, true => Unit
  | true, false => Empty
  | false, true => Bool

def C2Comp : {x y z : Bool} → C2Hom x y → C2Hom y z → C2Hom x z
  | false, false, false, _, _ => ()
  | false, false, true, _, g => g
  | false, true, true, f, _ => f
  | true, true, true, _, _ => ()
  | _, true, false, _, g => Empty.elim g
  | true, false, _, f, _ => Empty.elim f

def C2Le : {x y : Bool} → C2Hom x y → C2Hom x y → Prop
  | false, false, _, _ => True
  | true, true, _, _ => True
  | true, false, f, _ => Empty.elim f
  | false, true, f, g => f = false ∨ g = true

def C2 : PosetCat where
  Obj := Bool
  Hom := C2Hom
  id1 x := match x with | false => () | true => ()
  comp1 := C2Comp
  id1_comp1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_id1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  le2 := C2Le
  le2_refl {x y} f := by
    cases x <;> cases y
    · trivial
    · cases f <;> simp [C2Le] <;> rfl
    · exact Empty.elim f
    · trivial
  le2_trans {x y} {f g h} h1 h2 := by
    cases x <;> cases y
    · trivial
    · cases f <;> cases g <;> cases h <;> simp_all [C2Le] <;> rfl
    · exact Empty.elim f
    · trivial
  le2_antisymm {x y} {f g} h1 h2 := by
    cases x <;> cases y
    · rfl
    · cases f <;> cases g <;> simp_all [C2Le] <;> rfl
    · exact Empty.elim f
    · rfl
  comp1_mono {x y z} {f f'} {g g'} hf hg := by
    cases x <;> cases y <;> cases z <;>
      first | trivial | exact Empty.elim f | exact Empty.elim g | exact hf | exact hg

def c0ToC1 (b : Bool) : PosetFunctor C0 C1 where
  obj _ := b
  map1 _ := C1.id1 b
  map1_id _ := rfl
  map1_comp _ _ := by cases b <;> rfl
  map2 _ := trivial

def c0ToC2 (b : Bool) : PosetFunctor C0 C2 where
  obj _ := b
  map1 _ := C2.id1 b
  map1_id _ := rfl
  map1_comp _ _ := by cases b <;> rfl
  map2 _ := by cases b <;> trivial

def c1ToC2 (b : Bool) : PosetFunctor C1 C2 where
  obj x := x
  map1 {x y} f :=
    match x, y, f with
    | false, false, _ => ()
    | true, true, _ => ()
    | false, true, _ => b
    | true, false, f => Empty.elim f
  map1_id x := by cases x <;> rfl
  map1_comp {x y z} f g := by
    cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g
  map2 {x y} {f g} _ := by
    cases x <;> cases y <;> first | trivial | (cases b <;> simp [C2, C2Le] <;> rfl) | exact Empty.elim f

def toC0 (A : PosetCat) : PosetFunctor A C0 where
  obj _ := ()
  map1 _ := ()
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2 _ := trivial

def c2ToC1 : PosetFunctor C2 C1 where
  obj x := x
  map1 {x y} f :=
    match x, y, f with
    | false, false, _ => ()
    | true, true, _ => ()
    | false, true, _ => ()
    | true, false, f => Empty.elim f
  map1_id x := by cases x <;> rfl
  map1_comp {x y z} f g := by
    cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g
  map2 _ := trivial

-- Pushout 1: C1 ∪^{C0} C1
def P011Hom : Obj3 → Obj3 → Type
  | .o0, .o0 | .o1, .o1 | .o2, .o2 | .o0, .o1 | .o1, .o2 | .o0, .o2 => Unit
  | _, _ => Empty

def P011Comp : {x y z : Obj3} → P011Hom x y → P011Hom y z → P011Hom x z
  | .o0, .o0, .o0, _, _ | .o1, .o1, .o1, _, _ | .o2, .o2, .o2, _, _
  | .o0, .o0, .o1, _, _ | .o0, .o1, .o1, _, _ | .o1, .o1, .o2, _, _
  | .o1, .o2, .o2, _, _ | .o0, .o0, .o2, _, _ | .o0, .o2, .o2, _, _
  | .o0, .o1, .o2, _, _ => ()
  | .o1, .o0, _, f, _ | .o2, .o0, _, f, _ | .o2, .o1, _, f, _ => Empty.elim f
  | _, .o1, .o0, _, g | _, .o2, .o0, _, g | _, .o2, .o1, _, g => Empty.elim g

def P011 : PosetCat where
  Obj := Obj3
  Hom := P011Hom
  id1 x := match x with | .o0 => () | .o1 => () | .o2 => ()
  comp1 := P011Comp
  id1_comp1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_id1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  le2 _ _ := True
  le2_refl _ := trivial
  le2_trans _ _ := trivial
  le2_antisymm {x y} {f g} _ _ := by
    cases x <;> cases y <;> first | (cases f; cases g; rfl) | exact Empty.elim f
  comp1_mono _ _ := trivial

def pushout011 : PushoutIn posetCatCat (c0ToC1 true) (c0ToC1 false) where
  apex := P011
  inl :=
    { obj := fun b => match b with | true => .o1 | false => .o0
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, _ => ()
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun _ => trivial }
  inr :=
    { obj := fun b => match b with | true => .o2 | false => .o1
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, _ => ()
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun _ => trivial }
  comm := rfl
  desc {W} p q hcomm :=
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    { obj := fun x => match x with | .o0 => p.obj false | .o1 => q.obj false | .o2 => q.obj true
      map1 := fun {x y} f =>
        match x, y, f with
        | .o0, .o0, _ => W.id1 (p.obj false)
        | .o1, .o1, _ => W.id1 (q.obj false)
        | .o2, .o2, _ => W.id1 (q.obj true)
        | .o0, .o1, _ => h1 ▸ p.map1 (x := false) (y := true) ()
        | .o1, .o2, _ => q.map1 (x := false) (y := true) ()
        | .o0, .o2, _ => W.comp1 (h1 ▸ p.map1 (x := false) (y := true) ()) (q.map1 (x := false) (y := true) ())
        | .o1, .o0, f | .o2, .o0, f | .o2, .o1, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;>
          first | rfl | exact (W.id1_comp1 _).symm | exact (W.comp1_id1 _).symm
                | exact Empty.elim f | exact Empty.elim g
      map2 := fun {x y} {f g} _ => by
        cases x <;> cases y <;> first | exact W.le2_refl _ | exact Empty.elim f }
  desc_inl {W} p q hcomm := by
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    apply posetFunctor_ext_heq (fun x => by cases x with | false => rfl | true => exact h1.symm)
    intro x y f
    cases x <;> cases y
    · exact heq_of_eq (p.map1_id false).symm
    · exact heq_cast2 rfl h1 _
    · exact Empty.elim f
    · exact (heq_id1 h1.symm).trans (heq_of_eq (p.map1_id true).symm)
  desc_inr {W} p q hcomm := by
    refine posetFunctor_ext (fun x => by cases x <;> rfl) ?_
    intro x y f
    cases x <;> cases y
    · exact (q.map1_id false).symm
    · rfl
    · exact Empty.elim f
    · exact (q.map1_id true).symm
  desc_uniq {W} p q hcomm k hk1 hk2 := by
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    have ho : ∀ x : Obj3, k.obj x = match x with | .o0 => p.obj false | .o1 => q.obj false | .o2 => q.obj true := by
      intro x; cases x
      · exact congrArg (fun F : PosetFunctor C1 W => F.obj false) hk1
      · exact congrArg (fun F : PosetFunctor C1 W => F.obj false) hk2
      · exact congrArg (fun F : PosetFunctor C1 W => F.obj true) hk2
    apply posetFunctor_ext_heq ho
    intro x y f
    cases x <;> cases y
    · exact (heq_of_eq (k.map1_id .o0)).trans (heq_id1 (ho .o0))
    · subst hk1; subst hk2; exact (heq_cast2 rfl h1 _).symm
    · exact (heq_of_eq (k.map1_comp (x := .o0) (y := .o1) (z := .o2) () ())).trans (by subst hk1; subst hk2; rfl)
    · exact Empty.elim f
    · exact (heq_of_eq (k.map1_id .o1)).trans (heq_id1 (ho .o1))
    · subst hk1; subst hk2; rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · exact (heq_of_eq (k.map1_id .o2)).trans (heq_id1 (ho .o2))

-- Pushout 2: C1 ∪^{C0} C2
def P012Hom : Obj3 → Obj3 → Type
  | .o0, .o0 | .o1, .o1 | .o2, .o2 | .o0, .o1 => Unit
  | .o1, .o2 | .o0, .o2 => Bool
  | _, _ => Empty

def P012Comp : {x y z : Obj3} → P012Hom x y → P012Hom y z → P012Hom x z
  | .o0, .o0, .o0, _, _ | .o1, .o1, .o1, _, _ | .o2, .o2, .o2, _, _
  | .o0, .o0, .o1, _, _ | .o0, .o1, .o1, _, _ => ()
  | .o1, .o1, .o2, _, g | .o0, .o0, .o2, _, g | .o0, .o1, .o2, _, g => g
  | .o1, .o2, .o2, f, _ | .o0, .o2, .o2, f, _ => f
  | .o1, .o0, _, f, _ | .o2, .o0, _, f, _ | .o2, .o1, _, f, _ => Empty.elim f
  | _, .o1, .o0, _, g | _, .o2, .o0, _, g | _, .o2, .o1, _, g => Empty.elim g

def P012Le : {x y : Obj3} → P012Hom x y → P012Hom x y → Prop
  | .o0, .o0, _, _ | .o1, .o1, _, _ | .o2, .o2, _, _ | .o0, .o1, _, _ => True
  | .o1, .o2, f, g | .o0, .o2, f, g => f = false ∨ g = true
  | .o1, .o0, f, _ | .o2, .o0, f, _ | .o2, .o1, f, _ => Empty.elim f

def P012 : PosetCat where
  Obj := Obj3
  Hom := P012Hom
  id1 x := match x with | .o0 => () | .o1 => () | .o2 => ()
  comp1 := P012Comp
  id1_comp1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_id1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  le2 := P012Le
  le2_refl {x y} f := by
    cases x <;> cases y <;> first | trivial | (cases f <;> simp [P012Le] <;> rfl) | exact Empty.elim f
  le2_trans {x y} {f g h} h1 h2 := by
    cases x <;> cases y <;>
      first | trivial | (cases f <;> cases g <;> cases h <;> simp_all [P012Le] <;> rfl) | exact Empty.elim f
  le2_antisymm {x y} {f g} h1 h2 := by
    cases x <;> cases y <;>
      first | rfl | (cases f <;> cases g <;> simp_all [P012Le] <;> rfl) | exact Empty.elim f
  comp1_mono {x y z} {f f'} {g g'} hf hg := by
    cases x <;> cases y <;> cases z <;>
      first | trivial | exact hf | exact hg | exact Empty.elim f | exact Empty.elim g

def pushout012 : PushoutIn posetCatCat (c0ToC1 true) (c0ToC2 false) where
  apex := P012
  inl :=
    { obj := fun b => match b with | true => .o1 | false => .o0
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, _ => ()
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun {x y} {f g} _ => by cases x <;> cases y <;> trivial }
  inr :=
    { obj := fun b => match b with | true => .o2 | false => .o1
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, b => b
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun {x y} {f g} h => by cases x <;> cases y <;> trivial }
  comm := rfl
  desc {W} p q hcomm :=
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    { obj := fun x => match x with | .o0 => p.obj false | .o1 => q.obj false | .o2 => q.obj true
      map1 := fun {x y} f =>
        match x, y, f with
        | .o0, .o0, _ => W.id1 (p.obj false)
        | .o1, .o1, _ => W.id1 (q.obj false)
        | .o2, .o2, _ => W.id1 (q.obj true)
        | .o0, .o1, _ => h1 ▸ p.map1 (x := false) (y := true) ()
        | .o1, .o2, b => q.map1 (x := false) (y := true) b
        | .o0, .o2, b => W.comp1 (h1 ▸ p.map1 (x := false) (y := true) ()) (q.map1 (x := false) (y := true) b)
        | .o1, .o0, f | .o2, .o0, f | .o2, .o1, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;>
          first | rfl | exact (W.id1_comp1 _).symm | exact (W.comp1_id1 _).symm
                | exact Empty.elim f | exact Empty.elim g
      map2 := fun {x y} {f g} h => by
        cases x <;> cases y <;>
          first | exact W.le2_refl _
                | exact q.map2 (x := false) (y := true) h
                | exact W.comp1_mono (W.le2_refl _) (q.map2 (x := false) (y := true) h)
                | exact Empty.elim f }
  desc_inl {W} p q hcomm := by
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    apply posetFunctor_ext_heq (fun x => by cases x with | false => rfl | true => exact h1.symm)
    intro x y f
    cases x <;> cases y
    · exact heq_of_eq (p.map1_id false).symm
    · exact heq_cast2 rfl h1 _
    · exact Empty.elim f
    · exact (heq_id1 h1.symm).trans (heq_of_eq (p.map1_id true).symm)
  desc_inr {W} p q hcomm := by
    refine posetFunctor_ext (fun x => by cases x <;> rfl) ?_
    intro x y f
    cases x <;> cases y
    · exact (q.map1_id false).symm
    · rfl
    · exact Empty.elim f
    · exact (q.map1_id true).symm
  desc_uniq {W} p q hcomm k hk1 hk2 := by
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    have ho : ∀ x : Obj3, k.obj x = match x with | .o0 => p.obj false | .o1 => q.obj false | .o2 => q.obj true := by
      intro x; cases x
      · exact congrArg (fun F : PosetFunctor C1 W => F.obj false) hk1
      · exact congrArg (fun F : PosetFunctor C2 W => F.obj false) hk2
      · exact congrArg (fun F : PosetFunctor C2 W => F.obj true) hk2
    apply posetFunctor_ext_heq ho
    intro x y f
    cases x <;> cases y
    · exact (heq_of_eq (k.map1_id .o0)).trans (heq_id1 (ho .o0))
    · subst hk1; subst hk2; exact (heq_cast2 rfl h1 _).symm
    · exact (heq_of_eq (k.map1_comp (x := .o0) (y := .o1) (z := .o2) () f)).trans (by subst hk1; subst hk2; rfl)
    · exact Empty.elim f
    · exact (heq_of_eq (k.map1_id .o1)).trans (heq_id1 (ho .o1))
    · subst hk1; subst hk2; rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · exact (heq_of_eq (k.map1_id .o2)).trans (heq_id1 (ho .o2))

-- Pushout 3: C2 ∪^{C0} C1
def P021Hom : Obj3 → Obj3 → Type
  | .o0, .o0 | .o1, .o1 | .o2, .o2 | .o1, .o2 => Unit
  | .o0, .o1 | .o0, .o2 => Bool
  | _, _ => Empty

def P021Comp : {x y z : Obj3} → P021Hom x y → P021Hom y z → P021Hom x z
  | .o0, .o0, .o0, _, _ | .o1, .o1, .o1, _, _ | .o2, .o2, .o2, _, _
  | .o1, .o1, .o2, _, _ | .o1, .o2, .o2, _, _ => ()
  | .o0, .o0, .o1, _, g | .o0, .o0, .o2, _, g => g
  | .o0, .o1, .o1, f, _ | .o0, .o2, .o2, f, _ | .o0, .o1, .o2, f, _ => f
  | .o1, .o0, _, f, _ | .o2, .o0, _, f, _ | .o2, .o1, _, f, _ => Empty.elim f
  | _, .o1, .o0, _, g | _, .o2, .o0, _, g | _, .o2, .o1, _, g => Empty.elim g

def P021Le : {x y : Obj3} → P021Hom x y → P021Hom x y → Prop
  | .o0, .o0, _, _ | .o1, .o1, _, _ | .o2, .o2, _, _ | .o1, .o2, _, _ => True
  | .o0, .o1, f, g | .o0, .o2, f, g => f = false ∨ g = true
  | .o1, .o0, f, _ | .o2, .o0, f, _ | .o2, .o1, f, _ => Empty.elim f

def P021 : PosetCat where
  Obj := Obj3
  Hom := P021Hom
  id1 x := match x with | .o0 => () | .o1 => () | .o2 => ()
  comp1 := P021Comp
  id1_comp1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_id1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  le2 := P021Le
  le2_refl {x y} f := by
    cases x <;> cases y <;> first | trivial | (cases f <;> simp [P021Le] <;> rfl) | exact Empty.elim f
  le2_trans {x y} {f g h} h1 h2 := by
    cases x <;> cases y <;>
      first | trivial | (cases f <;> cases g <;> cases h <;> simp_all [P021Le] <;> rfl) | exact Empty.elim f
  le2_antisymm {x y} {f g} h1 h2 := by
    cases x <;> cases y <;>
      first | rfl | (cases f <;> cases g <;> simp_all [P021Le] <;> rfl) | exact Empty.elim f
  comp1_mono {x y z} {f f'} {g g'} hf hg := by
    cases x <;> cases y <;> cases z <;>
      first | trivial | exact hf | exact hg | exact Empty.elim f | exact Empty.elim g

def pushout021 : PushoutIn posetCatCat (c0ToC2 true) (c0ToC1 false) where
  apex := P021
  inl :=
    { obj := fun b => match b with | true => .o1 | false => .o0
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, b => b
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun {x y} {f g} h => by cases x <;> cases y <;> trivial }
  inr :=
    { obj := fun b => match b with | true => .o2 | false => .o1
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, _ => ()
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun {x y} {f g} _ => by cases x <;> cases y <;> trivial }
  comm := rfl
  desc {W} p q hcomm :=
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    { obj := fun x => match x with | .o0 => p.obj false | .o1 => q.obj false | .o2 => q.obj true
      map1 := fun {x y} f =>
        match x, y, f with
        | .o0, .o0, _ => W.id1 (p.obj false)
        | .o1, .o1, _ => W.id1 (q.obj false)
        | .o2, .o2, _ => W.id1 (q.obj true)
        | .o0, .o1, b => h1 ▸ p.map1 (x := false) (y := true) b
        | .o1, .o2, _ => q.map1 (x := false) (y := true) ()
        | .o0, .o2, b => W.comp1 (h1 ▸ p.map1 (x := false) (y := true) b) (q.map1 (x := false) (y := true) ())
        | .o1, .o0, f | .o2, .o0, f | .o2, .o1, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;>
          first | rfl | exact (W.id1_comp1 _).symm | exact (W.comp1_id1 _).symm
                | exact Empty.elim f | exact Empty.elim g
      map2 := fun {x y} {f g} h => by
        cases x <;> cases y <;>
          first | exact W.le2_refl _
                | exact map2_cast rfl h1 (p.map2 (x := false) (y := true) h)
                | exact W.comp1_mono (map2_cast rfl h1 (p.map2 (x := false) (y := true) h)) (W.le2_refl _)
                | exact Empty.elim f }
  desc_inl {W} p q hcomm := by
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    apply posetFunctor_ext_heq (fun x => by cases x with | false => rfl | true => exact h1.symm)
    intro x y f
    cases x <;> cases y
    · exact heq_of_eq (p.map1_id false).symm
    · exact heq_cast2 rfl h1 _
    · exact Empty.elim f
    · exact (heq_id1 h1.symm).trans (heq_of_eq (p.map1_id true).symm)
  desc_inr {W} p q hcomm := by
    refine posetFunctor_ext (fun x => by cases x <;> rfl) ?_
    intro x y f
    cases x <;> cases y
    · exact (q.map1_id false).symm
    · rfl
    · exact Empty.elim f
    · exact (q.map1_id true).symm
  desc_uniq {W} p q hcomm k hk1 hk2 := by
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    have ho : ∀ x : Obj3, k.obj x = match x with | .o0 => p.obj false | .o1 => q.obj false | .o2 => q.obj true := by
      intro x; cases x
      · exact congrArg (fun F : PosetFunctor C2 W => F.obj false) hk1
      · exact congrArg (fun F : PosetFunctor C1 W => F.obj false) hk2
      · exact congrArg (fun F : PosetFunctor C1 W => F.obj true) hk2
    apply posetFunctor_ext_heq ho
    intro x y f
    cases x <;> cases y
    · exact (heq_of_eq (k.map1_id .o0)).trans (heq_id1 (ho .o0))
    · subst hk1; subst hk2; exact (heq_cast2 rfl h1 _).symm
    · exact (heq_of_eq (k.map1_comp (x := .o0) (y := .o1) (z := .o2) f ())).trans (by subst hk1; subst hk2; rfl)
    · exact Empty.elim f
    · exact (heq_of_eq (k.map1_id .o1)).trans (heq_id1 (ho .o1))
    · subst hk1; subst hk2; rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · exact (heq_of_eq (k.map1_id .o2)).trans (heq_id1 (ho .o2))

-- Pushout 4: C2 ∪^{C0} C2
def P022Hom : Obj3 → Obj3 → Type
  | .o0, .o0 | .o1, .o1 | .o2, .o2 => Unit
  | .o0, .o1 | .o1, .o2 => Bool
  | .o0, .o2 => Bool × Bool
  | _, _ => Empty

def P022Comp : {x y z : Obj3} → P022Hom x y → P022Hom y z → P022Hom x z
  | .o0, .o0, .o0, _, _ | .o1, .o1, .o1, _, _ | .o2, .o2, .o2, _, _ => ()
  | .o0, .o0, .o1, _, g | .o1, .o1, .o2, _, g | .o0, .o0, .o2, _, g => g
  | .o0, .o1, .o1, f, _ | .o1, .o2, .o2, f, _ | .o0, .o2, .o2, f, _ => f
  | .o0, .o1, .o2, f, g => (f, g)
  | .o1, .o0, _, f, _ | .o2, .o0, _, f, _ | .o2, .o1, _, f, _ => Empty.elim f
  | _, .o1, .o0, _, g | _, .o2, .o0, _, g | _, .o2, .o1, _, g => Empty.elim g

def P022Le : {x y : Obj3} → P022Hom x y → P022Hom x y → Prop
  | .o0, .o0, _, _ | .o1, .o1, _, _ | .o2, .o2, _, _ => True
  | .o0, .o1, f, g | .o1, .o2, f, g => f = false ∨ g = true
  | .o0, .o2, f, g => (f.1 = false ∨ g.1 = true) ∧ (f.2 = false ∨ g.2 = true)
  | .o1, .o0, f, _ | .o2, .o0, f, _ | .o2, .o1, f, _ => Empty.elim f

def P022 : PosetCat where
  Obj := Obj3
  Hom := P022Hom
  id1 x := match x with | .o0 => () | .o1 => () | .o2 => ()
  comp1 := P022Comp
  id1_comp1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_id1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  le2 := P022Le
  le2_refl {x y} f := by
    cases x <;> cases y
    · trivial
    · cases f <;> simp [P022Le] <;> rfl
    · rcases f with ⟨f1, f2⟩; cases f1 <;> cases f2 <;> simp [P022Le]
    · exact Empty.elim f
    · trivial
    · cases f <;> simp [P022Le] <;> rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · trivial
  le2_trans {x y} {f g h} h1 h2 := by
    cases x <;> cases y
    · trivial
    · cases f <;> cases g <;> cases h <;> simp_all [P022Le] <;> rfl
    · rcases f with ⟨f1, f2⟩; rcases g with ⟨g1, g2⟩; rcases h with ⟨h1', h2'⟩
      cases f1 <;> cases f2 <;> cases g1 <;> cases g2 <;> cases h1' <;> cases h2' <;> simp_all [P022Le]
    · exact Empty.elim f
    · trivial
    · cases f <;> cases g <;> cases h <;> simp_all [P022Le] <;> rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · trivial
  le2_antisymm {x y} {f g} h1 h2 := by
    cases x <;> cases y
    · rfl
    · cases f <;> cases g <;> simp_all [P022Le] <;> rfl
    · rcases f with ⟨f1, f2⟩; rcases g with ⟨g1, g2⟩
      cases f1 <;> cases f2 <;> cases g1 <;> cases g2 <;> simp_all [P022Le] <;> rfl
    · exact Empty.elim f
    · rfl
    · cases f <;> cases g <;> simp_all [P022Le] <;> rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · rfl
  comp1_mono {x y z} {f f'} {g g'} hf hg := by
    cases x <;> cases y <;> cases z <;> trivial

def pushout022 : PushoutIn posetCatCat (c0ToC2 true) (c0ToC2 false) where
  apex := P022
  inl :=
    { obj := fun b => match b with | true => .o1 | false => .o0
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, b => b
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun {x y} {f g} h => by cases x <;> cases y <;> trivial }
  inr :=
    { obj := fun b => match b with | true => .o2 | false => .o1
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, b => b
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun {x y} {f g} h => by cases x <;> cases y <;> trivial }
  comm := rfl
  desc {W} p q hcomm :=
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    { obj := fun x => match x with | .o0 => p.obj false | .o1 => q.obj false | .o2 => q.obj true
      map1 := fun {x y} f =>
        match x, y, f with
        | .o0, .o0, _ => W.id1 (p.obj false)
        | .o1, .o1, _ => W.id1 (q.obj false)
        | .o2, .o2, _ => W.id1 (q.obj true)
        | .o0, .o1, b => h1 ▸ p.map1 (x := false) (y := true) b
        | .o1, .o2, b => q.map1 (x := false) (y := true) b
        | .o0, .o2, (b1, b2) => W.comp1 (h1 ▸ p.map1 (x := false) (y := true) b1) (q.map1 (x := false) (y := true) b2)
        | .o1, .o0, f | .o2, .o0, f | .o2, .o1, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;>
          first | rfl | exact (W.id1_comp1 _).symm | exact (W.comp1_id1 _).symm
                | exact Empty.elim f | exact Empty.elim g
      map2 := fun {x y} {f g} h => by
        cases x <;> cases y <;>
          first | exact W.le2_refl _
                | exact map2_cast rfl h1 (p.map2 (x := false) (y := true) h)
                | exact q.map2 (x := false) (y := true) h
                | exact W.comp1_mono (map2_cast rfl h1 (p.map2 (x := false) (y := true) h.1)) (q.map2 (x := false) (y := true) h.2)
                | exact Empty.elim f }
  desc_inl {W} p q hcomm := by
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    apply posetFunctor_ext_heq (fun x => by cases x with | false => rfl | true => exact h1.symm)
    intro x y f
    cases x <;> cases y
    · exact heq_of_eq (p.map1_id false).symm
    · exact heq_cast2 rfl h1 _
    · exact Empty.elim f
    · exact (heq_id1 h1.symm).trans (heq_of_eq (p.map1_id true).symm)
  desc_inr {W} p q hcomm := by
    refine posetFunctor_ext (fun x => by cases x <;> rfl) ?_
    intro x y f
    cases x <;> cases y
    · exact (q.map1_id false).symm
    · rfl
    · exact Empty.elim f
    · exact (q.map1_id true).symm
  desc_uniq {W} p q hcomm k hk1 hk2 := by
    have h1 : p.obj true = q.obj false := congrArg (fun F : PosetFunctor C0 W => F.obj ()) hcomm
    have ho : ∀ x : Obj3, k.obj x = match x with | .o0 => p.obj false | .o1 => q.obj false | .o2 => q.obj true := by
      intro x; cases x
      · exact congrArg (fun F : PosetFunctor C2 W => F.obj false) hk1
      · exact congrArg (fun F : PosetFunctor C2 W => F.obj false) hk2
      · exact congrArg (fun F : PosetFunctor C2 W => F.obj true) hk2
    apply posetFunctor_ext_heq ho
    intro x y f
    cases x <;> cases y
    · exact (heq_of_eq (k.map1_id .o0)).trans (heq_id1 (ho .o0))
    · subst hk1; subst hk2; exact (heq_cast2 rfl h1 _).symm
    · rcases f with ⟨b1, b2⟩
      exact (heq_of_eq (k.map1_comp (x := .o0) (y := .o1) (z := .o2) b1 b2)).trans (by subst hk1; subst hk2; rfl)
    · exact Empty.elim f
    · exact (heq_of_eq (k.map1_id .o1)).trans (heq_id1 (ho .o1))
    · subst hk1; subst hk2; rfl
    · exact Empty.elim f
    · exact Empty.elim f
    · exact (heq_of_eq (k.map1_id .o2)).trans (heq_id1 (ho .o2))

-- Pushout 5: C2 ∪^{C1} C2 (objects Bool; false->true: Obj3 with o0 ≤ o1 ≤ o2)
def P122Hom : Bool → Bool → Type
  | false, false => Unit
  | true, true => Unit
  | true, false => Empty
  | false, true => Obj3

def P122Comp : {x y z : Bool} → P122Hom x y → P122Hom y z → P122Hom x z
  | false, false, false, _, _ => ()
  | false, false, true, _, g => g
  | false, true, true, f, _ => f
  | true, true, true, _, _ => ()
  | _, true, false, _, g => Empty.elim g
  | true, false, _, f, _ => Empty.elim f

def obj3Le : Obj3 → Obj3 → Prop
  | .o0, _ => True
  | .o1, .o0 => False
  | .o1, _ => True
  | .o2, .o2 => True
  | .o2, _ => False

def P122Le : {x y : Bool} → P122Hom x y → P122Hom x y → Prop
  | false, false, _, _ => True
  | true, true, _, _ => True
  | true, false, f, _ => Empty.elim f
  | false, true, f, g => obj3Le f g

def P122 : PosetCat where
  Obj := Bool
  Hom := P122Hom
  id1 x := match x with | false => () | true => ()
  comp1 := P122Comp
  id1_comp1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_id1 {x y} f := by cases x <;> cases y <;> first | rfl | exact Empty.elim f
  comp1_assoc {w x y z} f g h := by
    cases w <;> cases x <;> cases y <;> cases z <;>
      first | rfl | exact Empty.elim f | exact Empty.elim g | exact Empty.elim h
  le2 := P122Le
  le2_refl {x y} f := by
    cases x <;> cases y <;> first | trivial | (cases f <;> trivial)
  le2_trans {x y} {f g h} h1 h2 := by
    cases x <;> cases y <;>
      first | trivial | (cases f <;> cases g <;> cases h <;> simp_all [P122Le, obj3Le])
  le2_antisymm {x y} {f g} h1 h2 := by
    cases x <;> cases y <;>
      first | rfl | (cases f <;> cases g <;> simp_all [P122Le, obj3Le] <;> rfl)
  comp1_mono {x y z} {f f'} {g g'} hf hg := by
    cases x <;> cases y <;> cases z <;> trivial

def pushout122 : PushoutIn posetCatCat (c1ToC2 true) (c1ToC2 false) where
  apex := P122
  inl :=
    { obj := fun x => x
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, false => .o0
        | false, true, true => .o1
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun {x y} {f g} h => by
        cases x <;> cases y <;>
          first | trivial | (cases f <;> cases g <;> simp_all [C2, C2Le, P122, P122Le, obj3Le]) }
  inr :=
    { obj := fun x => x
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => ()
        | true, true, _ => ()
        | false, true, false => .o1
        | false, true, true => .o2
        | true, false, f => Empty.elim f
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;> rfl
      map2 := fun {x y} {f g} h => by
        cases x <;> cases y <;>
          first | trivial | (cases f <;> cases g <;> simp_all [C2, C2Le, P122, P122Le, obj3Le]) }
  comm := by
    refine posetFunctor_ext (fun _ => rfl) ?_
    intro x y f
    cases x <;> cases y <;> rfl
  desc {W} p q hcomm :=
    have h0 : p.obj false = q.obj false := congrArg (fun F : PosetFunctor C1 W => F.obj false) hcomm
    have h1 : p.obj true = q.obj true := congrArg (fun F : PosetFunctor C1 W => F.obj true) hcomm
    { obj := fun x => q.obj x
      map1 := fun {x y} f =>
        match x, y, f with
        | false, false, _ => W.id1 (q.obj false)
        | true, true, _ => W.id1 (q.obj true)
        | true, false, f => Empty.elim f
        | false, true, .o0 => h0 ▸ h1 ▸ p.map1 (x := false) (y := true) false
        | false, true, .o1 => q.map1 (x := false) (y := true) false
        | false, true, .o2 => q.map1 (x := false) (y := true) true
      map1_id := fun x => by cases x <;> rfl
      map1_comp := fun {x y z} f g => by
        cases x <;> cases y <;> cases z <;>
          first | exact (W.id1_comp1 _).symm | exact (W.comp1_id1 _).symm
                | exact Empty.elim f | exact Empty.elim g
      map2 := fun {x y} {f g} h => by
        have hmid : (h0 ▸ h1 ▸ p.map1 (x := false) (y := true) true : W.Hom (q.obj false) (q.obj true)) =
            q.map1 (x := false) (y := true) false :=
          posetFunctor_eq_map1 hcomm (x := false) (y := true) ()
        cases x <;> cases y
        · exact W.le2_refl _
        · cases f <;> cases g
          · exact W.le2_refl _
          · rw [← hmid]; exact map2_cast h0 h1 (p.map2 (x := false) (y := true) (Or.inl rfl))
          · apply W.le2_trans (g := q.map1 (x := false) (y := true) false)
            · rw [← hmid]; exact map2_cast h0 h1 (p.map2 (x := false) (y := true) (Or.inl rfl))
            · exact q.map2 (x := false) (y := true) (Or.inl rfl)
          · exact False.elim h
          · exact W.le2_refl _
          · exact q.map2 (x := false) (y := true) (Or.inl rfl)
          · exact False.elim h
          · exact False.elim h
          · exact W.le2_refl _
        · exact Empty.elim f
        · exact W.le2_refl _ }
  desc_inl {W} p q hcomm := by
    have h0 : p.obj false = q.obj false := congrArg (fun F : PosetFunctor C1 W => F.obj false) hcomm
    have h1 : p.obj true = q.obj true := congrArg (fun F : PosetFunctor C1 W => F.obj true) hcomm
    have hmid : (h0 ▸ h1 ▸ p.map1 (x := false) (y := true) true : W.Hom (q.obj false) (q.obj true)) =
        q.map1 (x := false) (y := true) false :=
      posetFunctor_eq_map1 hcomm (x := false) (y := true) ()
    apply posetFunctor_ext_heq (fun x => by cases x with | false => exact h0.symm | true => exact h1.symm)
    intro x y f
    cases x <;> cases y
    · exact (heq_id1 h0.symm).trans (heq_of_eq (p.map1_id false).symm)
    · cases f with
      | false => exact heq_cast2 h0 h1 _
      | true => exact (heq_of_eq hmid.symm).trans (heq_cast2 h0 h1 _)
    · exact Empty.elim f
    · exact (heq_id1 h1.symm).trans (heq_of_eq (p.map1_id true).symm)
  desc_inr {W} p q hcomm := by
    refine posetFunctor_ext (fun x => by cases x <;> rfl) ?_
    intro x y f
    cases x <;> cases y
    · exact (q.map1_id false).symm
    · cases f <;> rfl
    · exact Empty.elim f
    · exact (q.map1_id true).symm
  desc_uniq {W} p q hcomm k hk1 hk2 := by
    have h0 : p.obj false = q.obj false := congrArg (fun F : PosetFunctor C1 W => F.obj false) hcomm
    have h1 : p.obj true = q.obj true := congrArg (fun F : PosetFunctor C1 W => F.obj true) hcomm
    have ho : ∀ x : Bool, k.obj x = q.obj x := fun x => congrArg (fun F : PosetFunctor C2 W => F.obj x) hk2
    apply posetFunctor_ext_heq ho
    intro x y f
    cases x <;> cases y
    · exact (heq_of_eq (k.map1_id false)).trans (heq_id1 (ho false))
    · cases f
      · subst hk1; subst hk2; exact (heq_cast2 h0 h1 _).symm
      · subst hk1; subst hk2; rfl
      · subst hk1; subst hk2; rfl
    · exact Empty.elim f
    · exact (heq_of_eq (k.map1_id true)).trans (heq_id1 (ho true))

def c1Nerve : NerveFunctor posetCatCat unitCat where
  obj X :=
    { obj := fun _ => PosetFunctor C1 X
      map := fun _ f => f
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  map F :=
    { app := fun _ g => posetCatCat.comp g F
      natural := fun _ _ => rfl }
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := rfl

def gaunt2System : GlobularCellSystem.{1} 2 where
  G := posetCatCat
  Upsilon := unitCat
  nu := c1Nerve
  cell x := match x.1 with | 0 => C0 | 1 => C1 | _ => C2
  srcIncl i k hik :=
    match i, k with
    | ⟨0, _⟩, ⟨1, _⟩ => c0ToC1 false
    | ⟨0, _⟩, ⟨2, _⟩ => c0ToC2 false
    | ⟨1, _⟩, ⟨2, _⟩ => c1ToC2 false
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => False.elim (by dsimp only at hik; omega)
    | ⟨_ + 3, hi⟩, _ => False.elim (by omega)
    | _, ⟨_ + 3, hk⟩ => False.elim (by omega)
  tgtIncl i k hik :=
    match i, k with
    | ⟨0, _⟩, ⟨1, _⟩ => c0ToC1 true
    | ⟨0, _⟩, ⟨2, _⟩ => c0ToC2 true
    | ⟨1, _⟩, ⟨2, _⟩ => c1ToC2 true
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => False.elim (by dsimp only at hik; omega)
    | ⟨_ + 3, hi⟩, _ => False.elim (by omega)
    | _, ⟨_ + 3, hk⟩ => False.elim (by omega)
  embed a b hab :=
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => posetCatCat.id C0
    | ⟨1, _⟩, ⟨1, _⟩ => posetCatCat.id C1
    | ⟨2, _⟩, ⟨2, _⟩ => posetCatCat.id C2
    | ⟨0, _⟩, ⟨1, _⟩ => c0ToC1 false
    | ⟨0, _⟩, ⟨2, _⟩ => c0ToC2 false
    | ⟨1, _⟩, ⟨2, _⟩ => c1ToC2 false
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => False.elim (by dsimp only at hab; omega)
    | ⟨_ + 3, ha⟩, _ => False.elim (by omega)
    | _, ⟨_ + 3, hb⟩ => False.elim (by omega)
  retract a b hab :=
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => posetCatCat.id C0
    | ⟨1, _⟩, ⟨1, _⟩ => posetCatCat.id C1
    | ⟨2, _⟩, ⟨2, _⟩ => posetCatCat.id C2
    | ⟨0, _⟩, ⟨1, _⟩ => toC0 C1
    | ⟨0, _⟩, ⟨2, _⟩ => toC0 C2
    | ⟨1, _⟩, ⟨2, _⟩ => c2ToC1
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => False.elim (by dsimp only at hab; omega)
    | ⟨_ + 3, ha⟩, _ => False.elim (by omega)
    | _, ⟨_ + 3, hb⟩ => False.elim (by omega)
  retract_embed a b hab := by
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩ =>
      change posetCatCat.comp (c1ToC2 false) c2ToC1 = posetCatCat.id C1
      refine posetFunctor_ext (fun _ => rfl) ?_
      intro x y f; cases x <;> cases y <;> first | rfl | exact Empty.elim f
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (by dsimp only at hab; omega)
    | ⟨_ + 3, ha⟩, _ => exact False.elim (by omega)
    | _, ⟨_ + 3, hb⟩ => exact False.elim (by omega)
  embed_src i a b hia hab := by
    match i, a, b with
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨0, _⟩, _ | ⟨2, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _ =>
      exact False.elim (by dsimp only at hia; omega)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
      exact False.elim (by dsimp only at hab; omega)
    | ⟨_ + 3, hi⟩, _, _ => exact False.elim (by omega)
    | _, ⟨_ + 3, ha⟩, _ => exact False.elim (by omega)
    | _, _, ⟨_ + 3, hb⟩ => exact False.elim (by omega)
  embed_tgt i a b hia hab := by
    match i, a, b with
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨0, _⟩, _ | ⟨2, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _ =>
      exact False.elim (by dsimp only at hia; omega)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
      exact False.elim (by dsimp only at hab; omega)
    | ⟨_ + 3, hi⟩, _, _ => exact False.elim (by omega)
    | _, ⟨_ + 3, ha⟩, _ => exact False.elim (by omega)
    | _, _, ⟨_ + 3, hb⟩ => exact False.elim (by omega)
  retract_src i a b hia hab := by
    match i, a, b with
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨0, _⟩, _ | ⟨2, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _ =>
      exact False.elim (by dsimp only at hia; omega)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
      exact False.elim (by dsimp only at hab; omega)
    | ⟨_ + 3, hi⟩, _, _ => exact False.elim (by omega)
    | _, ⟨_ + 3, ha⟩, _ => exact False.elim (by omega)
    | _, _, ⟨_ + 3, hb⟩ => exact False.elim (by omega)
  retract_tgt i a b hia hab := by
    match i, a, b with
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨0, _⟩, _ | ⟨2, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _ =>
      exact False.elim (by dsimp only at hia; omega)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
      exact False.elim (by dsimp only at hab; omega)
    | ⟨_ + 3, hi⟩, _, _ => exact False.elim (by omega)
    | _, ⟨_ + 3, ha⟩, _ => exact False.elim (by omega)
    | _, _, ⟨_ + 3, hb⟩ => exact False.elim (by omega)
  cellPushout i j k hij hik :=
    match i, j, k with
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => pushout011
    | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => pushout012
    | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => pushout021
    | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => pushout022
    | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩ => pushout122
    | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨0, _⟩, _ | ⟨2, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _ =>
      False.elim (by dsimp only at hij; omega)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
      False.elim (by dsimp only at hik; omega)
    | ⟨_ + 3, hi⟩, _, _ => False.elim (by omega)
    | _, ⟨_ + 3, hj⟩, _ => False.elim (by omega)
    | _, _, ⟨_ + 3, hk⟩ => False.elim (by omega)

def composite02 : PosetFunctor C1 P012 where
  obj b := match b with | true => .o2 | false => .o0
  map1 {x y} f :=
    match x, y, f with
    | false, false, _ => ()
    | true, true, _ => ()
    | false, true, _ => false
    | true, false, f => Empty.elim f
  map1_id x := by cases x <;> rfl
  map1_comp {x y z} f g := by
    cases x <;> cases y <;> cases z <;> rfl
  map2 {x y} {f g} _ := by
    cases x <;> cases y <;> first | trivial | exact Or.inl rfl

lemma part3 :
    ∃ (S : GlobularCellSystem.{1} 2) (c1 : S.Upsilon.Obj),
      S.G = posetCatCat ∧
      ¬ IsSurjAt
          (pastingMap S ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
            Nat.zero_lt_one Nat.zero_lt_two).hom c1 ∧
      ∀ (S00 : PShMor S.Upsilon → Prop),
        (∀ f, EqualDimPasting S f → S00 f) →
        IsLocalEquiv S00
          (pastingMap S ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
            Nat.zero_lt_one Nat.zero_lt_two).hom := by
  refine ⟨gaunt2System, (), rfl, ?_, ?_⟩
  · intro hsurj
    rcases hsurj composite02 with ⟨x, hx⟩
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl f =>
        have h2 : pushout012.inl.obj (f.obj true) = .o2 :=
          congrArg (fun F : PosetFunctor C1 P012 => F.obj true) hx
        cases h : f.obj true <;> simp [pushout012, h] at h2
      | inr g =>
        have h0 : pushout012.inr.obj (g.obj false) = .o0 :=
          congrArg (fun F : PosetFunctor C1 P012 => F.obj false) hx
        cases h : g.obj false <;> simp [pushout012, h] at h0
  · intro S00 hS00
    exact part1 2 gaunt2System S00 hS00 ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
      Nat.zero_lt_one Nat.zero_lt_two

end OMA.P_mo_507760

theorem OMA.solution : type_of% @OMA.S_mo_507760.main :=
  ⟨OMA.P_mo_507760.part1, OMA.P_mo_507760.part2, OMA.P_mo_507760.part3⟩
