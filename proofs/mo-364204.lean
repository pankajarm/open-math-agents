import OMAStatements.S_mo_364204

open OMA.S_mo_364204

namespace OMA_mo_364204

-- ============================================================================
-- Section 0: Abelian group & structure extensionality helpers
-- ============================================================================

private lemma ab_neg_add (M : AbGroup) (a : M.G) : M.add (M.neg a) a = M.zero := by
  rw [M.add_comm, M.add_neg]

private lemma ab_neg_zero (M : AbGroup) : M.neg M.zero = M.zero := by
  have h := M.add_neg M.zero
  rw [M.zero_add] at h
  exact h

private lemma ab_neg_unique (M : AbGroup) (a b : M.G) (h : M.add a b = M.zero) : b = M.neg a := by
  have h1 : M.add (M.neg a) (M.add a b) = M.neg a := by rw [h, M.add_zero]
  rw [← M.add_assoc, ab_neg_add, M.zero_add] at h1
  exact h1

private lemma ab_neg_add_distrib (M : AbGroup) (a b : M.G) :
    M.neg (M.add a b) = M.add (M.neg a) (M.neg b) := by
  symm
  apply ab_neg_unique
  rw [M.add_assoc, ← M.add_assoc b, M.add_comm b (M.neg a), M.add_assoc (M.neg a),
      M.add_neg, M.add_zero, M.add_neg]

private lemma ab_neg_neg (M : AbGroup) (a : M.G) : M.neg (M.neg a) = a := by
  symm
  exact ab_neg_unique M (M.neg a) a (ab_neg_add M a)

private lemma ab_add_eq_sub (M : AbGroup) (a b c : M.G) (h : M.add a b = c) :
    a = M.add c (M.neg b) := by
  rw [← h, M.add_assoc, M.add_neg, M.add_zero]

private lemma ab_sub_eq_add (M : AbGroup) (a b c : M.G) (h : a = M.add c (M.neg b)) :
    M.add a b = c := by
  rw [h, M.add_assoc, ab_neg_add, M.add_zero]

private lemma ab_add_neg_cancel_right (M : AbGroup) (a b : M.G) :
    M.add (M.add a b) (M.neg b) = a := by
  rw [M.add_assoc, M.add_neg, M.add_zero]

private lemma ab_sub_add_cancel (M : AbGroup) (a b c : M.G) :
    M.add (M.add a (M.neg b)) (M.add b (M.neg c)) = M.add a (M.neg c) := by
  rw [M.add_assoc, ← M.add_assoc (M.neg b), ab_neg_add, M.zero_add]

private lemma ab_sub_zero_eq (M : AbGroup) (a b : M.G) (h : M.add (M.neg a) b = M.zero) :
    a = b := by
  have h1 := ab_neg_unique M (M.neg a) b h
  rw [ab_neg_neg] at h1
  exact h1.symm

private lemma ab_eq_of_sub_eq_zero (M : AbGroup) (a b : M.G) (h : a = b) :
    M.add (M.neg a) b = M.zero := by
  rw [h, ab_neg_add]

private lemma abHom_ext {M N : AbGroup} {f g : AbHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hfun : _ = _ := funext h
  cases hfun
  rfl

private lemma chainMap_ext {X Y : ChainComplex} {f g : ChainMap X Y}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext (fun n => abHom_ext (h n))
  cases hf
  rfl

private lemma chainNatTrans_ext {C : SmallCat} {A B : ChainDiagram C} {u v : ChainNatTrans A B}
    (h : ∀ X n x, ((u.app X).f n).toFun x = ((v.app X).f n).toFun x) : u = v := by
  cases u; cases v
  have ha : _ = _ := funext (fun X => chainMap_ext (h X))
  cases ha
  rfl

private lemma chainNullHomotopy_ext {X Y : ChainComplex} {f : ChainMap X Y}
    {h1 h2 : ChainNullHomotopy f}
    (h : ∀ n x, (h1.h n).toFun x = (h2.h n).toFun x) : h1 = h2 := by
  cases h1; cases h2
  have hh : _ = _ := funext (fun n => abHom_ext (h n))
  cases hh
  rfl

private lemma chainHomotopy_ext {X Y : ChainComplex} {f g : ChainMap X Y}
    {s1 s2 : ChainHomotopy f g}
    (h : ∀ n x, (s1.s n).toFun x = (s2.s n).toFun x) : s1 = s2 := by
  cases s1; cases s2
  have hs : _ = _ := funext (fun n => abHom_ext (h n))
  cases hs
  rfl

private lemma functorialNullHomotopy_ext {C : SmallCat} {A D : ChainDiagram C}
    {τ : ChainNatTrans A D} {h1 h2 : FunctorialNullHomotopy τ}
    (h : ∀ X n x, ((h1.atObj X).h n).toFun x = ((h2.atObj X).h n).toFun x) : h1 = h2 := by
  cases h1; cases h2
  have ha : _ = _ := funext (fun X => chainNullHomotopy_ext (h X))
  cases ha
  rfl

private lemma functorialHomotopy_ext {C : SmallCat} {A B : ChainDiagram C}
    {α β : ChainNatTrans A B} {s1 s2 : FunctorialHomotopy α β}
    (h : ∀ X n x, ((s1.atObj X).s n).toFun x = ((s2.atObj X).s n).toFun x) : s1 = s2 := by
  cases s1; cases s2
  have ha : _ = _ := funext (fun X => chainHomotopy_ext (h X))
  cases ha
  rfl

-- ============================================================================
-- Section 1: Part 1 — Mapping Cone Lifting Equivalence
-- ============================================================================

private def coneToLift {C : SmallCat} {A B C_ : ChainDiagram C}
    (u : ChainNatTrans B C_) (α : ChainNatTrans A C_)
    (h : FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α)) :
    Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β) :=
  let β : ChainNatTrans A B := {
    app := fun X => {
      f := fun n => {
        toFun := fun x => (((h.atObj X).h n).toFun x).2
        map_zero := congrArg Prod.snd ((h.atObj X).h n).map_zero
        map_add := fun a b => congrArg Prod.snd (((h.atObj X).h n).map_add a b)
        map_neg := fun a => congrArg Prod.snd (((h.atObj X).h n).map_neg a)
      }
      comm := fun n x => by
        have hsucc := congrArg Prod.snd ((h.atObj X).atSucc n x)
        exact ab_sub_zero_eq ((B.obj X).deg n) _ _ hsucc
    }
    nat := fun f n x => congrArg Prod.snd (h.nat f n x)
  }
  let s : FunctorialHomotopy α (ChainNatTrans.comp u β) := {
    atObj := fun X => {
      s := fun n => {
        toFun := fun x => (((h.atObj X).h n).toFun x).1
        map_zero := congrArg Prod.fst ((h.atObj X).h n).map_zero
        map_add := fun a b => congrArg Prod.fst (((h.atObj X).h n).map_add a b)
        map_neg := fun a => congrArg Prod.fst (((h.atObj X).h n).map_neg a)
      }
      at0 := fun x => by
        have h0 := (h.atObj X).at0 x
        exact ab_add_eq_sub ((C_.obj X).deg 0) _ _ _ h0
      atSucc := fun n x => by
        have hsucc := congrArg Prod.fst ((h.atObj X).atSucc n x)
        dsimp only [coneDiagram, mappingCone, abProd, coneIncl, ChainNatTrans.comp, ChainMap.comp] at hsucc ⊢
        -- hsucc : (d_C (s_{n+1} x) + u_{n+1} (β_{n+1} x)) + s_n (d_A x) = α_{n+1} x
        have hrearr : ((C_.obj X).deg (n + 1)).add
            (((C_.obj X).deg (n + 1)).add
              (((C_.obj X).d (n + 1)).toFun ((((h.atObj X).h (n + 1)).toFun x).1))
              ((((h.atObj X).h n).toFun (((A.obj X).d n).toFun x)).1))
            (((u.app X).f (n + 1)).toFun ((((h.atObj X).h (n + 1)).toFun x).2)) =
            ((α.app X).f (n + 1)).toFun x := by
          rw [((C_.obj X).deg (n + 1)).add_assoc,
              ((C_.obj X).deg (n + 1)).add_comm ((((h.atObj X).h n).toFun (((A.obj X).d n).toFun x)).1),
              ← ((C_.obj X).deg (n + 1)).add_assoc]
          exact hsucc
        exact ab_add_eq_sub ((C_.obj X).deg (n + 1)) _ _ _ hrearr
    }
    nat := fun f n x => congrArg Prod.fst (h.nat f n x)
  }
  ⟨β, s⟩

private def coneFromLift {C : SmallCat} {A B C_ : ChainDiagram C}
    (u : ChainNatTrans B C_) (α : ChainNatTrans A C_)
    (p : Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β)) :
    FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α) :=
  let β := p.1
  let s := p.2
  {
    atObj := fun X => {
      h := fun n => {
        toFun := fun x => (((s.atObj X).s n).toFun x, ((β.app X).f n).toFun x)
        map_zero := Prod.ext ((s.atObj X).s n).map_zero ((β.app X).f n).map_zero
        map_add := fun a b => Prod.ext (((s.atObj X).s n).map_add a b) (((β.app X).f n).map_add a b)
        map_neg := fun a => Prod.ext (((s.atObj X).s n).map_neg a) (((β.app X).f n).map_neg a)
      }
      at0 := fun x => by
        dsimp only [coneDiagram, mappingCone, coneIncl, ChainNatTrans.comp, ChainMap.comp]
        exact ab_sub_eq_add ((C_.obj X).deg 0) _ _ _ ((s.atObj X).at0 x)
      atSucc := fun n x => by
        dsimp only [coneDiagram, mappingCone, abProd, coneIncl, ChainNatTrans.comp, ChainMap.comp]
        apply Prod.ext
        · have hs := ab_sub_eq_add ((C_.obj X).deg (n + 1)) _ _ _ ((s.atObj X).atSucc n x)
          dsimp only [ChainNatTrans.comp, ChainMap.comp] at hs
          rw [((C_.obj X).deg (n + 1)).add_assoc,
              ((C_.obj X).deg (n + 1)).add_comm (((u.app X).f (n + 1)).toFun (((β.app X).f (n + 1)).toFun x)),
              ← ((C_.obj X).deg (n + 1)).add_assoc]
          exact hs
        · exact ab_eq_of_sub_eq_zero ((B.obj X).deg n) _ _ ((β.app X).comm n x)
    }
    nat := fun f n x => Prod.ext (s.nat f n x) (β.nat f n x)
  }

private lemma part1 (C : SmallCat) (A B C_ : ChainDiagram C)
    (u : ChainNatTrans B C_) (α : ChainNatTrans A C_) :
    ∃ (toLift : FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α) →
          Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β))
      (fromLift : (Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β)) →
          FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α)),
      (∀ h, fromLift (toLift h) = h) ∧
      (∀ p, toLift (fromLift p) = p) := by
  refine ⟨coneToLift u α, coneFromLift u α, ?_, ?_⟩
  · intro h
    exact functorialNullHomotopy_ext (fun X n x => Prod.ext rfl rfl)
  · intro p
    cases p with
    | mk β s =>
      have hβ : (coneToLift u α (coneFromLift u α ⟨β, s⟩)).1 = β :=
        chainNatTrans_ext (fun _ _ _ => rfl)
      have hs : (coneToLift u α (coneFromLift u α ⟨β, s⟩)).2 =
          (by rw [hβ]; exact s) := by
        cases hβ
        exact functorialHomotopy_ext (fun _ _ _ => rfl)
      exact Sigma.ext hβ (by
        cases hβ
        exact heq_of_eq hs)

-- ============================================================================
-- Section 2: Part 2 — Obstruction 1-Cocycle & π₁-Vanishing Coherence
-- ============================================================================

private def defectMap {C : SmallCat} {A D : ChainDiagram C} (τ : ChainNatTrans A D)
    (h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X))
    {X Y : C.Obj} (f : C.Hom X Y) : Shift1Map (A.obj X) (D.obj Y) where
  g := fun n => {
    toFun := fun x =>
      ((D.obj Y).deg (n + 1)).add
        (((D.map f).f (n + 1)).toFun (((h X).h n).toFun x))
        (((D.obj Y).deg (n + 1)).neg (((h Y).h n).toFun (((A.map f).f n).toFun x)))
    map_zero := by
      rw [((h X).h n).map_zero, ((D.map f).f (n + 1)).map_zero,
          ((A.map f).f n).map_zero, ((h Y).h n).map_zero,
          ab_neg_zero, ((D.obj Y).deg (n + 1)).zero_add]
    map_add := fun a b => by
      rw [((h X).h n).map_add, ((D.map f).f (n + 1)).map_add,
          ((A.map f).f n).map_add, ((h Y).h n).map_add,
          ab_neg_add_distrib]
      rw [((D.obj Y).deg (n + 1)).add_assoc,
          ← ((D.obj Y).deg (n + 1)).add_assoc (((D.map f).f (n + 1)).toFun (((h X).h n).toFun b)),
          ((D.obj Y).deg (n + 1)).add_comm (((D.map f).f (n + 1)).toFun (((h X).h n).toFun b)),
          ((D.obj Y).deg (n + 1)).add_assoc, ← ((D.obj Y).deg (n + 1)).add_assoc]
    map_neg := fun a => by
      rw [((h X).h n).map_neg, ((D.map f).f (n + 1)).map_neg,
          ((A.map f).f n).map_neg, ((h Y).h n).map_neg,
          ab_neg_add_distrib]
  }
  at0 := fun x => by
    dsimp only
    rw [((D.obj Y).d 0).map_add, ((D.obj Y).d 0).map_neg,
        (D.map f).comm 0, (h X).at0 x, (h Y).at0, τ.nat f 0 x,
        ((D.obj Y).deg 0).add_neg]
  atSucc := fun n x => by
    dsimp only
    rw [((D.obj Y).d (n + 1)).map_add, ((D.obj Y).d (n + 1)).map_neg,
        (D.map f).comm (n + 1), ← (A.map f).comm n x]
    -- Rearrange: (D(f) (d_D (h_X x)) - d_D (h_Y (A(f) x))) + (D(f) (h_X (d_A x)) - h_Y (d_A (A(f) x)))
    -- = D(f) (d_D (h_X x) + h_X (d_A x)) - (d_D (h_Y (A(f) x)) + h_Y (d_A (A(f) x)))
    -- = D(f) (τ_X x) - τ_Y (A(f) x) = 0!
    let M := (D.obj Y).deg (n + 1)
    let a1 := ((D.map f).f (n + 1)).toFun (((D.obj X).d (n + 1)).toFun (((h X).h (n + 1)).toFun x))
    let b1 := ((D.obj Y).d (n + 1)).toFun (((h Y).h (n + 1)).toFun (((A.map f).f (n + 1)).toFun x))
    let a2 := ((D.map f).f (n + 1)).toFun (((h X).h n).toFun (((A.obj X).d n).toFun x))
    let b2 := ((h Y).h n).toFun (((A.obj Y).d n).toFun (((A.map f).f (n + 1)).toFun x))
    change M.add (M.add a1 (M.neg b1)) (M.add a2 (M.neg b2)) = M.zero
    have hrearr : M.add (M.add a1 (M.neg b1)) (M.add a2 (M.neg b2)) =
        M.add (M.add a1 a2) (M.neg (M.add b1 b2)) := by
      rw [ab_neg_add_distrib, M.add_assoc, ← M.add_assoc (M.neg b1),
          M.add_comm (M.neg b1) a2, M.add_assoc, ← M.add_assoc]
    rw [hrearr]
    have ha : M.add a1 a2 = ((D.map f).f (n + 1)).toFun (((τ.app X).f (n + 1)).toFun x) := by
      dsimp only [a1, a2]
      rw [← ((D.map f).f (n + 1)).map_add, (h X).atSucc n x]
    have hb : M.add b1 b2 = ((τ.app Y).f (n + 1)).toFun (((A.map f).f (n + 1)).toFun x) :=
      (h Y).atSucc n (((A.map f).f (n + 1)).toFun x)
    rw [ha, hb, τ.nat f (n + 1) x, M.add_neg]

private lemma part2_cocycle (C : SmallCat) (A D : ChainDiagram C) (τ : ChainNatTrans A D)
    (h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X)) :
    ∃ δ : ∀ {X Y : C.Obj}, C.Hom X Y → Shift1Map (A.obj X) (D.obj Y),
      (∀ {X Y : C.Obj} (f : C.Hom X Y) (n : Nat) (x : ((A.obj X).deg n).G),
        ((δ f).g n).toFun x =
          ((D.obj Y).deg (n + 1)).add
            (((D.map f).f (n + 1)).toFun (((h X).h n).toFun x))
            (((D.obj Y).deg (n + 1)).neg (((h Y).h n).toFun (((A.map f).f n).toFun x)))) ∧
      (∀ (X : C.Obj) (n : Nat) (x : ((A.obj X).deg n).G),
        ((δ (C.id X)).g n).toFun x = ((D.obj X).deg (n + 1)).zero) ∧
      (∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) (n : Nat) (x : ((A.obj X).deg n).G),
        ((δ (C.comp g f)).g n).toFun x =
          ((D.obj Z).deg (n + 1)).add
            (((D.map g).f (n + 1)).toFun (((δ f).g n).toFun x))
            (((δ g).g n).toFun (((A.map f).f n).toFun x))) := by
  refine ⟨fun f => defectMap τ h f, fun _ _ _ => rfl, ?_, ?_⟩
  · intro X n x
    dsimp only [defectMap]
    rw [D.map_id, A.map_id, ((D.obj X).deg (n + 1)).add_neg]
  · intro X Y Z g f n x
    dsimp only [defectMap]
    rw [D.map_comp, A.map_comp, ((D.map g).f (n + 1)).map_add, ((D.map g).f (n + 1)).map_neg]
    exact (ab_sub_add_cancel ((D.obj Z).deg (n + 1)) _ _ _).symm

private lemma part2_coherence (C : SmallCat) (A D : ChainDiagram C) (τ : ChainNatTrans A D)
    (hpt : ∀ X : C.Obj, Nonempty (ChainNullHomotopy (τ.app X)))
    (hpi1 : ∀ (X Y : C.Obj) (δ : Shift1Map (A.obj X) (D.obj Y)), Nonempty (Shift1NullHomotopy δ)) :
    Nonempty (CoherentNullHomotopy τ) := by
  let h : ∀ X : C.Obj, ChainNullHomotopy (τ.app X) := fun X => Classical.choice (hpt X)
  refine ⟨{
    atObj := h
    coh := fun {X Y} f => by
      let nh : Shift1NullHomotopy (defectMap τ h f) := Classical.choice (hpi1 X Y (defectMap τ h f))
      exact ⟨nh.k, nh.at0, nh.atSucc⟩
  }⟩

-- ============================================================================
-- Section 3: Part 3 — Counterexample on ArrowCat
-- ============================================================================

private lemma part3_pi0_zero (x y : ArrowCat.Obj) (φ : ChainMap (cexA.obj x) (cexD.obj y)) :
    Nonempty (ChainNullHomotopy φ) := by
  cases y with
  | false =>
    refine ⟨{
      h := fun _ => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
      at0 := fun _ => rfl
      atSucc := fun _ _ => rfl
    }⟩
  | true =>
    cases x with
    | false =>
      refine ⟨{
        h := fun n => match n with
          | 0 => { toFun := fun _ => (0 : Int), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
          | _ + 1 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        at0 := fun _ => rfl
        atSucc := fun n x => by
          cases n with
          | zero =>
            have h0 : (φ.f 1).toFun x = (0 : Int) := by
              have hx : x = () := rfl
              rw [hx]
              exact (φ.f 1).map_zero
            exact h0.symm
          | succ _ => rfl
      }⟩
    | true =>
      refine ⟨{
        h := fun n => match n with
          | 0 => {
              toFun := fun z => (φ.f 1).toFun z
              map_zero := (φ.f 1).map_zero
              map_add := fun a b => (φ.f 1).map_add a b
              map_neg := fun a => (φ.f 1).map_neg a
            }
          | _ + 1 => { toFun := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl }
        at0 := fun _ => rfl
        atSucc := fun n x => by
          cases n with
          | zero =>
            exact Int.zero_add ((φ.f 1).toFun x)
          | succ _ => rfl
      }⟩

private lemma part3_no_coh : ¬ Nonempty (CoherentNullHomotopy cexTau) := by
  rintro ⟨c⟩
  let v : Int := ((c.atObj true).h 0).toFun (1 : Int)
  have h1 : v = (1 : Int) := by
    have hs : (0 : Int) + v = (1 : Int) := (c.atObj true).atSucc 0 (1 : Int)
    rw [Int.zero_add] at hs
    exact hs
  let f : ArrowCat.Hom false true := ⟨Or.inl rfl⟩
  rcases c.coh f with ⟨k, hk0, _⟩
  have h0 : (0 : Int) = (0 : Int) + -v := hk0 (1 : Int)
  rw [h1] at h0
  exact absurd h0 (by decide)

private lemma part3_no_func : ¬ Nonempty (FunctorialNullHomotopy cexTau) := by
  rintro ⟨h⟩
  let v : Int := ((h.atObj true).h 0).toFun (1 : Int)
  have h1 : v = (1 : Int) := by
    have hs : (0 : Int) + v = (1 : Int) := (h.atObj true).atSucc 0 (1 : Int)
    rw [Int.zero_add] at hs
    exact hs
  let f : ArrowCat.Hom false true := ⟨Or.inl rfl⟩
  have hnat : (0 : Int) = v := h.nat f 0 (1 : Int)
  rw [h1] at hnat
  exact absurd hnat (by decide)

private lemma part3_no_lift :
    ¬ ∃ β : ChainNatTrans cexA zeroDiagram,
      Nonempty (FunctorialHomotopy cexTau (ChainNatTrans.comp zeroToCexD β)) := by
  rintro ⟨β, ⟨s⟩⟩
  let v : Int := ((s.atObj true).s 0).toFun (1 : Int)
  have h1 : v = (1 : Int) := by
    have hs : (0 : Int) + v = (1 : Int) + -(0 : Int) := (s.atObj true).atSucc 0 (1 : Int)
    rw [Int.zero_add] at hs
    exact hs
  let f : ArrowCat.Hom false true := ⟨Or.inl rfl⟩
  have hnat : (0 : Int) = v := s.nat f 0 (1 : Int)
  rw [h1] at hnat
  exact absurd hnat (by decide)

end OMA_mo_364204

theorem OMA.solution : type_of% @OMA.S_mo_364204.main := by
  exact ⟨OMA_mo_364204.part1,
         ⟨OMA_mo_364204.part2_cocycle, OMA_mo_364204.part2_coherence⟩,
         ⟨OMA_mo_364204.part3_pi0_zero,
          OMA_mo_364204.part3_no_coh,
          OMA_mo_364204.part3_no_func,
          OMA_mo_364204.part3_no_lift⟩⟩
