import OMAStatements.S_mo_474030

namespace OMA.S_mo_474030

-- ============================================================================
-- Part 1: Group Tannaka Reconstruction (BG)
-- ============================================================================

private lemma grp_mul_right_inv (G : Grp) (g : G.Carrier) : G.mul g (G.inv g) = G.one := by
  have h1 : G.mul (G.inv (G.inv g)) (G.mul (G.inv g) (G.mul g (G.inv g))) =
      G.mul (G.inv (G.inv g)) (G.inv g) := by
    rw [← G.mul_assoc (G.inv g) g (G.inv g), G.mul_left_inv, G.one_mul]
  rw [← G.mul_assoc (G.inv (G.inv g)) (G.inv g) _, G.mul_left_inv, G.one_mul] at h1
  exact h1

private lemma grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rw [G.mul_one] at h
  exact h

private lemma grp_inv_mul (G : Grp) (g h : G.Carrier) :
    G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
  have h1 : G.mul (G.inv (G.mul g h)) (G.mul (G.mul g h) (G.mul (G.inv h) (G.inv g))) =
      G.mul (G.inv (G.mul g h)) G.one := by
    rw [G.mul_assoc g h _, ← G.mul_assoc h (G.inv h) _, grp_mul_right_inv, G.one_mul,
      grp_mul_right_inv]
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h1
  exact h1.symm

private lemma fiberAut_ext {G : Grp} {η θ : FiberAut G}
    (happ : ∀ A a, η.app A a = θ.app A a) : η = θ := by
  have hinv : ∀ A a, η.inv A a = θ.inv A a := fun A a => by
    have h1 := congrArg (η.inv A) (θ.right_inv A a)
    rw [← happ A (θ.inv A a), η.left_inv] at h1
    exact h1.symm
  cases η with | mk a1 i1 l1 r1 n1 =>
  cases θ with | mk a2 i2 l2 r2 n2 =>
  have ha : a1 = a2 := funext fun A => funext fun a => happ A a
  have hi : i1 = i2 := funext fun A => funext fun a => hinv A a
  subst ha; subst hi; rfl

private def regAction (G : Grp) : GAction G where
  Carrier := G.Carrier
  act := G.mul
  act_one := G.one_mul
  act_mul := G.mul_assoc

private lemma group_tannaka (G : Grp) :
    ∃ (inv : FiberAut G → G.Carrier),
      (tannakaHom G G.one = fiberAutId G) ∧
      (∀ g h : G.Carrier,
        tannakaHom G (G.mul g h) = fiberAutComp (tannakaHom G g) (tannakaHom G h)) ∧
      (∀ g : G.Carrier, inv (tannakaHom G g) = g) ∧
      (∀ η : FiberAut G, tannakaHom G (inv η) = η) := by
  refine ⟨fun η => η.app (regAction G) G.one, ?_, ?_, ?_, ?_⟩
  · apply fiberAut_ext
    intro A a
    exact A.act_one a
  · intro g h
    apply fiberAut_ext
    intro A a
    exact A.act_mul g h a
  · intro g
    exact G.mul_one g
  · intro η
    apply fiberAut_ext
    intro A a
    let ev : GActionHom (regAction G) A :=
      { toFun := fun g => A.act g a
        map_act := fun g h => A.act_mul g h a }
    have hnat := η.nat ev G.one
    dsimp [ev] at hnat
    rw [A.act_one] at hnat
    exact hnat

-- ============================================================================
-- Part 2: General Groupoid Yoneda-Tannaka Reconstruction
-- ============================================================================

private lemma fiberNatIso_ext {X : Groupoid} {x y : X.Obj} {η θ : FiberNatIso X x y}
    (happ : ∀ F a, η.app F a = θ.app F a) : η = θ := by
  have hinv : ∀ F b, η.inv F b = θ.inv F b := fun F b => by
    have h1 := congrArg (η.inv F) (θ.right_inv F b)
    rw [← happ F (θ.inv F b), η.left_inv] at h1
    exact h1.symm
  cases η with | mk a1 i1 l1 r1 n1 =>
  cases θ with | mk a2 i2 l2 r2 n2 =>
  have ha : a1 = a2 := funext fun F => funext fun a => happ F a
  have hi : i1 = i2 := funext fun F => funext fun b => hinv F b
  subst ha; subst hi; rfl

private def yonedaSys (X : Groupoid) (x : X.Obj) : LocalSys X where
  obj := fun z => X.Hom x z
  map := fun f h => X.comp f h
  map_id := fun _ h => X.id_comp h
  map_comp := fun g f h => X.comp_assoc g f h

private lemma groupoid_tannaka (X : Groupoid) :
    (∀ x : X.Obj, parallelTransport X (X.id x) = fiberNatIsoId X x) ∧
    (∀ (x y z : X.Obj) (g : X.Hom y z) (f : X.Hom x y),
      parallelTransport X (X.comp g f) =
        fiberNatIsoComp X (parallelTransport X g) (parallelTransport X f)) ∧
    (∀ x y : X.Obj,
      ∃ (inv : FiberNatIso X x y → X.Hom x y),
        (∀ γ : X.Hom x y, inv (parallelTransport X γ) = γ) ∧
        (∀ η : FiberNatIso X x y, parallelTransport X (inv η) = η)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    apply fiberNatIso_ext
    intro F a
    exact F.map_id x a
  · intro x y z g f
    apply fiberNatIso_ext
    intro F a
    exact F.map_comp g f a
  · intro x y
    refine ⟨fun η => η.app (yonedaSys X x) (X.id x), ?_, ?_⟩
    · intro γ
      exact X.comp_id γ
    · intro η
      apply fiberNatIso_ext
      intro F a
      let ev : LocalSysHom (yonedaSys X x) F :=
        { app := fun _ h => F.map h a
          nat := fun f h => F.map_comp f h a }
      have hnat := η.nat ev (X.id x)
      dsimp [ev] at hnat
      rw [F.map_id] at hnat
      exact hnat

-- ============================================================================
-- Part 3: Linear Representations & Monoidal Necessity
-- ============================================================================

private lemma ab_neg_unique (A : AbGrp) (a b : A.Carrier) (h : A.add a b = A.zero) :
    b = A.neg a := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, A.add_comm (A.neg a) a, A.add_neg, A.zero_add, A.add_zero] at h1
  exact h1

private lemma ab_neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  symm
  apply ab_neg_unique A (A.neg a) a
  rw [A.add_comm, A.add_neg]

private lemma ab_neg_add (A : AbGrp) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_unique A (A.add a b) (A.add (A.neg a) (A.neg b))
  calc A.add (A.add a b) (A.add (A.neg a) (A.neg b))
      = A.add a (A.add b (A.add (A.neg a) (A.neg b))) := A.add_assoc _ _ _
    _ = A.add a (A.add (A.neg a) (A.add b (A.neg b))) := by
        rw [← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc]
    _ = A.add a (A.add (A.neg a) A.zero) := by rw [A.add_neg]
    _ = A.add a (A.neg a) := by rw [A.add_zero]
    _ = A.zero := A.add_neg a

private lemma ab_map_zero {A B : AbGrp} (f : A.Carrier → B.Carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) : f A.zero = B.zero := by
  have h := hf A.zero A.zero
  rw [A.zero_add] at h
  have h1 := congrArg (fun z => B.add z (B.neg (f A.zero))) h
  rw [B.add_neg, B.add_assoc, B.add_neg, B.add_zero] at h1
  exact h1.symm

private lemma ab_map_neg {A B : AbGrp} (f : A.Carrier → B.Carrier)
    (hf : ∀ x y, f (A.add x y) = B.add (f x) (f y)) (a : A.Carrier) :
    f (A.neg a) = B.neg (f a) := by
  apply ab_neg_unique B (f a) (f (A.neg a))
  rw [← hf, A.add_neg]
  exact ab_map_zero f hf

private def linIdAut : LinFiberAut trivGrp where
  app := fun _ a => a
  inv := fun _ a => a
  map_add := fun _ _ _ => rfl
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  nat := fun _ _ => rfl

private def linNegAut : LinFiberAut trivGrp where
  app := fun V a => V.ab.neg a
  inv := fun V a => V.ab.neg a
  map_add := fun V a b => ab_neg_add V.ab a b
  left_inv := fun V a => ab_neg_neg V.ab a
  right_inv := fun V a => ab_neg_neg V.ab a
  nat := fun f a => ab_map_neg f.toFun f.map_add a

private lemma lin_monoidal_necessity :
    (∃ η₁ η₂ : LinFiberAut trivGrp, η₁ ≠ η₂) ∧
    (∀ η : LinFiberAut trivGrp, η.app intUnitRep (1 : Int) = (1 : Int) →
      ∀ n : Int, η.app intUnitRep n = n) := by
  constructor
  · refine ⟨linIdAut, linNegAut, ?_⟩
    intro h
    have h1 := congrArg (fun η => η.app intUnitRep (1 : Int)) h
    dsimp [linIdAut, linNegAut, intUnitRep] at h1
    exact absurd h1 (by decide)
  · intro η h1
    let f : Int → Int := η.app intUnitRep
    have hf1 : f 1 = 1 := h1
    have hadd : ∀ a b : Int, f (a + b) = f a + f b := η.map_add intUnitRep
    have h0 : f 0 = 0 := ab_map_zero (A := intUnitRep.ab) (B := intUnitRep.ab) f hadd
    have hneg : ∀ a : Int, f (-a) = -(f a) :=
      ab_map_neg (A := intUnitRep.ab) (B := intUnitRep.ab) f hadd
    have hnat : ∀ k : Nat, f (Int.ofNat k) = Int.ofNat k := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        have hstep : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
        rw [hstep, hadd, ih, hf1]
    intro n
    cases n with
    | ofNat k => exact hnat k
    | negSucc k =>
      change f (Int.negSucc k) = Int.negSucc k
      have hns : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
      rw [hns, hneg, hnat (k + 1)]

-- ============================================================================
-- Part 4: Higher-Homotopy Obstruction & 2-Categorical Tannaka Detection
-- ============================================================================

private def z2Groupoid : Groupoid where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := fun b a => xor b a
  inv := fun a => a
  id_comp := fun a => by cases a <;> rfl
  comp_id := fun a => by cases a <;> rfl
  comp_assoc := fun c b a => by cases c <;> cases b <;> cases a <;> rfl
  inv_comp := fun a => by cases a <;> rfl
  comp_inv := fun a => by cases a <;> rfl

private def k2Z2GrpdLocalSys : GrpdLocalSys2 k2Z2 where
  fiber := fun _ => z2Groupoid
  map2 := fun b _ => b
  map2_id := fun _ _ => rfl
  map2_vcomp := fun _ _ _ _ => rfl

private lemma higher_homotopy_obstruction :
    (∃ (toPt : LocalSys2 k2Z2 → LocalSys2 pt2) (fromPt : LocalSys2 pt2 → LocalSys2 k2Z2),
      (∀ F, fromPt (toPt F) = F) ∧ (∀ G, toPt (fromPt G) = G)) ∧
    (∃ (α β : k2Z2.Hom2 (k2Z2.id1 ()) (k2Z2.id1 ())) (L : GrpdLocalSys2 k2Z2)
      (u : (L.fiber ()).Obj),
      α ≠ β ∧ L.map2 α u ≠ L.map2 β u) := by
  constructor
  · refine ⟨
      fun F =>
        { obj := F.obj
          map1 := F.map1
          map1_id := F.map1_id
          map1_comp := F.map1_comp
          map2_eq := fun _ _ => rfl },
      fun G =>
        { obj := G.obj
          map1 := G.map1
          map1_id := G.map1_id
          map1_comp := G.map1_comp
          map2_eq := fun _ _ => rfl },
      fun _ => rfl,
      fun _ => rfl⟩
  · exact ⟨false, true, k2Z2GrpdLocalSys, (), fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

end OMA.S_mo_474030

theorem OMA.solution : type_of% @OMA.S_mo_474030.main :=
  ⟨OMA.S_mo_474030.group_tannaka,
   OMA.S_mo_474030.groupoid_tannaka,
   OMA.S_mo_474030.lin_monoidal_necessity,
   OMA.S_mo_474030.higher_homotopy_obstruction⟩
