import OMAStatements.S_mo_509906

namespace OMA.S_mo_509906

/-! ## Helpers -/

private lemma simpMap_ext {A B : SimpSet} {f g : SimpMap A B}
    (h0 : ∀ x, f.f0 x = g.f0 x) (h1 : ∀ e, f.f1 e = g.f1 e) (h2 : ∀ t, f.f2 t = g.f2 t) :
    f = g := by
  rcases f with ⟨f0, f1, f2, _, _, _, _, _, _, _, _⟩
  rcases g with ⟨g0, g1, g2, _, _, _, _, _, _, _, _⟩
  have hf0 : f0 = g0 := funext h0
  have hf1 : f1 = g1 := funext h1
  have hf2 : f2 = g2 := funext h2
  subst hf0; subst hf1; subst hf2
  rfl

private lemma tuple2Map_ext {X Y : Tuple2Simp} {f g : Tuple2Map X Y}
    (h0 : f.m0 = g.m0) (h1 : f.m1 = g.m1) (h2 : f.m2 = g.m2) : f = g := by
  cases f; cases g
  subst h0; subst h1; subst h2
  rfl

private lemma tuple2Map_comp_assoc {W X Y Z : Tuple2Simp}
    (h : Tuple2Map Y Z) (g : Tuple2Map X Y) (f : Tuple2Map W X) :
    Tuple2Map.comp (Tuple2Map.comp h g) f = Tuple2Map.comp h (Tuple2Map.comp g f) := by
  apply tuple2Map_ext <;> apply simpMap_ext <;> intro _ <;> rfl

private lemma constSimp_isConst (T : Type) : IsConstSimp (constSimp T) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

private lemma constSimp_isSegal (T : Type) : IsSegalSimp (constSimp T) := by
  constructor
  · intro x y h
    exact congrArg (fun p => p.1.1) h
  · intro ⟨⟨a, b⟩, hab⟩
    exact ⟨a, Subtype.ext (Prod.ext rfl hab)⟩

private lemma isConst_d1_eq_d0 {A : SimpSet} (hA : IsConstSimp A) (e : A.S1) :
    A.d1 e = A.d0 e := by
  rw [← hA.1 e, A.d1_s0, A.d0_s0]

private lemma isConst_s11_s0_eq {A : SimpSet} (hA : IsConstSimp A) (x : A.S0) :
    A.s10 (A.s0 x) = A.s11 (A.s0 x) := by
  have h := hA.2 (A.s11 (A.s0 x))
  rw [A.d20_s11, A.d0_s0, A.d0_s0] at h
  exact h

/-! ## Pillar 1: Haugseng's Right Adjoint `R : Tuple2 → Fold2` -/

private abbrev ConstSub0 (A : SimpSet) : Type :=
  { x : A.S0 // A.s10 (A.s0 x) = A.s11 (A.s0 x) }

private def isConst0S1 (A : SimpSet) (e : A.S1) : Prop :=
  A.s0 (A.d0 e) = e ∧ A.s10 (A.s0 (A.d0 e)) = A.s11 (A.s0 (A.d0 e))

private def isConst0S2 (A : SimpSet) (t : A.S2) : Prop :=
  A.s10 (A.s0 (A.d0 (A.d20 t))) = t ∧
  A.s10 (A.s0 (A.d0 (A.d20 t))) = A.s11 (A.s0 (A.d0 (A.d20 t)))

private def haugsengX1 (X : Tuple2Simp) : SimpSet where
  S0 := { x : X.X1.S0 //
    X.X0.s10 (X.X0.s0 (X.hd0.f0 x)) = X.X0.s11 (X.X0.s0 (X.hd0.f0 x)) ∧
    X.X0.s10 (X.X0.s0 (X.hd1.f0 x)) = X.X0.s11 (X.X0.s0 (X.hd1.f0 x)) }
  S1 := { e : X.X1.S1 // isConst0S1 X.X0 (X.hd0.f1 e) ∧ isConst0S1 X.X0 (X.hd1.f1 e) }
  S2 := { t : X.X1.S2 // isConst0S2 X.X0 (X.hd0.f2 t) ∧ isConst0S2 X.X0 (X.hd1.f2 t) }
  d0 e := ⟨X.X1.d0 e.1, by
    rw [← X.hd0.comm_d0, ← X.hd1.comm_d0]
    exact ⟨e.2.1.2, e.2.2.2⟩⟩
  d1 e := ⟨X.X1.d1 e.1, by
    have h0 : X.hd0.f0 (X.X1.d1 e.1) = X.X0.d0 (X.hd0.f1 e.1) := by
      rw [← X.hd0.comm_d1, ← e.2.1.1, X.X0.d1_s0, X.X0.d0_s0]
    have h1 : X.hd1.f0 (X.X1.d1 e.1) = X.X0.d0 (X.hd1.f1 e.1) := by
      rw [← X.hd1.comm_d1, ← e.2.2.1, X.X0.d1_s0, X.X0.d0_s0]
    rw [h0, h1]
    exact ⟨e.2.1.2, e.2.2.2⟩⟩
  s0 x := ⟨X.X1.s0 x.1, by
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← X.hd0.comm_s0, X.X0.d0_s0]
      · rw [← X.hd0.comm_s0, X.X0.d0_s0]; exact x.2.1
    · refine ⟨?_, ?_⟩
      · rw [← X.hd1.comm_s0, X.X0.d0_s0]
      · rw [← X.hd1.comm_s0, X.X0.d0_s0]; exact x.2.2⟩
  d20 t := ⟨X.X1.d20 t.1, by
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← X.hd0.comm_d20, ← t.2.1.1, X.X0.d20_s10, X.X0.d0_s0]
      · rw [← X.hd0.comm_d20, ← t.2.1.1, X.X0.d20_s10, X.X0.d0_s0]; exact t.2.1.2
    · refine ⟨?_, ?_⟩
      · rw [← X.hd1.comm_d20, ← t.2.2.1, X.X0.d20_s10, X.X0.d0_s0]
      · rw [← X.hd1.comm_d20, ← t.2.2.1, X.X0.d20_s10, X.X0.d0_s0]; exact t.2.2.2⟩
  d21 t := ⟨X.X1.d21 t.1, by
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← X.hd0.comm_d21, ← t.2.1.1, X.X0.d21_s10, X.X0.d0_s0]
      · rw [← X.hd0.comm_d21, ← t.2.1.1, X.X0.d21_s10, X.X0.d0_s0]; exact t.2.1.2
    · refine ⟨?_, ?_⟩
      · rw [← X.hd1.comm_d21, ← t.2.2.1, X.X0.d21_s10, X.X0.d0_s0]
      · rw [← X.hd1.comm_d21, ← t.2.2.1, X.X0.d21_s10, X.X0.d0_s0]; exact t.2.2.2⟩
  d22 t := ⟨X.X1.d22 t.1, by
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← X.hd0.comm_d22, ← t.2.1.1, X.X0.d22_s10, X.X0.d1_s0, X.X0.d0_s0]
      · rw [← X.hd0.comm_d22, ← t.2.1.1, X.X0.d22_s10, X.X0.d1_s0, X.X0.d0_s0]; exact t.2.1.2
    · refine ⟨?_, ?_⟩
      · rw [← X.hd1.comm_d22, ← t.2.2.1, X.X0.d22_s10, X.X0.d1_s0, X.X0.d0_s0]
      · rw [← X.hd1.comm_d22, ← t.2.2.1, X.X0.d22_s10, X.X0.d1_s0, X.X0.d0_s0]; exact t.2.2.2⟩
  s10 e := ⟨X.X1.s10 e.1, by
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← X.hd0.comm_s10, X.X0.d20_s10, e.2.1.1]
      · rw [← X.hd0.comm_s10, X.X0.d20_s10]; exact e.2.1.2
    · refine ⟨?_, ?_⟩
      · rw [← X.hd1.comm_s10, X.X0.d20_s10, e.2.2.1]
      · rw [← X.hd1.comm_s10, X.X0.d20_s10]; exact e.2.2.2⟩
  s11 e := ⟨X.X1.s11 e.1, by
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← X.hd0.comm_s11, X.X0.d20_s11, X.X0.d0_s0, ← e.2.1.1, X.X0.d0_s0, e.2.1.2]
      · rw [← X.hd0.comm_s11, X.X0.d20_s11, X.X0.d0_s0]; exact e.2.1.2
    · refine ⟨?_, ?_⟩
      · rw [← X.hd1.comm_s11, X.X0.d20_s11, X.X0.d0_s0, ← e.2.2.1, X.X0.d0_s0, e.2.2.2]
      · rw [← X.hd1.comm_s11, X.X0.d20_s11, X.X0.d0_s0]; exact e.2.2.2⟩
  d0_s0 _ := Subtype.ext (X.X1.d0_s0 _)
  d1_s0 _ := Subtype.ext (X.X1.d1_s0 _)
  d0_d22_eq_d1_d20 _ := Subtype.ext (X.X1.d0_d22_eq_d1_d20 _)
  d1_d21_eq_d1_d22 _ := Subtype.ext (X.X1.d1_d21_eq_d1_d22 _)
  d0_d21_eq_d0_d20 _ := Subtype.ext (X.X1.d0_d21_eq_d0_d20 _)
  d20_s10 _ := Subtype.ext (X.X1.d20_s10 _)
  d21_s10 _ := Subtype.ext (X.X1.d21_s10 _)
  d22_s10 _ := Subtype.ext (X.X1.d22_s10 _)
  d20_s11 _ := Subtype.ext (X.X1.d20_s11 _)
  d21_s11 _ := Subtype.ext (X.X1.d21_s11 _)
  d22_s11 _ := Subtype.ext (X.X1.d22_s11 _)

private abbrev inHX1S0 (X : Tuple2Simp) (x : X.X1.S0) : Prop :=
  X.X0.s10 (X.X0.s0 (X.hd0.f0 x)) = X.X0.s11 (X.X0.s0 (X.hd0.f0 x)) ∧
  X.X0.s10 (X.X0.s0 (X.hd1.f0 x)) = X.X0.s11 (X.X0.s0 (X.hd1.f0 x))

private abbrev inHX1S1 (X : Tuple2Simp) (e : X.X1.S1) : Prop :=
  isConst0S1 X.X0 (X.hd0.f1 e) ∧ isConst0S1 X.X0 (X.hd1.f1 e)

private abbrev inHX1S2 (X : Tuple2Simp) (t : X.X1.S2) : Prop :=
  isConst0S2 X.X0 (X.hd0.f2 t) ∧ isConst0S2 X.X0 (X.hd1.f2 t)

private def haugsengX2 (X : Tuple2Simp) : SimpSet where
  S0 := { x : X.X2.S0 // inHX1S0 X (X.hd20.f0 x) ∧ inHX1S0 X (X.hd21.f0 x) ∧ inHX1S0 X (X.hd22.f0 x) }
  S1 := { e : X.X2.S1 // inHX1S1 X (X.hd20.f1 e) ∧ inHX1S1 X (X.hd21.f1 e) ∧ inHX1S1 X (X.hd22.f1 e) }
  S2 := { t : X.X2.S2 // inHX1S2 X (X.hd20.f2 t) ∧ inHX1S2 X (X.hd21.f2 t) ∧ inHX1S2 X (X.hd22.f2 t) }
  d0 e := ⟨X.X2.d0 e.1,
    ⟨by rw [← X.hd20.comm_d0]; exact ((haugsengX1 X).d0 ⟨X.hd20.f1 e.1, e.2.1⟩).2,
     by rw [← X.hd21.comm_d0]; exact ((haugsengX1 X).d0 ⟨X.hd21.f1 e.1, e.2.2.1⟩).2,
     by rw [← X.hd22.comm_d0]; exact ((haugsengX1 X).d0 ⟨X.hd22.f1 e.1, e.2.2.2⟩).2⟩⟩
  d1 e := ⟨X.X2.d1 e.1,
    ⟨by rw [← X.hd20.comm_d1]; exact ((haugsengX1 X).d1 ⟨X.hd20.f1 e.1, e.2.1⟩).2,
     by rw [← X.hd21.comm_d1]; exact ((haugsengX1 X).d1 ⟨X.hd21.f1 e.1, e.2.2.1⟩).2,
     by rw [← X.hd22.comm_d1]; exact ((haugsengX1 X).d1 ⟨X.hd22.f1 e.1, e.2.2.2⟩).2⟩⟩
  s0 x := ⟨X.X2.s0 x.1,
    ⟨by rw [← X.hd20.comm_s0]; exact ((haugsengX1 X).s0 ⟨X.hd20.f0 x.1, x.2.1⟩).2,
     by rw [← X.hd21.comm_s0]; exact ((haugsengX1 X).s0 ⟨X.hd21.f0 x.1, x.2.2.1⟩).2,
     by rw [← X.hd22.comm_s0]; exact ((haugsengX1 X).s0 ⟨X.hd22.f0 x.1, x.2.2.2⟩).2⟩⟩
  d20 t := ⟨X.X2.d20 t.1,
    ⟨by rw [← X.hd20.comm_d20]; exact ((haugsengX1 X).d20 ⟨X.hd20.f2 t.1, t.2.1⟩).2,
     by rw [← X.hd21.comm_d20]; exact ((haugsengX1 X).d20 ⟨X.hd21.f2 t.1, t.2.2.1⟩).2,
     by rw [← X.hd22.comm_d20]; exact ((haugsengX1 X).d20 ⟨X.hd22.f2 t.1, t.2.2.2⟩).2⟩⟩
  d21 t := ⟨X.X2.d21 t.1,
    ⟨by rw [← X.hd20.comm_d21]; exact ((haugsengX1 X).d21 ⟨X.hd20.f2 t.1, t.2.1⟩).2,
     by rw [← X.hd21.comm_d21]; exact ((haugsengX1 X).d21 ⟨X.hd21.f2 t.1, t.2.2.1⟩).2,
     by rw [← X.hd22.comm_d21]; exact ((haugsengX1 X).d21 ⟨X.hd22.f2 t.1, t.2.2.2⟩).2⟩⟩
  d22 t := ⟨X.X2.d22 t.1,
    ⟨by rw [← X.hd20.comm_d22]; exact ((haugsengX1 X).d22 ⟨X.hd20.f2 t.1, t.2.1⟩).2,
     by rw [← X.hd21.comm_d22]; exact ((haugsengX1 X).d22 ⟨X.hd21.f2 t.1, t.2.2.1⟩).2,
     by rw [← X.hd22.comm_d22]; exact ((haugsengX1 X).d22 ⟨X.hd22.f2 t.1, t.2.2.2⟩).2⟩⟩
  s10 e := ⟨X.X2.s10 e.1,
    ⟨by rw [← X.hd20.comm_s10]; exact ((haugsengX1 X).s10 ⟨X.hd20.f1 e.1, e.2.1⟩).2,
     by rw [← X.hd21.comm_s10]; exact ((haugsengX1 X).s10 ⟨X.hd21.f1 e.1, e.2.2.1⟩).2,
     by rw [← X.hd22.comm_s10]; exact ((haugsengX1 X).s10 ⟨X.hd22.f1 e.1, e.2.2.2⟩).2⟩⟩
  s11 e := ⟨X.X2.s11 e.1,
    ⟨by rw [← X.hd20.comm_s11]; exact ((haugsengX1 X).s11 ⟨X.hd20.f1 e.1, e.2.1⟩).2,
     by rw [← X.hd21.comm_s11]; exact ((haugsengX1 X).s11 ⟨X.hd21.f1 e.1, e.2.2.1⟩).2,
     by rw [← X.hd22.comm_s11]; exact ((haugsengX1 X).s11 ⟨X.hd22.f1 e.1, e.2.2.2⟩).2⟩⟩
  d0_s0 _ := Subtype.ext (X.X2.d0_s0 _)
  d1_s0 _ := Subtype.ext (X.X2.d1_s0 _)
  d0_d22_eq_d1_d20 _ := Subtype.ext (X.X2.d0_d22_eq_d1_d20 _)
  d1_d21_eq_d1_d22 _ := Subtype.ext (X.X2.d1_d21_eq_d1_d22 _)
  d0_d21_eq_d0_d20 _ := Subtype.ext (X.X2.d0_d21_eq_d0_d20 _)
  d20_s10 _ := Subtype.ext (X.X2.d20_s10 _)
  d21_s10 _ := Subtype.ext (X.X2.d21_s10 _)
  d22_s10 _ := Subtype.ext (X.X2.d22_s10 _)
  d20_s11 _ := Subtype.ext (X.X2.d20_s11 _)
  d21_s11 _ := Subtype.ext (X.X2.d21_s11 _)
  d22_s11 _ := Subtype.ext (X.X2.d22_s11 _)

private def haugsengRight (X : Tuple2Simp) : Tuple2Simp where
  X0 := constSimp (ConstSub0 X.X0)
  X1 := haugsengX1 X
  X2 := haugsengX2 X
  hd0 :=
    { f0 := fun x => ⟨X.hd0.f0 x.1, x.2.1⟩
      f1 := fun e => ⟨X.X0.d0 (X.hd0.f1 e.1), e.2.1.2⟩
      f2 := fun t => ⟨X.X0.d0 (X.X0.d20 (X.hd0.f2 t.1)), t.2.1.2⟩
      comm_d0 := fun e => Subtype.ext (X.hd0.comm_d0 e.1)
      comm_d1 := fun e => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd0.comm_d1, ← e.2.1.1, X.X0.d1_s0, X.X0.d0_s0])
      comm_s0 := fun x => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd0.comm_s0, X.X0.d0_s0])
      comm_d20 := fun t => Subtype.ext (congrArg X.X0.d0 (X.hd0.comm_d20 t.1))
      comm_d21 := fun t => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd0.comm_d21, X.X0.d0_d21_eq_d0_d20])
      comm_d22 := fun t => Subtype.ext (by
        dsimp [constSimp, haugsengX1]; rw [← X.hd0.comm_d22, ← t.2.1.1, X.X0.d22_s10, X.X0.d1_s0, X.X0.d0_s0, X.X0.d20_s10, X.X0.d0_s0])
      comm_s10 := fun e => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd0.comm_s10, X.X0.d20_s10])
      comm_s11 := fun e => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd0.comm_s11, X.X0.d20_s11, X.X0.d0_s0]) }
  hd1 :=
    { f0 := fun x => ⟨X.hd1.f0 x.1, x.2.2⟩
      f1 := fun e => ⟨X.X0.d0 (X.hd1.f1 e.1), e.2.2.2⟩
      f2 := fun t => ⟨X.X0.d0 (X.X0.d20 (X.hd1.f2 t.1)), t.2.2.2⟩
      comm_d0 := fun e => Subtype.ext (X.hd1.comm_d0 e.1)
      comm_d1 := fun e => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd1.comm_d1, ← e.2.2.1, X.X0.d1_s0, X.X0.d0_s0])
      comm_s0 := fun x => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd1.comm_s0, X.X0.d0_s0])
      comm_d20 := fun t => Subtype.ext (congrArg X.X0.d0 (X.hd1.comm_d20 t.1))
      comm_d21 := fun t => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd1.comm_d21, X.X0.d0_d21_eq_d0_d20])
      comm_d22 := fun t => Subtype.ext (by
        dsimp [constSimp, haugsengX1]; rw [← X.hd1.comm_d22, ← t.2.2.1, X.X0.d22_s10, X.X0.d1_s0, X.X0.d0_s0, X.X0.d20_s10, X.X0.d0_s0])
      comm_s10 := fun e => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd1.comm_s10, X.X0.d20_s10])
      comm_s11 := fun e => Subtype.ext (by dsimp [constSimp, haugsengX1]; rw [← X.hd1.comm_s11, X.X0.d20_s11, X.X0.d0_s0]) }
  hs0 :=
    { f0 := fun x => ⟨X.hs0.f0 x.1, by rw [X.hd0_hs0_0, X.hd1_hs0_0]; exact ⟨x.2, x.2⟩⟩
      f1 := fun x => ⟨X.hs0.f1 (X.X0.s0 x.1), by
        rw [X.hd0_hs0_1, X.hd1_hs0_1]
        exact ⟨⟨by rw [X.X0.d0_s0], by rw [X.X0.d0_s0]; exact x.2⟩,
               ⟨by rw [X.X0.d0_s0], by rw [X.X0.d0_s0]; exact x.2⟩⟩⟩
      f2 := fun x => ⟨X.hs0.f2 (X.X0.s10 (X.X0.s0 x.1)), by
        rw [X.hd0_hs0_2, X.hd1_hs0_2]
        have h : isConst0S2 X.X0 (X.X0.s10 (X.X0.s0 x.1)) := by
          refine ⟨?_, ?_⟩ <;> rw [X.X0.d20_s10, X.X0.d0_s0]
          exact x.2
        exact ⟨h, h⟩⟩
      comm_d0 := fun x => Subtype.ext (by dsimp [haugsengX1, constSimp]; rw [X.hs0.comm_d0, X.X0.d0_s0]; rfl)
      comm_d1 := fun x => Subtype.ext (by dsimp [haugsengX1, constSimp]; rw [X.hs0.comm_d1, X.X0.d1_s0]; rfl)
      comm_s0 := fun x => Subtype.ext (X.hs0.comm_s0 x.1)
      comm_d20 := fun x => Subtype.ext (by dsimp [haugsengX1, constSimp]; rw [X.hs0.comm_d20, X.X0.d20_s10]; rfl)
      comm_d21 := fun x => Subtype.ext (by dsimp [haugsengX1, constSimp]; rw [X.hs0.comm_d21, X.X0.d21_s10]; rfl)
      comm_d22 := fun x => Subtype.ext (by dsimp [haugsengX1, constSimp]; rw [X.hs0.comm_d22, X.X0.d22_s10, X.X0.d1_s0]; rfl)
      comm_s10 := fun x => Subtype.ext (X.hs0.comm_s10 _)
      comm_s11 := fun x => Subtype.ext (by dsimp [haugsengX1, constSimp]; rw [X.hs0.comm_s11, ← x.2]; rfl) }
  hd20 :=
    { f0 := fun x => ⟨X.hd20.f0 x.1, x.2.1⟩
      f1 := fun e => ⟨X.hd20.f1 e.1, e.2.1⟩
      f2 := fun t => ⟨X.hd20.f2 t.1, t.2.1⟩
      comm_d0 := fun e => Subtype.ext (X.hd20.comm_d0 e.1)
      comm_d1 := fun e => Subtype.ext (X.hd20.comm_d1 e.1)
      comm_s0 := fun x => Subtype.ext (X.hd20.comm_s0 x.1)
      comm_d20 := fun t => Subtype.ext (X.hd20.comm_d20 t.1)
      comm_d21 := fun t => Subtype.ext (X.hd20.comm_d21 t.1)
      comm_d22 := fun t => Subtype.ext (X.hd20.comm_d22 t.1)
      comm_s10 := fun e => Subtype.ext (X.hd20.comm_s10 e.1)
      comm_s11 := fun e => Subtype.ext (X.hd20.comm_s11 e.1) }
  hd21 :=
    { f0 := fun x => ⟨X.hd21.f0 x.1, x.2.2.1⟩
      f1 := fun e => ⟨X.hd21.f1 e.1, e.2.2.1⟩
      f2 := fun t => ⟨X.hd21.f2 t.1, t.2.2.1⟩
      comm_d0 := fun e => Subtype.ext (X.hd21.comm_d0 e.1)
      comm_d1 := fun e => Subtype.ext (X.hd21.comm_d1 e.1)
      comm_s0 := fun x => Subtype.ext (X.hd21.comm_s0 x.1)
      comm_d20 := fun t => Subtype.ext (X.hd21.comm_d20 t.1)
      comm_d21 := fun t => Subtype.ext (X.hd21.comm_d21 t.1)
      comm_d22 := fun t => Subtype.ext (X.hd21.comm_d22 t.1)
      comm_s10 := fun e => Subtype.ext (X.hd21.comm_s10 e.1)
      comm_s11 := fun e => Subtype.ext (X.hd21.comm_s11 e.1) }
  hd22 :=
    { f0 := fun x => ⟨X.hd22.f0 x.1, x.2.2.2⟩
      f1 := fun e => ⟨X.hd22.f1 e.1, e.2.2.2⟩
      f2 := fun t => ⟨X.hd22.f2 t.1, t.2.2.2⟩
      comm_d0 := fun e => Subtype.ext (X.hd22.comm_d0 e.1)
      comm_d1 := fun e => Subtype.ext (X.hd22.comm_d1 e.1)
      comm_s0 := fun x => Subtype.ext (X.hd22.comm_s0 x.1)
      comm_d20 := fun t => Subtype.ext (X.hd22.comm_d20 t.1)
      comm_d21 := fun t => Subtype.ext (X.hd22.comm_d21 t.1)
      comm_d22 := fun t => Subtype.ext (X.hd22.comm_d22 t.1)
      comm_s10 := fun e => Subtype.ext (X.hd22.comm_s10 e.1)
      comm_s11 := fun e => Subtype.ext (X.hd22.comm_s11 e.1) }
  hs10 :=
    { f0 := fun x => ⟨X.hs10.f0 x.1,
        ⟨by rw [X.hd20_hs10_0]; exact x.2,
         by rw [X.hd21_hs10_0]; exact x.2,
         by rw [X.hd22_hs10_0]; exact ⟨by rw [X.hd0_hs0_0]; exact x.2.2, by rw [X.hd1_hs0_0]; exact x.2.2⟩⟩⟩
      f1 := fun e => ⟨X.hs10.f1 e.1,
        ⟨by rw [X.hd20_hs10_1]; exact e.2,
         by rw [X.hd21_hs10_1]; exact e.2,
         by rw [X.hd22_hs10_1]; exact ⟨by rw [X.hd0_hs0_1]; exact e.2.2, by rw [X.hd1_hs0_1]; exact e.2.2⟩⟩⟩
      f2 := fun t => ⟨X.hs10.f2 t.1,
        ⟨by rw [X.hd20_hs10_2]; exact t.2,
         by rw [X.hd21_hs10_2]; exact t.2,
         by rw [X.hd22_hs10_2]; exact ⟨by rw [X.hd0_hs0_2]; exact t.2.2, by rw [X.hd1_hs0_2]; exact t.2.2⟩⟩⟩
      comm_d0 := fun e => Subtype.ext (X.hs10.comm_d0 e.1)
      comm_d1 := fun e => Subtype.ext (X.hs10.comm_d1 e.1)
      comm_s0 := fun x => Subtype.ext (X.hs10.comm_s0 x.1)
      comm_d20 := fun t => Subtype.ext (X.hs10.comm_d20 t.1)
      comm_d21 := fun t => Subtype.ext (X.hs10.comm_d21 t.1)
      comm_d22 := fun t => Subtype.ext (X.hs10.comm_d22 t.1)
      comm_s10 := fun e => Subtype.ext (X.hs10.comm_s10 e.1)
      comm_s11 := fun e => Subtype.ext (X.hs10.comm_s11 e.1) }
  hs11 :=
    { f0 := fun x => ⟨X.hs11.f0 x.1,
        ⟨by rw [X.hd20_hs11_0]; exact ⟨by rw [X.hd0_hs0_0]; exact x.2.1, by rw [X.hd1_hs0_0]; exact x.2.1⟩,
         by rw [X.hd21_hs11_0]; exact x.2,
         by rw [X.hd22_hs11_0]; exact x.2⟩⟩
      f1 := fun e => ⟨X.hs11.f1 e.1,
        ⟨by rw [X.hd20_hs11_1]; exact ⟨by rw [X.hd0_hs0_1]; exact e.2.1, by rw [X.hd1_hs0_1]; exact e.2.1⟩,
         by rw [X.hd21_hs11_1]; exact e.2,
         by rw [X.hd22_hs11_1]; exact e.2⟩⟩
      f2 := fun t => ⟨X.hs11.f2 t.1,
        ⟨by rw [X.hd20_hs11_2]; exact ⟨by rw [X.hd0_hs0_2]; exact t.2.1, by rw [X.hd1_hs0_2]; exact t.2.1⟩,
         by rw [X.hd21_hs11_2]; exact t.2,
         by rw [X.hd22_hs11_2]; exact t.2⟩⟩
      comm_d0 := fun e => Subtype.ext (X.hs11.comm_d0 e.1)
      comm_d1 := fun e => Subtype.ext (X.hs11.comm_d1 e.1)
      comm_s0 := fun x => Subtype.ext (X.hs11.comm_s0 x.1)
      comm_d20 := fun t => Subtype.ext (X.hs11.comm_d20 t.1)
      comm_d21 := fun t => Subtype.ext (X.hs11.comm_d21 t.1)
      comm_d22 := fun t => Subtype.ext (X.hs11.comm_d22 t.1)
      comm_s10 := fun e => Subtype.ext (X.hs11.comm_s10 e.1)
      comm_s11 := fun e => Subtype.ext (X.hs11.comm_s11 e.1) }
  hd0_hs0_0 x := Subtype.ext (X.hd0_hs0_0 x.1)
  hd0_hs0_1 x := Subtype.ext ((congrArg X.X0.d0 (X.hd0_hs0_1 (X.X0.s0 x.1))).trans (X.X0.d0_s0 x.1))
  hd0_hs0_2 x := Subtype.ext ((congrArg (fun u => X.X0.d0 (X.X0.d20 u)) (X.hd0_hs0_2 _)).trans ((congrArg X.X0.d0 (X.X0.d20_s10 _)).trans (X.X0.d0_s0 x.1)))
  hd1_hs0_0 x := Subtype.ext (X.hd1_hs0_0 x.1)
  hd1_hs0_1 x := Subtype.ext ((congrArg X.X0.d0 (X.hd1_hs0_1 (X.X0.s0 x.1))).trans (X.X0.d0_s0 x.1))
  hd1_hs0_2 x := Subtype.ext ((congrArg (fun u => X.X0.d0 (X.X0.d20 u)) (X.hd1_hs0_2 _)).trans ((congrArg X.X0.d0 (X.X0.d20_s10 _)).trans (X.X0.d0_s0 x.1)))
  hd0_hd22_0 x := Subtype.ext (X.hd0_hd22_0 x.1)
  hd0_hd22_1 e := Subtype.ext (congrArg X.X0.d0 (X.hd0_hd22_1 e.1))
  hd0_hd22_2 t := Subtype.ext (congrArg (fun u => X.X0.d0 (X.X0.d20 u)) (X.hd0_hd22_2 t.1))
  hd1_hd21_0 x := Subtype.ext (X.hd1_hd21_0 x.1)
  hd1_hd21_1 e := Subtype.ext (congrArg X.X0.d0 (X.hd1_hd21_1 e.1))
  hd1_hd21_2 t := Subtype.ext (congrArg (fun u => X.X0.d0 (X.X0.d20 u)) (X.hd1_hd21_2 t.1))
  hd0_hd21_0 x := Subtype.ext (X.hd0_hd21_0 x.1)
  hd0_hd21_1 e := Subtype.ext (congrArg X.X0.d0 (X.hd0_hd21_1 e.1))
  hd0_hd21_2 t := Subtype.ext (congrArg (fun u => X.X0.d0 (X.X0.d20 u)) (X.hd0_hd21_2 t.1))
  hd20_hs10_0 x := Subtype.ext (X.hd20_hs10_0 x.1)
  hd20_hs10_1 e := Subtype.ext (X.hd20_hs10_1 e.1)
  hd20_hs10_2 t := Subtype.ext (X.hd20_hs10_2 t.1)
  hd21_hs10_0 x := Subtype.ext (X.hd21_hs10_0 x.1)
  hd21_hs10_1 e := Subtype.ext (X.hd21_hs10_1 e.1)
  hd21_hs10_2 t := Subtype.ext (X.hd21_hs10_2 t.1)
  hd22_hs10_0 x := Subtype.ext (X.hd22_hs10_0 x.1)
  hd22_hs10_1 e := Subtype.ext ((X.hd22_hs10_1 e.1).trans (congrArg X.hs0.f1 e.2.2.1.symm))
  hd22_hs10_2 t := Subtype.ext ((X.hd22_hs10_2 t.1).trans (congrArg X.hs0.f2 t.2.2.1.symm))
  hd20_hs11_0 x := Subtype.ext (X.hd20_hs11_0 x.1)
  hd20_hs11_1 e := Subtype.ext ((X.hd20_hs11_1 e.1).trans (congrArg X.hs0.f1 e.2.1.1.symm))
  hd20_hs11_2 t := Subtype.ext ((X.hd20_hs11_2 t.1).trans (congrArg X.hs0.f2 t.2.1.1.symm))
  hd21_hs11_0 x := Subtype.ext (X.hd21_hs11_0 x.1)
  hd21_hs11_1 e := Subtype.ext (X.hd21_hs11_1 e.1)
  hd21_hs11_2 t := Subtype.ext (X.hd21_hs11_2 t.1)
  hd22_hs11_0 x := Subtype.ext (X.hd22_hs11_0 x.1)
  hd22_hs11_1 e := Subtype.ext (X.hd22_hs11_1 e.1)
  hd22_hs11_2 t := Subtype.ext (X.hd22_hs11_2 t.1)

private def haugsengCounit (X : Tuple2Simp) : Tuple2Map (haugsengRight X) X where
  m0 :=
    { f0 := fun x => x.1
      f1 := fun x => X.X0.s0 x.1
      f2 := fun x => X.X0.s10 (X.X0.s0 x.1)
      comm_d0 := fun x => X.X0.d0_s0 x.1
      comm_d1 := fun x => X.X0.d1_s0 x.1
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => X.X0.d20_s10 _
      comm_d21 := fun _ => X.X0.d21_s10 _
      comm_d22 := fun x => (X.X0.d22_s10 _).trans (congrArg X.X0.s0 (X.X0.d1_s0 x.1))
      comm_s10 := fun _ => rfl
      comm_s11 := fun x => x.2.symm }
  m1 :=
    { f0 := Subtype.val
      f1 := Subtype.val
      f2 := Subtype.val
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  m2 :=
    { f0 := Subtype.val
      f1 := Subtype.val
      f2 := Subtype.val
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  comm_hd0_0 _ := rfl
  comm_hd0_1 e := e.2.1.1.symm
  comm_hd0_2 t := t.2.1.1.symm
  comm_hd1_0 _ := rfl
  comm_hd1_1 e := e.2.2.1.symm
  comm_hd1_2 t := t.2.2.1.symm
  comm_hs0_0 _ := rfl
  comm_hs0_1 _ := rfl
  comm_hs0_2 _ := rfl
  comm_hd20_0 _ := rfl
  comm_hd20_1 _ := rfl
  comm_hd20_2 _ := rfl
  comm_hd21_0 _ := rfl
  comm_hd21_1 _ := rfl
  comm_hd21_2 _ := rfl
  comm_hd22_0 _ := rfl
  comm_hd22_1 _ := rfl
  comm_hd22_2 _ := rfl
  comm_hs10_0 _ := rfl
  comm_hs10_1 _ := rfl
  comm_hs10_2 _ := rfl
  comm_hs11_0 _ := rfl
  comm_hs11_1 _ := rfl
  comm_hs11_2 _ := rfl

private lemma haugsengRight_segal (X : Tuple2Simp) (hX : IsTuple2Segal X) :
    IsTuple2Segal (haugsengRight X) := by
  rcases hX with ⟨hX0, hX1, hX2, hH0, hH1, hH2⟩
  have hS1 : IsSegalSimp (haugsengX1 X) := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply hX1.1
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) hab) (congrArg (fun p => p.1.2.1) hab))
    · intro ⟨⟨a, b⟩, hab⟩
      have hab' : X.X1.d0 a.1 = X.X1.d1 b.1 := congrArg Subtype.val hab
      obtain ⟨t, ht⟩ := hX1.2 ⟨(a.1, b.1), hab'⟩
      have ht22 : X.X1.d22 t = a.1 := congrArg (fun p => p.1.1) ht
      have ht20 : X.X1.d20 t = b.1 := congrArg (fun p => p.1.2) ht
      have hconst0 : isConst0S2 X.X0 (X.hd0.f2 t) := by
        have hx : X.X0.d0 (X.hd0.f1 a.1) = X.X0.d0 (X.hd0.f1 b.1) := by
          rw [X.hd0.comm_d0, hab', ← X.hd0.comm_d1, ← b.2.1.1, X.X0.d1_s0, X.X0.d0_s0]
        have hseg : simpSegalMap X.X0 (X.X0.s10 (X.X0.s0 (X.X0.d0 (X.X0.d20 (X.hd0.f2 t))))) =
            simpSegalMap X.X0 (X.hd0.f2 t) := by
          apply Subtype.ext; apply Prod.ext
          · dsimp [simpSegalMap]
            rw [X.X0.d22_s10, X.X0.d1_s0, X.hd0.comm_d20, ht20, X.hd0.comm_d22, ht22, ← hx, a.2.1.1]
          · dsimp [simpSegalMap]
            rw [X.X0.d20_s10, X.hd0.comm_d20, ht20, b.2.1.1]
        refine ⟨hX0.1 _ _ hseg, ?_⟩
        rw [X.hd0.comm_d20, ht20]; exact b.2.1.2
      have hconst1 : isConst0S2 X.X0 (X.hd1.f2 t) := by
        have hx : X.X0.d0 (X.hd1.f1 a.1) = X.X0.d0 (X.hd1.f1 b.1) := by
          rw [X.hd1.comm_d0, hab', ← X.hd1.comm_d1, ← b.2.2.1, X.X0.d1_s0, X.X0.d0_s0]
        have hseg : simpSegalMap X.X0 (X.X0.s10 (X.X0.s0 (X.X0.d0 (X.X0.d20 (X.hd1.f2 t))))) =
            simpSegalMap X.X0 (X.hd1.f2 t) := by
          apply Subtype.ext; apply Prod.ext
          · dsimp [simpSegalMap]
            rw [X.X0.d22_s10, X.X0.d1_s0, X.hd1.comm_d20, ht20, X.hd1.comm_d22, ht22, ← hx, a.2.2.1]
          · dsimp [simpSegalMap]
            rw [X.X0.d20_s10, X.hd1.comm_d20, ht20, b.2.2.1]
        refine ⟨hX0.1 _ _ hseg, ?_⟩
        rw [X.hd1.comm_d20, ht20]; exact b.2.2.2
      exact ⟨⟨t, hconst0, hconst1⟩, Subtype.ext (Prod.ext (Subtype.ext ht22) (Subtype.ext ht20))⟩
  refine ⟨constSimp_isSegal _, hS1, ?_, ?_, ?_, ?_⟩
  · -- IsSegalSimp (haugsengX2 X)
    constructor
    · intro a b hab
      apply Subtype.ext; apply hX2.1
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) hab) (congrArg (fun p => p.1.2.1) hab))
    · intro ⟨⟨a, b⟩, hab⟩
      have hab' : X.X2.d0 a.1 = X.X2.d1 b.1 := congrArg Subtype.val hab
      obtain ⟨t, ht⟩ := hX2.2 ⟨(a.1, b.1), hab'⟩
      have ht22 : X.X2.d22 t = a.1 := congrArg (fun p => p.1.1) ht
      have ht20 : X.X2.d20 t = b.1 := congrArg (fun p => p.1.2) ht
      have hlift : ∀ (d : SimpMap X.X2 X.X1),
          inHX1S1 X (d.f1 a.1) → inHX1S1 X (d.f1 b.1) → inHX1S2 X (d.f2 t) := by
        intro d ha hb
        have hd_eq : (haugsengX1 X).d0 ⟨d.f1 a.1, ha⟩ = (haugsengX1 X).d1 ⟨d.f1 b.1, hb⟩ :=
          Subtype.ext (by dsimp [haugsengX1]; rw [d.comm_d0, hab', ← d.comm_d1])
        obtain ⟨u, hu⟩ := hS1.2 ⟨(⟨d.f1 a.1, ha⟩, ⟨d.f1 b.1, hb⟩), hd_eq⟩
        have hu_eq : u.1 = d.f2 t := hX1.1 _ _ (Subtype.ext (Prod.ext
          ((congrArg (fun p => p.1.1.1) hu).trans (by dsimp [simpSegalMap]; rw [d.comm_d22, ht22]))
          ((congrArg (fun p => p.1.2.1) hu).trans (by dsimp [simpSegalMap]; rw [d.comm_d20, ht20]))))
        rw [← hu_eq]; exact u.2
      exact ⟨⟨t, hlift X.hd20 a.2.1 b.2.1, hlift X.hd21 a.2.2.1 b.2.2.1, hlift X.hd22 a.2.2.2 b.2.2.2⟩,
        Subtype.ext (Prod.ext (Subtype.ext ht22) (Subtype.ext ht20))⟩
  · -- hSegalMap0
    constructor
    · intro a b hab
      apply Subtype.ext; apply hH0.1
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) hab) (congrArg (fun p => p.1.2.1) hab))
    · intro ⟨⟨a, b⟩, hab⟩
      have hab' : X.hd0.f0 a.1 = X.hd1.f0 b.1 := congrArg Subtype.val hab
      obtain ⟨t, ht⟩ := hH0.2 ⟨(a.1, b.1), hab'⟩
      have ht22 : X.hd22.f0 t = a.1 := congrArg (fun p => p.1.1) ht
      have ht20 : X.hd20.f0 t = b.1 := congrArg (fun p => p.1.2) ht
      refine ⟨⟨t, ?_, ?_, ?_⟩, Subtype.ext (Prod.ext (Subtype.ext ht22) (Subtype.ext ht20))⟩
      · rw [ht20]; exact b.2
      · exact ⟨by rw [X.hd0_hd21_0, ht20]; exact b.2.1, by rw [X.hd1_hd21_0, ht22]; exact a.2.2⟩
      · rw [ht22]; exact a.2
  · -- hSegalMap1
    constructor
    · intro a b hab
      apply Subtype.ext; apply hH1.1
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) hab) (congrArg (fun p => p.1.2.1) hab))
    · intro ⟨⟨a, b⟩, hab⟩
      have hab' : X.hd0.f1 a.1 = X.hd1.f1 b.1 :=
        a.2.1.1.symm.trans ((congrArg X.X0.s0 (congrArg Subtype.val hab)).trans b.2.2.1)
      obtain ⟨t, ht⟩ := hH1.2 ⟨(a.1, b.1), hab'⟩
      have ht22 : X.hd22.f1 t = a.1 := congrArg (fun p => p.1.1) ht
      have ht20 : X.hd20.f1 t = b.1 := congrArg (fun p => p.1.2) ht
      refine ⟨⟨t, ?_, ?_, ?_⟩, Subtype.ext (Prod.ext (Subtype.ext ht22) (Subtype.ext ht20))⟩
      · rw [ht20]; exact b.2
      · exact ⟨by rw [X.hd0_hd21_1, ht20]; exact b.2.1, by rw [X.hd1_hd21_1, ht22]; exact a.2.2⟩
      · rw [ht22]; exact a.2
  · -- hSegalMap2
    constructor
    · intro a b hab
      apply Subtype.ext; apply hH2.1
      exact Subtype.ext (Prod.ext (congrArg (fun p => p.1.1.1) hab) (congrArg (fun p => p.1.2.1) hab))
    · intro ⟨⟨a, b⟩, hab⟩
      have hab' : X.hd0.f2 a.1 = X.hd1.f2 b.1 :=
        a.2.1.1.symm.trans ((congrArg (fun x => X.X0.s10 (X.X0.s0 x)) (congrArg Subtype.val hab)).trans b.2.2.1)
      obtain ⟨t, ht⟩ := hH2.2 ⟨(a.1, b.1), hab'⟩
      have ht22 : X.hd22.f2 t = a.1 := congrArg (fun p => p.1.1) ht
      have ht20 : X.hd20.f2 t = b.1 := congrArg (fun p => p.1.2) ht
      refine ⟨⟨t, ?_, ?_, ?_⟩, Subtype.ext (Prod.ext (Subtype.ext ht22) (Subtype.ext ht20))⟩
      · rw [ht20]; exact b.2
      · exact ⟨by rw [X.hd0_hd21_2, ht20]; exact b.2.1, by rw [X.hd1_hd21_2, ht22]; exact a.2.2⟩
      · rw [ht22]; exact a.2

private lemma haugsengRight_univ (Y X : Tuple2Simp) (hY : IsFold2 Y) (f : Tuple2Map Y X) :
    ∃ g : Tuple2Map Y (haugsengRight X),
      Tuple2Map.comp (haugsengCounit X) g = f ∧
      ∀ g' : Tuple2Map Y (haugsengRight X), Tuple2Map.comp (haugsengCounit X) g' = f → g' = g := by
  have hm0_s11 : ∀ x : Y.X0.S0, X.X0.s10 (X.X0.s0 (f.m0.f0 x)) = X.X0.s11 (X.X0.s0 (f.m0.f0 x)) := by
    intro x
    rw [f.m0.comm_s0, f.m0.comm_s10, f.m0.comm_s11, isConst_s11_s0_eq hY x]
  have hm0_s1 : ∀ e : Y.X0.S1, isConst0S1 X.X0 (f.m0.f1 e) := by
    intro e
    refine ⟨?_, ?_⟩
    · rw [f.m0.comm_d0, f.m0.comm_s0, hY.1 e]
    · rw [f.m0.comm_d0]; exact hm0_s11 (Y.X0.d0 e)
  have hm0_s2 : ∀ t : Y.X0.S2, isConst0S2 X.X0 (f.m0.f2 t) := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [f.m0.comm_d20, f.m0.comm_d0, f.m0.comm_s0, f.m0.comm_s10, hY.2 t]
    · rw [f.m0.comm_d20, f.m0.comm_d0]; exact hm0_s11 (Y.X0.d0 (Y.X0.d20 t))
  let g : Tuple2Map Y (haugsengRight X) :=
    { m0 :=
        { f0 := fun x => ⟨f.m0.f0 x, hm0_s11 x⟩
          f1 := fun e => ⟨f.m0.f0 (Y.X0.d0 e), hm0_s11 _⟩
          f2 := fun t => ⟨f.m0.f0 (Y.X0.d0 (Y.X0.d20 t)), hm0_s11 _⟩
          comm_d0 := fun _ => rfl
          comm_d1 := fun e => Subtype.ext (congrArg f.m0.f0 (isConst_d1_eq_d0 hY e).symm)
          comm_s0 := fun x => Subtype.ext (congrArg f.m0.f0 (Y.X0.d0_s0 x).symm)
          comm_d20 := fun _ => rfl
          comm_d21 := fun t => Subtype.ext (congrArg f.m0.f0 (Y.X0.d0_d21_eq_d0_d20 t).symm)
          comm_d22 := fun t => Subtype.ext (congrArg f.m0.f0 ((Y.X0.d0_d22_eq_d1_d20 t).trans (isConst_d1_eq_d0 hY (Y.X0.d20 t))).symm)
          comm_s10 := fun e => Subtype.ext (congrArg (fun u => f.m0.f0 (Y.X0.d0 u)) (Y.X0.d20_s10 e).symm)
          comm_s11 := fun e => Subtype.ext (by dsimp [haugsengRight, constSimp]; rw [Y.X0.d20_s11, Y.X0.d0_s0]) }
      m1 :=
        { f0 := fun x => ⟨f.m1.f0 x, by rw [f.comm_hd0_0, f.comm_hd1_0]; exact ⟨hm0_s11 _, hm0_s11 _⟩⟩
          f1 := fun e => ⟨f.m1.f1 e, by rw [f.comm_hd0_1, f.comm_hd1_1]; exact ⟨hm0_s1 _, hm0_s1 _⟩⟩
          f2 := fun t => ⟨f.m1.f2 t, by rw [f.comm_hd0_2, f.comm_hd1_2]; exact ⟨hm0_s2 _, hm0_s2 _⟩⟩
          comm_d0 := fun e => Subtype.ext (f.m1.comm_d0 e)
          comm_d1 := fun e => Subtype.ext (f.m1.comm_d1 e)
          comm_s0 := fun x => Subtype.ext (f.m1.comm_s0 x)
          comm_d20 := fun t => Subtype.ext (f.m1.comm_d20 t)
          comm_d21 := fun t => Subtype.ext (f.m1.comm_d21 t)
          comm_d22 := fun t => Subtype.ext (f.m1.comm_d22 t)
          comm_s10 := fun e => Subtype.ext (f.m1.comm_s10 e)
          comm_s11 := fun e => Subtype.ext (f.m1.comm_s11 e) }
      m2 :=
        { f0 := fun x => ⟨f.m2.f0 x,
            ⟨⟨by rw [f.comm_hd20_0, f.comm_hd0_0]; exact hm0_s11 _, by rw [f.comm_hd20_0, f.comm_hd1_0]; exact hm0_s11 _⟩,
             ⟨by rw [f.comm_hd21_0, f.comm_hd0_0]; exact hm0_s11 _, by rw [f.comm_hd21_0, f.comm_hd1_0]; exact hm0_s11 _⟩,
             ⟨by rw [f.comm_hd22_0, f.comm_hd0_0]; exact hm0_s11 _, by rw [f.comm_hd22_0, f.comm_hd1_0]; exact hm0_s11 _⟩⟩⟩
          f1 := fun e => ⟨f.m2.f1 e,
            ⟨⟨by rw [f.comm_hd20_1, f.comm_hd0_1]; exact hm0_s1 _, by rw [f.comm_hd20_1, f.comm_hd1_1]; exact hm0_s1 _⟩,
             ⟨by rw [f.comm_hd21_1, f.comm_hd0_1]; exact hm0_s1 _, by rw [f.comm_hd21_1, f.comm_hd1_1]; exact hm0_s1 _⟩,
             ⟨by rw [f.comm_hd22_1, f.comm_hd0_1]; exact hm0_s1 _, by rw [f.comm_hd22_1, f.comm_hd1_1]; exact hm0_s1 _⟩⟩⟩
          f2 := fun t => ⟨f.m2.f2 t,
            ⟨⟨by rw [f.comm_hd20_2, f.comm_hd0_2]; exact hm0_s2 _, by rw [f.comm_hd20_2, f.comm_hd1_2]; exact hm0_s2 _⟩,
             ⟨by rw [f.comm_hd21_2, f.comm_hd0_2]; exact hm0_s2 _, by rw [f.comm_hd21_2, f.comm_hd1_2]; exact hm0_s2 _⟩,
             ⟨by rw [f.comm_hd22_2, f.comm_hd0_2]; exact hm0_s2 _, by rw [f.comm_hd22_2, f.comm_hd1_2]; exact hm0_s2 _⟩⟩⟩
          comm_d0 := fun e => Subtype.ext (f.m2.comm_d0 e)
          comm_d1 := fun e => Subtype.ext (f.m2.comm_d1 e)
          comm_s0 := fun x => Subtype.ext (f.m2.comm_s0 x)
          comm_d20 := fun t => Subtype.ext (f.m2.comm_d20 t)
          comm_d21 := fun t => Subtype.ext (f.m2.comm_d21 t)
          comm_d22 := fun t => Subtype.ext (f.m2.comm_d22 t)
          comm_s10 := fun e => Subtype.ext (f.m2.comm_s10 e)
          comm_s11 := fun e => Subtype.ext (f.m2.comm_s11 e) }
      comm_hd0_0 := fun x => Subtype.ext (f.comm_hd0_0 x)
      comm_hd0_1 := fun e => Subtype.ext ((congrArg X.X0.d0 (f.comm_hd0_1 e)).trans (f.m0.comm_d0 (Y.hd0.f1 e)))
      comm_hd0_2 := fun t => Subtype.ext ((congrArg (fun u => X.X0.d0 (X.X0.d20 u)) (f.comm_hd0_2 t)).trans
        ((congrArg X.X0.d0 (f.m0.comm_d20 (Y.hd0.f2 t))).trans (f.m0.comm_d0 (Y.X0.d20 (Y.hd0.f2 t)))))
      comm_hd1_0 := fun x => Subtype.ext (f.comm_hd1_0 x)
      comm_hd1_1 := fun e => Subtype.ext ((congrArg X.X0.d0 (f.comm_hd1_1 e)).trans (f.m0.comm_d0 (Y.hd1.f1 e)))
      comm_hd1_2 := fun t => Subtype.ext ((congrArg (fun u => X.X0.d0 (X.X0.d20 u)) (f.comm_hd1_2 t)).trans
        ((congrArg X.X0.d0 (f.m0.comm_d20 (Y.hd1.f2 t))).trans (f.m0.comm_d0 (Y.X0.d20 (Y.hd1.f2 t)))))
      comm_hs0_0 := fun x => Subtype.ext (f.comm_hs0_0 x)
      comm_hs0_1 := fun e => Subtype.ext ((congrArg X.hs0.f1 (f.m0.comm_s0 (Y.X0.d0 e))).trans ((f.comm_hs0_1 _).trans (congrArg (fun u => f.m1.f1 (Y.hs0.f1 u)) (hY.1 e))))
      comm_hs0_2 := fun t => Subtype.ext ((congrArg (fun u => X.hs0.f2 (X.X0.s10 u)) (f.m0.comm_s0 _)).trans
        ((congrArg X.hs0.f2 (f.m0.comm_s10 _)).trans ((f.comm_hs0_2 _).trans (congrArg (fun u => f.m1.f2 (Y.hs0.f2 u)) (hY.2 t)))))
      comm_hd20_0 := fun x => Subtype.ext (f.comm_hd20_0 x)
      comm_hd20_1 := fun e => Subtype.ext (f.comm_hd20_1 e)
      comm_hd20_2 := fun t => Subtype.ext (f.comm_hd20_2 t)
      comm_hd21_0 := fun x => Subtype.ext (f.comm_hd21_0 x)
      comm_hd21_1 := fun e => Subtype.ext (f.comm_hd21_1 e)
      comm_hd21_2 := fun t => Subtype.ext (f.comm_hd21_2 t)
      comm_hd22_0 := fun x => Subtype.ext (f.comm_hd22_0 x)
      comm_hd22_1 := fun e => Subtype.ext (f.comm_hd22_1 e)
      comm_hd22_2 := fun t => Subtype.ext (f.comm_hd22_2 t)
      comm_hs10_0 := fun x => Subtype.ext (f.comm_hs10_0 x)
      comm_hs10_1 := fun e => Subtype.ext (f.comm_hs10_1 e)
      comm_hs10_2 := fun t => Subtype.ext (f.comm_hs10_2 t)
      comm_hs11_0 := fun x => Subtype.ext (f.comm_hs11_0 x)
      comm_hs11_1 := fun e => Subtype.ext (f.comm_hs11_1 e)
      comm_hs11_2 := fun t => Subtype.ext (f.comm_hs11_2 t) }
  refine ⟨g, ?_, ?_⟩
  · apply tuple2Map_ext
    · apply simpMap_ext
      · intro x; rfl
      · intro e; exact (f.m0.comm_s0 (Y.X0.d0 e)).trans (congrArg f.m0.f1 (hY.1 e))
      · intro t; exact (congrArg X.X0.s10 (f.m0.comm_s0 _)).trans ((f.m0.comm_s10 _).trans (congrArg f.m0.f2 (hY.2 t)))
    · apply simpMap_ext <;> intro _ <;> rfl
    · apply simpMap_ext <;> intro _ <;> rfl
  · intro g' hg'
    have h0_0 : ∀ x, (g'.m0.f0 x).1 = f.m0.f0 x := fun x =>
      congrArg (fun m : Tuple2Map Y X => m.m0.f0 x) hg'
    apply tuple2Map_ext
    · apply simpMap_ext
      · intro x; exact Subtype.ext (h0_0 x)
      · intro e
        have he := g'.m0.comm_d0 e
        dsimp [haugsengRight, constSimp] at he
        exact he.trans (Subtype.ext (h0_0 (Y.X0.d0 e)))
      · intro t
        have ht := (g'.m0.comm_d20 t).trans (g'.m0.comm_d0 (Y.X0.d20 t))
        dsimp [haugsengRight, constSimp] at ht
        exact ht.trans (Subtype.ext (h0_0 (Y.X0.d0 (Y.X0.d20 t))))
    · apply simpMap_ext
      · intro x; exact Subtype.ext (congrArg (fun m : Tuple2Map Y X => m.m1.f0 x) hg')
      · intro e; exact Subtype.ext (congrArg (fun m : Tuple2Map Y X => m.m1.f1 e) hg')
      · intro t; exact Subtype.ext (congrArg (fun m : Tuple2Map Y X => m.m1.f2 t) hg')
    · apply simpMap_ext
      · intro x; exact Subtype.ext (congrArg (fun m : Tuple2Map Y X => m.m2.f0 x) hg')
      · intro e; exact Subtype.ext (congrArg (fun m : Tuple2Map Y X => m.m2.f1 e) hg')
      · intro t; exact Subtype.ext (congrArg (fun m : Tuple2Map Y X => m.m2.f2 t) hg')

/-! ## Pillar 2: Explicit Pre-Segal Left Adjoint `L^pre : Tuple2 → Fold2` -/

private def pi0SimpMap (A : SimpSet) : SimpMap A (constSimp (Pi0 A)) where
  f0 := Quot.mk (EdgeRel A)
  f1 e := Quot.mk (EdgeRel A) (A.d0 e)
  f2 t := Quot.mk (EdgeRel A) (A.d0 (A.d20 t))
  comm_d0 _ := rfl
  comm_d1 e := (Quot.sound ⟨e, rfl, rfl⟩).symm
  comm_s0 x := congrArg (Quot.mk _) (A.d0_s0 x).symm
  comm_d20 _ := rfl
  comm_d21 t := congrArg (Quot.mk _) (A.d0_d21_eq_d0_d20 t).symm
  comm_d22 t := (Quot.sound ⟨A.d20 t, (A.d0_d22_eq_d1_d20 t).symm, rfl⟩).symm
  comm_s10 e := congrArg (fun u => Quot.mk (EdgeRel A) (A.d0 u)) (A.d20_s10 e).symm
  comm_s11 e := by dsimp [constSimp]; rw [A.d20_s11, A.d0_s0]

private inductive Rel1S0 (X : Tuple2Simp) : X.X1.S0 → X.X1.S0 → Prop where
  | edge (e : X.X0.S1) : Rel1S0 X (X.hs0.f0 (X.X0.d1 e)) (X.hs0.f0 (X.X0.d0 e))

private inductive Rel1S1 (X : Tuple2Simp) : X.X1.S1 → X.X1.S1 → Prop where
  | deg (e : X.X0.S1) : Rel1S1 X (X.hs0.f1 e) (X.X1.s0 (X.hs0.f0 (X.X0.d0 e)))
  | s0_rel {a b} : Rel1S0 X a b → Rel1S1 X (X.X1.s0 a) (X.X1.s0 b)

private inductive Rel1S2 (X : Tuple2Simp) : X.X1.S2 → X.X1.S2 → Prop where
  | deg (t : X.X0.S2) : Rel1S2 X (X.hs0.f2 t) (X.X1.s10 (X.X1.s0 (X.hs0.f0 (X.X0.d0 (X.X0.d20 t)))))
  | s10_rel {a b} : Rel1S1 X a b → Rel1S2 X (X.X1.s10 a) (X.X1.s10 b)
  | s11_rel {a b} : Rel1S1 X a b → Rel1S2 X (X.X1.s11 a) (X.X1.s11 b)

private inductive Rel2S0 (X : Tuple2Simp) : X.X2.S0 → X.X2.S0 → Prop where
  | hs10_rel {a b} : Rel1S0 X a b → Rel2S0 X (X.hs10.f0 a) (X.hs10.f0 b)
  | hs11_rel {a b} : Rel1S0 X a b → Rel2S0 X (X.hs11.f0 a) (X.hs11.f0 b)

private inductive Rel2S1 (X : Tuple2Simp) : X.X2.S1 → X.X2.S1 → Prop where
  | hs10_rel {a b} : Rel1S1 X a b → Rel2S1 X (X.hs10.f1 a) (X.hs10.f1 b)
  | hs11_rel {a b} : Rel1S1 X a b → Rel2S1 X (X.hs11.f1 a) (X.hs11.f1 b)
  | s0_rel {a b} : Rel2S0 X a b → Rel2S1 X (X.X2.s0 a) (X.X2.s0 b)

private inductive Rel2S2 (X : Tuple2Simp) : X.X2.S2 → X.X2.S2 → Prop where
  | hs10_rel {a b} : Rel1S2 X a b → Rel2S2 X (X.hs10.f2 a) (X.hs10.f2 b)
  | hs11_rel {a b} : Rel1S2 X a b → Rel2S2 X (X.hs11.f2 a) (X.hs11.f2 b)
  | s10_rel {a b} : Rel2S1 X a b → Rel2S2 X (X.X2.s10 a) (X.X2.s10 b)
  | s11_rel {a b} : Rel2S1 X a b → Rel2S2 X (X.X2.s11 a) (X.X2.s11 b)

private def preFoldX1 (X : Tuple2Simp) : SimpSet where
  S0 := Quot (Rel1S0 X)
  S1 := Quot (Rel1S1 X)
  S2 := Quot (Rel1S2 X)
  d0 := Quot.lift (fun e => Quot.mk (Rel1S0 X) (X.X1.d0 e)) (fun a b h => by
    cases h with
    | deg e => rw [X.hs0.comm_d0, X.X1.d0_s0]
    | s0_rel hr => rw [X.X1.d0_s0, X.X1.d0_s0]; exact Quot.sound hr)
  d1 := Quot.lift (fun e => Quot.mk (Rel1S0 X) (X.X1.d1 e)) (fun a b h => by
    cases h with
    | deg e => rw [X.hs0.comm_d1, X.X1.d1_s0]; exact Quot.sound (Rel1S0.edge e)
    | s0_rel hr => rw [X.X1.d1_s0, X.X1.d1_s0]; exact Quot.sound hr)
  s0 := Quot.lift (fun x => Quot.mk (Rel1S1 X) (X.X1.s0 x)) (fun _ _ h => Quot.sound (Rel1S1.s0_rel h))
  d20 := Quot.lift (fun t => Quot.mk (Rel1S1 X) (X.X1.d20 t)) (fun a b h => by
    cases h with
    | deg t => rw [X.hs0.comm_d20, X.X1.d20_s10]; exact Quot.sound (Rel1S1.deg (X.X0.d20 t))
    | s10_rel hr => rw [X.X1.d20_s10, X.X1.d20_s10]; exact Quot.sound hr
    | s11_rel hr =>
      rw [X.X1.d20_s11, X.X1.d20_s11]
      cases hr with
      | deg e => rw [X.hs0.comm_d0, X.X1.d0_s0]
      | s0_rel hr' => rw [X.X1.d0_s0, X.X1.d0_s0]; exact Quot.sound (Rel1S1.s0_rel hr'))
  d21 := Quot.lift (fun t => Quot.mk (Rel1S1 X) (X.X1.d21 t)) (fun a b h => by
    cases h with
    | deg t =>
      rw [X.hs0.comm_d21, X.X1.d21_s10, ← X.X0.d0_d21_eq_d0_d20 t]
      exact Quot.sound (Rel1S1.deg (X.X0.d21 t))
    | s10_rel hr => rw [X.X1.d21_s10, X.X1.d21_s10]; exact Quot.sound hr
    | s11_rel hr => rw [X.X1.d21_s11, X.X1.d21_s11]; exact Quot.sound hr)
  d22 := Quot.lift (fun t => Quot.mk (Rel1S1 X) (X.X1.d22 t)) (fun a b h => by
    cases h with
    | deg t =>
      rw [X.hs0.comm_d22, X.X1.d22_s10, X.X1.d1_s0]
      have h1 := Quot.sound (Rel1S1.deg (X.X0.d22 t))
      rw [X.X0.d0_d22_eq_d1_d20 t] at h1
      exact h1.trans (Quot.sound (Rel1S1.s0_rel (Rel1S0.edge (X.X0.d20 t))))
    | s10_rel hr =>
      rw [X.X1.d22_s10, X.X1.d22_s10]
      cases hr with
      | deg e => rw [X.hs0.comm_d1, X.X1.d1_s0]; exact Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e))
      | s0_rel hr' => rw [X.X1.d1_s0, X.X1.d1_s0]; exact Quot.sound (Rel1S1.s0_rel hr')
    | s11_rel hr => rw [X.X1.d22_s11, X.X1.d22_s11]; exact Quot.sound hr)
  s10 := Quot.lift (fun e => Quot.mk (Rel1S2 X) (X.X1.s10 e)) (fun _ _ h => Quot.sound (Rel1S2.s10_rel h))
  s11 := Quot.lift (fun e => Quot.mk (Rel1S2 X) (X.X1.s11 e)) (fun _ _ h => Quot.sound (Rel1S2.s11_rel h))
  d0_s0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.X1.d0_s0 x)
  d1_s0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.X1.d1_s0 x)
  d0_d22_eq_d1_d20 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.X1.d0_d22_eq_d1_d20 t)
  d1_d21_eq_d1_d22 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.X1.d1_d21_eq_d1_d22 t)
  d0_d21_eq_d0_d20 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.X1.d0_d21_eq_d0_d20 t)
  d20_s10 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X1.d20_s10 e)
  d21_s10 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X1.d21_s10 e)
  d22_s10 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X1.d22_s10 e)
  d20_s11 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X1.d20_s11 e)
  d21_s11 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X1.d21_s11 e)
  d22_s11 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X1.d22_s11 e)

private lemma rel1S1_d0_eq (X : Tuple2Simp) {a b : X.X1.S1} (h : Rel1S1 X a b) :
    Quot.mk (Rel1S0 X) (X.X1.d0 a) = Quot.mk (Rel1S0 X) (X.X1.d0 b) :=
  congrArg (preFoldX1 X).d0 (Quot.sound h)

private lemma rel1S1_d1_eq (X : Tuple2Simp) {a b : X.X1.S1} (h : Rel1S1 X a b) :
    Quot.mk (Rel1S0 X) (X.X1.d1 a) = Quot.mk (Rel1S0 X) (X.X1.d1 b) :=
  congrArg (preFoldX1 X).d1 (Quot.sound h)

private lemma rel1S2_d20_eq (X : Tuple2Simp) {a b : X.X1.S2} (h : Rel1S2 X a b) :
    Quot.mk (Rel1S1 X) (X.X1.d20 a) = Quot.mk (Rel1S1 X) (X.X1.d20 b) :=
  congrArg (preFoldX1 X).d20 (Quot.sound h)

private lemma rel1S2_d21_eq (X : Tuple2Simp) {a b : X.X1.S2} (h : Rel1S2 X a b) :
    Quot.mk (Rel1S1 X) (X.X1.d21 a) = Quot.mk (Rel1S1 X) (X.X1.d21 b) :=
  congrArg (preFoldX1 X).d21 (Quot.sound h)

private lemma rel1S2_d22_eq (X : Tuple2Simp) {a b : X.X1.S2} (h : Rel1S2 X a b) :
    Quot.mk (Rel1S1 X) (X.X1.d22 a) = Quot.mk (Rel1S1 X) (X.X1.d22 b) :=
  congrArg (preFoldX1 X).d22 (Quot.sound h)

private def preFoldX2 (X : Tuple2Simp) : SimpSet where
  S0 := Quot (Rel2S0 X)
  S1 := Quot (Rel2S1 X)
  S2 := Quot (Rel2S2 X)
  d0 := Quot.lift (fun e => Quot.mk (Rel2S0 X) (X.X2.d0 e)) (fun a b h => by
    cases h with
    | hs10_rel hr =>
      rw [X.hs10.comm_d0, X.hs10.comm_d0]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S0 X) (X.hs10.f0 x)) (fun _ _ h => Quot.sound (Rel2S0.hs10_rel h)))
        (rel1S1_d0_eq X hr)
    | hs11_rel hr =>
      rw [X.hs11.comm_d0, X.hs11.comm_d0]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S0 X) (X.hs11.f0 x)) (fun _ _ h => Quot.sound (Rel2S0.hs11_rel h)))
        (rel1S1_d0_eq X hr)
    | s0_rel hr => rw [X.X2.d0_s0, X.X2.d0_s0]; exact Quot.sound hr)
  d1 := Quot.lift (fun e => Quot.mk (Rel2S0 X) (X.X2.d1 e)) (fun a b h => by
    cases h with
    | hs10_rel hr =>
      rw [X.hs10.comm_d1, X.hs10.comm_d1]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S0 X) (X.hs10.f0 x)) (fun _ _ h => Quot.sound (Rel2S0.hs10_rel h)))
        (rel1S1_d1_eq X hr)
    | hs11_rel hr =>
      rw [X.hs11.comm_d1, X.hs11.comm_d1]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S0 X) (X.hs11.f0 x)) (fun _ _ h => Quot.sound (Rel2S0.hs11_rel h)))
        (rel1S1_d1_eq X hr)
    | s0_rel hr => rw [X.X2.d1_s0, X.X2.d1_s0]; exact Quot.sound hr)
  s0 := Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.X2.s0 x)) (fun _ _ h => Quot.sound (Rel2S1.s0_rel h))
  d20 := Quot.lift (fun t => Quot.mk (Rel2S1 X) (X.X2.d20 t)) (fun a b h => by
    cases h with
    | hs10_rel hr =>
      rw [X.hs10.comm_d20, X.hs10.comm_d20]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.hs10.f1 x)) (fun _ _ h => Quot.sound (Rel2S1.hs10_rel h)))
        (rel1S2_d20_eq X hr)
    | hs11_rel hr =>
      rw [X.hs11.comm_d20, X.hs11.comm_d20]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.hs11.f1 x)) (fun _ _ h => Quot.sound (Rel2S1.hs11_rel h)))
        (rel1S2_d20_eq X hr)
    | s10_rel hr => rw [X.X2.d20_s10, X.X2.d20_s10]; exact Quot.sound hr
    | s11_rel hr =>
      rw [X.X2.d20_s11, X.X2.d20_s11]
      cases hr with
      | hs10_rel hr' =>
        rw [X.hs10.comm_d0, X.hs10.comm_d0]
        exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.X2.s0 (X.hs10.f0 x)))
          (fun _ _ h => Quot.sound (Rel2S1.s0_rel (Rel2S0.hs10_rel h)))) (rel1S1_d0_eq X hr')
      | hs11_rel hr' =>
        rw [X.hs11.comm_d0, X.hs11.comm_d0]
        exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.X2.s0 (X.hs11.f0 x)))
          (fun _ _ h => Quot.sound (Rel2S1.s0_rel (Rel2S0.hs11_rel h)))) (rel1S1_d0_eq X hr')
      | s0_rel hr' => rw [X.X2.d0_s0, X.X2.d0_s0]; exact Quot.sound (Rel2S1.s0_rel hr'))
  d21 := Quot.lift (fun t => Quot.mk (Rel2S1 X) (X.X2.d21 t)) (fun a b h => by
    cases h with
    | hs10_rel hr =>
      rw [X.hs10.comm_d21, X.hs10.comm_d21]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.hs10.f1 x)) (fun _ _ h => Quot.sound (Rel2S1.hs10_rel h)))
        (rel1S2_d21_eq X hr)
    | hs11_rel hr =>
      rw [X.hs11.comm_d21, X.hs11.comm_d21]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.hs11.f1 x)) (fun _ _ h => Quot.sound (Rel2S1.hs11_rel h)))
        (rel1S2_d21_eq X hr)
    | s10_rel hr => rw [X.X2.d21_s10, X.X2.d21_s10]; exact Quot.sound hr
    | s11_rel hr => rw [X.X2.d21_s11, X.X2.d21_s11]; exact Quot.sound hr)
  d22 := Quot.lift (fun t => Quot.mk (Rel2S1 X) (X.X2.d22 t)) (fun a b h => by
    cases h with
    | hs10_rel hr =>
      rw [X.hs10.comm_d22, X.hs10.comm_d22]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.hs10.f1 x)) (fun _ _ h => Quot.sound (Rel2S1.hs10_rel h)))
        (rel1S2_d22_eq X hr)
    | hs11_rel hr =>
      rw [X.hs11.comm_d22, X.hs11.comm_d22]
      exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.hs11.f1 x)) (fun _ _ h => Quot.sound (Rel2S1.hs11_rel h)))
        (rel1S2_d22_eq X hr)
    | s10_rel hr =>
      rw [X.X2.d22_s10, X.X2.d22_s10]
      cases hr with
      | hs10_rel hr' =>
        rw [X.hs10.comm_d1, X.hs10.comm_d1]
        exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.X2.s0 (X.hs10.f0 x)))
          (fun _ _ h => Quot.sound (Rel2S1.s0_rel (Rel2S0.hs10_rel h)))) (rel1S1_d1_eq X hr')
      | hs11_rel hr' =>
        rw [X.hs11.comm_d1, X.hs11.comm_d1]
        exact congrArg (Quot.lift (fun x => Quot.mk (Rel2S1 X) (X.X2.s0 (X.hs11.f0 x)))
          (fun _ _ h => Quot.sound (Rel2S1.s0_rel (Rel2S0.hs11_rel h)))) (rel1S1_d1_eq X hr')
      | s0_rel hr' => rw [X.X2.d1_s0, X.X2.d1_s0]; exact Quot.sound (Rel2S1.s0_rel hr')
    | s11_rel hr => rw [X.X2.d22_s11, X.X2.d22_s11]; exact Quot.sound hr)
  s10 := Quot.lift (fun e => Quot.mk (Rel2S2 X) (X.X2.s10 e)) (fun _ _ h => Quot.sound (Rel2S2.s10_rel h))
  s11 := Quot.lift (fun e => Quot.mk (Rel2S2 X) (X.X2.s11 e)) (fun _ _ h => Quot.sound (Rel2S2.s11_rel h))
  d0_s0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.X2.d0_s0 x)
  d1_s0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.X2.d1_s0 x)
  d0_d22_eq_d1_d20 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.X2.d0_d22_eq_d1_d20 t)
  d1_d21_eq_d1_d22 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.X2.d1_d21_eq_d1_d22 t)
  d0_d21_eq_d0_d20 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.X2.d0_d21_eq_d0_d20 t)
  d20_s10 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X2.d20_s10 e)
  d21_s10 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X2.d21_s10 e)
  d22_s10 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X2.d22_s10 e)
  d20_s11 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X2.d20_s11 e)
  d21_s11 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X2.d21_s11 e)
  d22_s11 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.X2.d22_s11 e)

private lemma rel1S0_hd0 (X : Tuple2Simp) {a b : X.X1.S0} (h : Rel1S0 X a b) :
    Quot.mk (EdgeRel X.X0) (X.hd0.f0 a) = Quot.mk (EdgeRel X.X0) (X.hd0.f0 b) := by
  cases h with | edge e => rw [X.hd0_hs0_0, X.hd0_hs0_0]; exact Quot.sound ⟨e, rfl, rfl⟩

private lemma rel1S0_hd1 (X : Tuple2Simp) {a b : X.X1.S0} (h : Rel1S0 X a b) :
    Quot.mk (EdgeRel X.X0) (X.hd1.f0 a) = Quot.mk (EdgeRel X.X0) (X.hd1.f0 b) := by
  cases h with | edge e => rw [X.hd1_hs0_0, X.hd1_hs0_0]; exact Quot.sound ⟨e, rfl, rfl⟩

private lemma rel1S1_hd0 (X : Tuple2Simp) {a b : X.X1.S1} (h : Rel1S1 X a b) :
    Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.hd0.f1 a)) = Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.hd0.f1 b)) := by
  cases h with
  | deg e => rw [X.hd0_hs0_1, ← X.hd0.comm_s0, X.X0.d0_s0, X.hd0_hs0_0]
  | s0_rel hr => rw [← X.hd0.comm_s0, ← X.hd0.comm_s0, X.X0.d0_s0, X.X0.d0_s0]; exact rel1S0_hd0 X hr

private lemma rel1S1_hd1 (X : Tuple2Simp) {a b : X.X1.S1} (h : Rel1S1 X a b) :
    Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.hd1.f1 a)) = Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.hd1.f1 b)) := by
  cases h with
  | deg e => rw [X.hd1_hs0_1, ← X.hd1.comm_s0, X.X0.d0_s0, X.hd1_hs0_0]
  | s0_rel hr => rw [← X.hd1.comm_s0, ← X.hd1.comm_s0, X.X0.d0_s0, X.X0.d0_s0]; exact rel1S0_hd1 X hr

private lemma rel1S2_hd0 (X : Tuple2Simp) {a b : X.X1.S2} (h : Rel1S2 X a b) :
    Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.X0.d20 (X.hd0.f2 a))) =
    Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.X0.d20 (X.hd0.f2 b))) := by
  cases h with
  | deg t => rw [X.hd0_hs0_2, ← X.hd0.comm_s10, X.X0.d20_s10, ← X.hd0.comm_s0, X.X0.d0_s0, X.hd0_hs0_0]
  | s10_rel hr => rw [← X.hd0.comm_s10, ← X.hd0.comm_s10, X.X0.d20_s10, X.X0.d20_s10]; exact rel1S1_hd0 X hr
  | s11_rel hr => rw [← X.hd0.comm_s11, ← X.hd0.comm_s11, X.X0.d20_s11, X.X0.d20_s11, X.X0.d0_s0, X.X0.d0_s0]; exact rel1S1_hd0 X hr

private lemma rel1S2_hd1 (X : Tuple2Simp) {a b : X.X1.S2} (h : Rel1S2 X a b) :
    Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.X0.d20 (X.hd1.f2 a))) =
    Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.X0.d20 (X.hd1.f2 b))) := by
  cases h with
  | deg t => rw [X.hd1_hs0_2, ← X.hd1.comm_s10, X.X0.d20_s10, ← X.hd1.comm_s0, X.X0.d0_s0, X.hd1_hs0_0]
  | s10_rel hr => rw [← X.hd1.comm_s10, ← X.hd1.comm_s10, X.X0.d20_s10, X.X0.d20_s10]; exact rel1S1_hd1 X hr
  | s11_rel hr => rw [← X.hd1.comm_s11, ← X.hd1.comm_s11, X.X0.d20_s11, X.X0.d20_s11, X.X0.d0_s0, X.X0.d0_s0]; exact rel1S1_hd1 X hr

private def preFoldLeft (X : Tuple2Simp) : Tuple2Simp where
  X0 := constSimp (Pi0 X.X0)
  X1 := preFoldX1 X
  X2 := preFoldX2 X
  hd0 :=
    { f0 := Quot.lift (fun x => Quot.mk (EdgeRel X.X0) (X.hd0.f0 x)) (fun _ _ h => rel1S0_hd0 X h)
      f1 := Quot.lift (fun e => Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.hd0.f1 e))) (fun _ _ h => rel1S1_hd0 X h)
      f2 := Quot.lift (fun t => Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.X0.d20 (X.hd0.f2 t)))) (fun _ _ h => rel1S2_hd0 X h)
      comm_d0 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd0.comm_d0 e)
      comm_d1 := fun e => by
        induction e using Quot.ind with | _ e =>
        dsimp [constSimp, preFoldX1]
        rw [← X.hd0.comm_d1]
        exact (Quot.sound ⟨X.hd0.f1 e, rfl, rfl⟩).symm
      comm_s0 := fun x => by
        induction x using Quot.ind with | _ x =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd0.comm_s0, X.X0.d0_s0]
      comm_d20 := fun t => by
        induction t using Quot.ind with | _ t =>
        exact congrArg (fun u => Quot.mk (EdgeRel X.X0) (X.X0.d0 u)) (X.hd0.comm_d20 t)
      comm_d21 := fun t => by
        induction t using Quot.ind with | _ t =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd0.comm_d21, X.X0.d0_d21_eq_d0_d20]
      comm_d22 := fun t => by
        induction t using Quot.ind with | _ t =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd0.comm_d22]
        exact (Quot.sound ⟨X.X0.d20 (X.hd0.f2 t), (X.X0.d0_d22_eq_d1_d20 _).symm, rfl⟩).symm
      comm_s10 := fun e => by
        induction e using Quot.ind with | _ e =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd0.comm_s10, X.X0.d20_s10]
      comm_s11 := fun e => by
        induction e using Quot.ind with | _ e =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd0.comm_s11, X.X0.d20_s11, X.X0.d0_s0] }
  hd1 :=
    { f0 := Quot.lift (fun x => Quot.mk (EdgeRel X.X0) (X.hd1.f0 x)) (fun _ _ h => rel1S0_hd1 X h)
      f1 := Quot.lift (fun e => Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.hd1.f1 e))) (fun _ _ h => rel1S1_hd1 X h)
      f2 := Quot.lift (fun t => Quot.mk (EdgeRel X.X0) (X.X0.d0 (X.X0.d20 (X.hd1.f2 t)))) (fun _ _ h => rel1S2_hd1 X h)
      comm_d0 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd1.comm_d0 e)
      comm_d1 := fun e => by
        induction e using Quot.ind with | _ e =>
        dsimp [constSimp, preFoldX1]
        rw [← X.hd1.comm_d1]
        exact (Quot.sound ⟨X.hd1.f1 e, rfl, rfl⟩).symm
      comm_s0 := fun x => by
        induction x using Quot.ind with | _ x =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd1.comm_s0, X.X0.d0_s0]
      comm_d20 := fun t => by
        induction t using Quot.ind with | _ t =>
        exact congrArg (fun u => Quot.mk (EdgeRel X.X0) (X.X0.d0 u)) (X.hd1.comm_d20 t)
      comm_d21 := fun t => by
        induction t using Quot.ind with | _ t =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd1.comm_d21, X.X0.d0_d21_eq_d0_d20]
      comm_d22 := fun t => by
        induction t using Quot.ind with | _ t =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd1.comm_d22]
        exact (Quot.sound ⟨X.X0.d20 (X.hd1.f2 t), (X.X0.d0_d22_eq_d1_d20 _).symm, rfl⟩).symm
      comm_s10 := fun e => by
        induction e using Quot.ind with | _ e =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd1.comm_s10, X.X0.d20_s10]
      comm_s11 := fun e => by
        induction e using Quot.ind with | _ e =>
        dsimp [constSimp, preFoldX1]; rw [← X.hd1.comm_s11, X.X0.d20_s11, X.X0.d0_s0] }
  hs0 :=
    { f0 := Quot.lift (fun x => Quot.mk (Rel1S0 X) (X.hs0.f0 x)) (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S0.edge e))
      f1 := Quot.lift (fun x => Quot.mk (Rel1S1 X) (X.X1.s0 (X.hs0.f0 x)))
        (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))
      f2 := Quot.lift (fun x => Quot.mk (Rel1S2 X) (X.X1.s10 (X.X1.s0 (X.hs0.f0 x))))
        (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S2.s10_rel (Rel1S1.s0_rel (Rel1S0.edge e))))
      comm_d0 := fun x => by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.X1.d0_s0 _)
      comm_d1 := fun x => by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.X1.d1_s0 _)
      comm_s0 := fun x => by induction x using Quot.ind with | _ x => rfl
      comm_d20 := fun x => by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.X1.d20_s10 _)
      comm_d21 := fun x => by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.X1.d21_s10 _)
      comm_d22 := fun x => by
        induction x using Quot.ind with | _ x =>
        dsimp [constSimp, preFoldX1]; rw [X.X1.d22_s10, X.X1.d1_s0]
      comm_s10 := fun x => by induction x using Quot.ind with | _ x => rfl
      comm_s11 := fun x => by
        induction x using Quot.ind with | _ x =>
        dsimp [constSimp, preFoldX1]
        have h1 : Quot.mk (Rel1S2 X) (X.hs0.f2 (X.X0.s11 (X.X0.s0 x))) =
            Quot.mk (Rel1S2 X) (X.X1.s10 (X.X1.s0 (X.hs0.f0 x))) := by
          have h := Quot.sound (Rel1S2.deg (X.X0.s11 (X.X0.s0 x)))
          rw [X.X0.d20_s11, X.X0.d0_s0, X.X0.d0_s0] at h
          exact h
        rw [← X.hs0.comm_s11, ← X.hs0.comm_s0] at h1
        exact h1 }
  hd20 :=
    { f0 := Quot.lift (fun x => Quot.mk (Rel1S0 X) (X.hd20.f0 x)) (fun _ _ h => by
        cases h with
        | hs10_rel hr => rw [X.hd20_hs10_0, X.hd20_hs10_0]; exact Quot.sound hr
        | hs11_rel hr =>
          rw [X.hd20_hs11_0, X.hd20_hs11_0]
          cases hr with | edge e => rw [X.hd0_hs0_0, X.hd0_hs0_0]; exact Quot.sound (Rel1S0.edge e))
      f1 := Quot.lift (fun e => Quot.mk (Rel1S1 X) (X.hd20.f1 e)) (fun _ _ h => by
        cases h with
        | hs10_rel hr => rw [X.hd20_hs10_1, X.hd20_hs10_1]; exact Quot.sound hr
        | hs11_rel hr =>
          rw [X.hd20_hs11_1, X.hd20_hs11_1]
          exact congrArg (Quot.lift (fun x => Quot.mk (Rel1S1 X) (X.X1.s0 (X.hs0.f0 x)))
            (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))) (rel1S1_hd0 X hr)
            |> fun h' => (Quot.sound (Rel1S1.deg (X.hd0.f1 _))).trans (h'.trans (Quot.sound (Rel1S1.deg (X.hd0.f1 _))).symm)
        | s0_rel hr =>
          rw [← X.hd20.comm_s0, ← X.hd20.comm_s0]
          cases hr with
          | hs10_rel hr' => rw [X.hd20_hs10_0, X.hd20_hs10_0]; exact Quot.sound (Rel1S1.s0_rel hr')
          | hs11_rel hr' =>
            rw [X.hd20_hs11_0, X.hd20_hs11_0]
            cases hr' with | edge e => rw [X.hd0_hs0_0, X.hd0_hs0_0]; exact Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))
      f2 := Quot.lift (fun t => Quot.mk (Rel1S2 X) (X.hd20.f2 t)) (fun _ _ h => by
        cases h with
        | hs10_rel hr => rw [X.hd20_hs10_2, X.hd20_hs10_2]; exact Quot.sound hr
        | hs11_rel hr =>
          rw [X.hd20_hs11_2, X.hd20_hs11_2]
          exact congrArg (Quot.lift (fun x => Quot.mk (Rel1S2 X) (X.X1.s10 (X.X1.s0 (X.hs0.f0 x))))
            (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S2.s10_rel (Rel1S1.s0_rel (Rel1S0.edge e))))) (rel1S2_hd0 X hr)
            |> fun h' => (Quot.sound (Rel1S2.deg (X.hd0.f2 _))).trans (h'.trans (Quot.sound (Rel1S2.deg (X.hd0.f2 _))).symm)
        | s10_rel hr =>
          rw [← X.hd20.comm_s10, ← X.hd20.comm_s10]
          exact congrArg (preFoldX1 X).s10 (congrArg (Quot.lift (fun e => Quot.mk (Rel1S1 X) (X.hd20.f1 e)) (fun _ _ h => by
            cases h with
            | hs10_rel hr' => rw [X.hd20_hs10_1, X.hd20_hs10_1]; exact Quot.sound hr'
            | hs11_rel hr' =>
              rw [X.hd20_hs11_1, X.hd20_hs11_1]
              exact congrArg (Quot.lift (fun x => Quot.mk (Rel1S1 X) (X.X1.s0 (X.hs0.f0 x)))
                (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))) (rel1S1_hd0 X hr')
                |> fun h' => (Quot.sound (Rel1S1.deg (X.hd0.f1 _))).trans (h'.trans (Quot.sound (Rel1S1.deg (X.hd0.f1 _))).symm)
            | s0_rel hr' =>
              rw [← X.hd20.comm_s0, ← X.hd20.comm_s0]
              cases hr' with
              | hs10_rel hr'' => rw [X.hd20_hs10_0, X.hd20_hs10_0]; exact Quot.sound (Rel1S1.s0_rel hr'')
              | hs11_rel hr'' =>
                rw [X.hd20_hs11_0, X.hd20_hs11_0]
                cases hr'' with | edge e => rw [X.hd0_hs0_0, X.hd0_hs0_0]; exact Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))) (Quot.sound hr))
        | s11_rel hr =>
          rw [← X.hd20.comm_s11, ← X.hd20.comm_s11]
          exact congrArg (preFoldX1 X).s11 (congrArg (Quot.lift (fun e => Quot.mk (Rel1S1 X) (X.hd20.f1 e)) (fun _ _ h => by
            cases h with
            | hs10_rel hr' => rw [X.hd20_hs10_1, X.hd20_hs10_1]; exact Quot.sound hr'
            | hs11_rel hr' =>
              rw [X.hd20_hs11_1, X.hd20_hs11_1]
              exact congrArg (Quot.lift (fun x => Quot.mk (Rel1S1 X) (X.X1.s0 (X.hs0.f0 x)))
                (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))) (rel1S1_hd0 X hr')
                |> fun h' => (Quot.sound (Rel1S1.deg (X.hd0.f1 _))).trans (h'.trans (Quot.sound (Rel1S1.deg (X.hd0.f1 _))).symm)
            | s0_rel hr' =>
              rw [← X.hd20.comm_s0, ← X.hd20.comm_s0]
              cases hr' with
              | hs10_rel hr'' => rw [X.hd20_hs10_0, X.hd20_hs10_0]; exact Quot.sound (Rel1S1.s0_rel hr'')
              | hs11_rel hr'' =>
                rw [X.hd20_hs11_0, X.hd20_hs11_0]
                cases hr'' with | edge e => rw [X.hd0_hs0_0, X.hd0_hs0_0]; exact Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))) (Quot.sound hr)))
      comm_d0 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd20.comm_d0 e)
      comm_d1 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd20.comm_d1 e)
      comm_s0 := fun x => by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd20.comm_s0 x)
      comm_d20 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd20.comm_d20 t)
      comm_d21 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd20.comm_d21 t)
      comm_d22 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd20.comm_d22 t)
      comm_s10 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd20.comm_s10 e)
      comm_s11 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd20.comm_s11 e) }
  hd21 :=
    { f0 := Quot.lift (fun x => Quot.mk (Rel1S0 X) (X.hd21.f0 x)) (fun _ _ h => by
        cases h with
        | hs10_rel hr => rw [X.hd21_hs10_0, X.hd21_hs10_0]; exact Quot.sound hr
        | hs11_rel hr => rw [X.hd21_hs11_0, X.hd21_hs11_0]; exact Quot.sound hr)
      f1 := Quot.lift (fun e => Quot.mk (Rel1S1 X) (X.hd21.f1 e)) (fun _ _ h => by
        cases h with
        | hs10_rel hr => rw [X.hd21_hs10_1, X.hd21_hs10_1]; exact Quot.sound hr
        | hs11_rel hr => rw [X.hd21_hs11_1, X.hd21_hs11_1]; exact Quot.sound hr
        | s0_rel hr =>
          rw [← X.hd21.comm_s0, ← X.hd21.comm_s0]
          cases hr with
          | hs10_rel hr' => rw [X.hd21_hs10_0, X.hd21_hs10_0]; exact Quot.sound (Rel1S1.s0_rel hr')
          | hs11_rel hr' => rw [X.hd21_hs11_0, X.hd21_hs11_0]; exact Quot.sound (Rel1S1.s0_rel hr'))
      f2 := Quot.lift (fun t => Quot.mk (Rel1S2 X) (X.hd21.f2 t)) (fun _ _ h => by
        cases h with
        | hs10_rel hr => rw [X.hd21_hs10_2, X.hd21_hs10_2]; exact Quot.sound hr
        | hs11_rel hr => rw [X.hd21_hs11_2, X.hd21_hs11_2]; exact Quot.sound hr
        | s10_rel hr =>
          rw [← X.hd21.comm_s10, ← X.hd21.comm_s10]
          cases hr with
          | hs10_rel hr' => rw [X.hd21_hs10_1, X.hd21_hs10_1]; exact Quot.sound (Rel1S2.s10_rel hr')
          | hs11_rel hr' => rw [X.hd21_hs11_1, X.hd21_hs11_1]; exact Quot.sound (Rel1S2.s10_rel hr')
          | s0_rel hr' =>
            rw [← X.hd21.comm_s0, ← X.hd21.comm_s0]
            cases hr' with
            | hs10_rel hr'' => rw [X.hd21_hs10_0, X.hd21_hs10_0]; exact Quot.sound (Rel1S2.s10_rel (Rel1S1.s0_rel hr''))
            | hs11_rel hr'' => rw [X.hd21_hs11_0, X.hd21_hs11_0]; exact Quot.sound (Rel1S2.s10_rel (Rel1S1.s0_rel hr''))
        | s11_rel hr =>
          rw [← X.hd21.comm_s11, ← X.hd21.comm_s11]
          cases hr with
          | hs10_rel hr' => rw [X.hd21_hs10_1, X.hd21_hs10_1]; exact Quot.sound (Rel1S2.s11_rel hr')
          | hs11_rel hr' => rw [X.hd21_hs11_1, X.hd21_hs11_1]; exact Quot.sound (Rel1S2.s11_rel hr')
          | s0_rel hr' =>
            rw [← X.hd21.comm_s0, ← X.hd21.comm_s0]
            cases hr' with
            | hs10_rel hr'' => rw [X.hd21_hs10_0, X.hd21_hs10_0]; exact Quot.sound (Rel1S2.s11_rel (Rel1S1.s0_rel hr''))
            | hs11_rel hr'' => rw [X.hd21_hs11_0, X.hd21_hs11_0]; exact Quot.sound (Rel1S2.s11_rel (Rel1S1.s0_rel hr'')))
      comm_d0 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd21.comm_d0 e)
      comm_d1 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd21.comm_d1 e)
      comm_s0 := fun x => by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd21.comm_s0 x)
      comm_d20 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd21.comm_d20 t)
      comm_d21 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd21.comm_d21 t)
      comm_d22 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd21.comm_d22 t)
      comm_s10 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd21.comm_s10 e)
      comm_s11 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd21.comm_s11 e) }
  hd22 :=
    { f0 := Quot.lift (fun x => Quot.mk (Rel1S0 X) (X.hd22.f0 x)) (fun _ _ h => by
        cases h with
        | hs10_rel hr =>
          rw [X.hd22_hs10_0, X.hd22_hs10_0]
          cases hr with | edge e => rw [X.hd1_hs0_0, X.hd1_hs0_0]; exact Quot.sound (Rel1S0.edge e)
        | hs11_rel hr => rw [X.hd22_hs11_0, X.hd22_hs11_0]; exact Quot.sound hr)
      f1 := Quot.lift (fun e => Quot.mk (Rel1S1 X) (X.hd22.f1 e)) (fun _ _ h => by
        cases h with
        | hs10_rel hr =>
          rw [X.hd22_hs10_1, X.hd22_hs10_1]
          exact congrArg (Quot.lift (fun x => Quot.mk (Rel1S1 X) (X.X1.s0 (X.hs0.f0 x)))
            (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))) (rel1S1_hd1 X hr)
            |> fun h' => (Quot.sound (Rel1S1.deg (X.hd1.f1 _))).trans (h'.trans (Quot.sound (Rel1S1.deg (X.hd1.f1 _))).symm)
        | hs11_rel hr => rw [X.hd22_hs11_1, X.hd22_hs11_1]; exact Quot.sound hr
        | s0_rel hr =>
          rw [← X.hd22.comm_s0, ← X.hd22.comm_s0]
          cases hr with
          | hs10_rel hr' =>
            rw [X.hd22_hs10_0, X.hd22_hs10_0]
            cases hr' with | edge e => rw [X.hd1_hs0_0, X.hd1_hs0_0]; exact Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e))
          | hs11_rel hr' => rw [X.hd22_hs11_0, X.hd22_hs11_0]; exact Quot.sound (Rel1S1.s0_rel hr'))
      f2 := Quot.lift (fun t => Quot.mk (Rel1S2 X) (X.hd22.f2 t)) (fun _ _ h => by
        cases h with
        | hs10_rel hr =>
          rw [X.hd22_hs10_2, X.hd22_hs10_2]
          exact congrArg (Quot.lift (fun x => Quot.mk (Rel1S2 X) (X.X1.s10 (X.X1.s0 (X.hs0.f0 x))))
            (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S2.s10_rel (Rel1S1.s0_rel (Rel1S0.edge e))))) (rel1S2_hd1 X hr)
            |> fun h' => (Quot.sound (Rel1S2.deg (X.hd1.f2 _))).trans (h'.trans (Quot.sound (Rel1S2.deg (X.hd1.f2 _))).symm)
        | hs11_rel hr => rw [X.hd22_hs11_2, X.hd22_hs11_2]; exact Quot.sound hr
        | s10_rel hr =>
          rw [← X.hd22.comm_s10, ← X.hd22.comm_s10]
          exact congrArg (preFoldX1 X).s10 (congrArg (Quot.lift (fun e => Quot.mk (Rel1S1 X) (X.hd22.f1 e)) (fun _ _ h => by
            cases h with
            | hs10_rel hr' =>
              rw [X.hd22_hs10_1, X.hd22_hs10_1]
              exact congrArg (Quot.lift (fun x => Quot.mk (Rel1S1 X) (X.X1.s0 (X.hs0.f0 x)))
                (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))) (rel1S1_hd1 X hr')
                |> fun h' => (Quot.sound (Rel1S1.deg (X.hd1.f1 _))).trans (h'.trans (Quot.sound (Rel1S1.deg (X.hd1.f1 _))).symm)
            | hs11_rel hr' => rw [X.hd22_hs11_1, X.hd22_hs11_1]; exact Quot.sound hr'
            | s0_rel hr' =>
              rw [← X.hd22.comm_s0, ← X.hd22.comm_s0]
              cases hr' with
              | hs10_rel hr'' =>
                rw [X.hd22_hs10_0, X.hd22_hs10_0]
                cases hr'' with | edge e => rw [X.hd1_hs0_0, X.hd1_hs0_0]; exact Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e))
              | hs11_rel hr'' => rw [X.hd22_hs11_0, X.hd22_hs11_0]; exact Quot.sound (Rel1S1.s0_rel hr''))) (Quot.sound hr))
        | s11_rel hr =>
          rw [← X.hd22.comm_s11, ← X.hd22.comm_s11]
          exact congrArg (preFoldX1 X).s11 (congrArg (Quot.lift (fun e => Quot.mk (Rel1S1 X) (X.hd22.f1 e)) (fun _ _ h => by
            cases h with
            | hs10_rel hr' =>
              rw [X.hd22_hs10_1, X.hd22_hs10_1]
              exact congrArg (Quot.lift (fun x => Quot.mk (Rel1S1 X) (X.X1.s0 (X.hs0.f0 x)))
                (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e)))) (rel1S1_hd1 X hr')
                |> fun h' => (Quot.sound (Rel1S1.deg (X.hd1.f1 _))).trans (h'.trans (Quot.sound (Rel1S1.deg (X.hd1.f1 _))).symm)
            | hs11_rel hr' => rw [X.hd22_hs11_1, X.hd22_hs11_1]; exact Quot.sound hr'
            | s0_rel hr' =>
              rw [← X.hd22.comm_s0, ← X.hd22.comm_s0]
              cases hr' with
              | hs10_rel hr'' =>
                rw [X.hd22_hs10_0, X.hd22_hs10_0]
                cases hr'' with | edge e => rw [X.hd1_hs0_0, X.hd1_hs0_0]; exact Quot.sound (Rel1S1.s0_rel (Rel1S0.edge e))
              | hs11_rel hr'' => rw [X.hd22_hs11_0, X.hd22_hs11_0]; exact Quot.sound (Rel1S1.s0_rel hr''))) (Quot.sound hr)))
      comm_d0 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd22.comm_d0 e)
      comm_d1 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd22.comm_d1 e)
      comm_s0 := fun x => by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd22.comm_s0 x)
      comm_d20 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd22.comm_d20 t)
      comm_d21 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd22.comm_d21 t)
      comm_d22 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd22.comm_d22 t)
      comm_s10 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd22.comm_s10 e)
      comm_s11 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd22.comm_s11 e) }
  hs10 :=
    { f0 := Quot.lift (fun x => Quot.mk (Rel2S0 X) (X.hs10.f0 x)) (fun _ _ h => Quot.sound (Rel2S0.hs10_rel h))
      f1 := Quot.lift (fun e => Quot.mk (Rel2S1 X) (X.hs10.f1 e)) (fun _ _ h => Quot.sound (Rel2S1.hs10_rel h))
      f2 := Quot.lift (fun t => Quot.mk (Rel2S2 X) (X.hs10.f2 t)) (fun _ _ h => Quot.sound (Rel2S2.hs10_rel h))
      comm_d0 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hs10.comm_d0 e)
      comm_d1 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hs10.comm_d1 e)
      comm_s0 := fun x => by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hs10.comm_s0 x)
      comm_d20 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hs10.comm_d20 t)
      comm_d21 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hs10.comm_d21 t)
      comm_d22 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hs10.comm_d22 t)
      comm_s10 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hs10.comm_s10 e)
      comm_s11 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hs10.comm_s11 e) }
  hs11 :=
    { f0 := Quot.lift (fun x => Quot.mk (Rel2S0 X) (X.hs11.f0 x)) (fun _ _ h => Quot.sound (Rel2S0.hs11_rel h))
      f1 := Quot.lift (fun e => Quot.mk (Rel2S1 X) (X.hs11.f1 e)) (fun _ _ h => Quot.sound (Rel2S1.hs11_rel h))
      f2 := Quot.lift (fun t => Quot.mk (Rel2S2 X) (X.hs11.f2 t)) (fun _ _ h => Quot.sound (Rel2S2.hs11_rel h))
      comm_d0 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hs11.comm_d0 e)
      comm_d1 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hs11.comm_d1 e)
      comm_s0 := fun x => by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hs11.comm_s0 x)
      comm_d20 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hs11.comm_d20 t)
      comm_d21 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hs11.comm_d21 t)
      comm_d22 := fun t => by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hs11.comm_d22 t)
      comm_s10 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hs11.comm_s10 e)
      comm_s11 := fun e => by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hs11.comm_s11 e) }
  hd0_hs0_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd0_hs0_0 x)
  hd0_hs0_1 x := by
    induction x using Quot.ind with | _ x =>
    dsimp [constSimp, preFoldX1]; rw [← X.hd0.comm_s0, X.X0.d0_s0, X.hd0_hs0_0]
  hd0_hs0_2 x := by
    induction x using Quot.ind with | _ x =>
    dsimp [constSimp, preFoldX1]; rw [← X.hd0.comm_s10, X.X0.d20_s10, ← X.hd0.comm_s0, X.X0.d0_s0, X.hd0_hs0_0]
  hd1_hs0_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd1_hs0_0 x)
  hd1_hs0_1 x := by
    induction x using Quot.ind with | _ x =>
    dsimp [constSimp, preFoldX1]; rw [← X.hd1.comm_s0, X.X0.d0_s0, X.hd1_hs0_0]
  hd1_hs0_2 x := by
    induction x using Quot.ind with | _ x =>
    dsimp [constSimp, preFoldX1]; rw [← X.hd1.comm_s10, X.X0.d20_s10, ← X.hd1.comm_s0, X.X0.d0_s0, X.hd1_hs0_0]
  hd0_hd22_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd0_hd22_0 x)
  hd0_hd22_1 e := by induction e using Quot.ind with | _ e => exact congrArg (fun u => Quot.mk _ (X.X0.d0 u)) (X.hd0_hd22_1 e)
  hd0_hd22_2 t := by induction t using Quot.ind with | _ t => exact congrArg (fun u => Quot.mk _ (X.X0.d0 (X.X0.d20 u))) (X.hd0_hd22_2 t)
  hd1_hd21_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd1_hd21_0 x)
  hd1_hd21_1 e := by induction e using Quot.ind with | _ e => exact congrArg (fun u => Quot.mk _ (X.X0.d0 u)) (X.hd1_hd21_1 e)
  hd1_hd21_2 t := by induction t using Quot.ind with | _ t => exact congrArg (fun u => Quot.mk _ (X.X0.d0 (X.X0.d20 u))) (X.hd1_hd21_2 t)
  hd0_hd21_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd0_hd21_0 x)
  hd0_hd21_1 e := by induction e using Quot.ind with | _ e => exact congrArg (fun u => Quot.mk _ (X.X0.d0 u)) (X.hd0_hd21_1 e)
  hd0_hd21_2 t := by induction t using Quot.ind with | _ t => exact congrArg (fun u => Quot.mk _ (X.X0.d0 (X.X0.d20 u))) (X.hd0_hd21_2 t)
  hd20_hs10_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd20_hs10_0 x)
  hd20_hs10_1 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd20_hs10_1 e)
  hd20_hs10_2 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd20_hs10_2 t)
  hd21_hs10_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd21_hs10_0 x)
  hd21_hs10_1 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd21_hs10_1 e)
  hd21_hs10_2 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd21_hs10_2 t)
  hd22_hs10_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd22_hs10_0 x)
  hd22_hs10_1 e := by
    induction e using Quot.ind with | _ e =>
    dsimp [preFoldX1, preFoldX2]; rw [X.hd22_hs10_1]; exact Quot.sound (Rel1S1.deg (X.hd1.f1 e))
  hd22_hs10_2 t := by
    induction t using Quot.ind with | _ t =>
    dsimp [preFoldX1, preFoldX2]; rw [X.hd22_hs10_2]; exact Quot.sound (Rel1S2.deg (X.hd1.f2 t))
  hd20_hs11_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd20_hs11_0 x)
  hd20_hs11_1 e := by
    induction e using Quot.ind with | _ e =>
    dsimp [preFoldX1, preFoldX2]; rw [X.hd20_hs11_1]; exact Quot.sound (Rel1S1.deg (X.hd0.f1 e))
  hd20_hs11_2 t := by
    induction t using Quot.ind with | _ t =>
    dsimp [preFoldX1, preFoldX2]; rw [X.hd20_hs11_2]; exact Quot.sound (Rel1S2.deg (X.hd0.f2 t))
  hd21_hs11_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd21_hs11_0 x)
  hd21_hs11_1 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd21_hs11_1 e)
  hd21_hs11_2 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd21_hs11_2 t)
  hd22_hs11_0 x := by induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (X.hd22_hs11_0 x)
  hd22_hs11_1 e := by induction e using Quot.ind with | _ e => exact congrArg (Quot.mk _) (X.hd22_hs11_1 e)
  hd22_hs11_2 t := by induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (X.hd22_hs11_2 t)

private def preFoldUnit (X : Tuple2Simp) : Tuple2Map X (preFoldLeft X) where
  m0 := pi0SimpMap X.X0
  m1 :=
    { f0 := Quot.mk (Rel1S0 X)
      f1 := Quot.mk (Rel1S1 X)
      f2 := Quot.mk (Rel1S2 X)
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  m2 :=
    { f0 := Quot.mk (Rel2S0 X)
      f1 := Quot.mk (Rel2S1 X)
      f2 := Quot.mk (Rel2S2 X)
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  comm_hd0_0 _ := rfl
  comm_hd0_1 _ := rfl
  comm_hd0_2 _ := rfl
  comm_hd1_0 _ := rfl
  comm_hd1_1 _ := rfl
  comm_hd1_2 _ := rfl
  comm_hs0_0 _ := rfl
  comm_hs0_1 e := (Quot.sound (Rel1S1.deg e)).symm
  comm_hs0_2 t := (Quot.sound (Rel1S2.deg t)).symm
  comm_hd20_0 _ := rfl
  comm_hd20_1 _ := rfl
  comm_hd20_2 _ := rfl
  comm_hd21_0 _ := rfl
  comm_hd21_1 _ := rfl
  comm_hd21_2 _ := rfl
  comm_hd22_0 _ := rfl
  comm_hd22_1 _ := rfl
  comm_hd22_2 _ := rfl
  comm_hs10_0 _ := rfl
  comm_hs10_1 _ := rfl
  comm_hs10_2 _ := rfl
  comm_hs11_0 _ := rfl
  comm_hs11_1 _ := rfl
  comm_hs11_2 _ := rfl

private lemma preFoldLeft_univ (X Y : Tuple2Simp) (hY : IsFold2 Y) (f : Tuple2Map X Y) :
    ∃ g : Tuple2Map (preFoldLeft X) Y,
      Tuple2Map.comp g (preFoldUnit X) = f ∧
      ∀ g' : Tuple2Map (preFoldLeft X) Y, Tuple2Map.comp g' (preFoldUnit X) = f → g' = g := by
  have hm0_edge : ∀ a b, EdgeRel X.X0 a b → f.m0.f0 a = f.m0.f0 b := by
    rintro a b ⟨e, rfl, rfl⟩
    rw [← f.m0.comm_d1, ← f.m0.comm_d0, isConst_d1_eq_d0 hY]
  have hm1_0 : ∀ a b, Rel1S0 X a b → f.m1.f0 a = f.m1.f0 b := by
    intro a b h; cases h with | edge e =>
    rw [← f.comm_hs0_0, ← f.comm_hs0_0, hm0_edge _ _ ⟨e, rfl, rfl⟩]
  have hm1_1 : ∀ a b, Rel1S1 X a b → f.m1.f1 a = f.m1.f1 b := by
    intro a b h; cases h with
    | deg e =>
      rw [← f.comm_hs0_1, ← f.m1.comm_s0, ← f.comm_hs0_0, ← f.m0.comm_d0, Y.hs0.comm_s0, hY.1]
    | s0_rel hr => rw [← f.m1.comm_s0, ← f.m1.comm_s0, hm1_0 _ _ hr]
  have hm1_2 : ∀ a b, Rel1S2 X a b → f.m1.f2 a = f.m1.f2 b := by
    intro a b h; cases h with
    | deg t =>
      rw [← f.comm_hs0_2, ← f.m1.comm_s10, ← f.m1.comm_s0, ← f.comm_hs0_0, ← f.m0.comm_d0, ← f.m0.comm_d20,
        Y.hs0.comm_s0, Y.hs0.comm_s10, hY.2]
    | s10_rel hr => rw [← f.m1.comm_s10, ← f.m1.comm_s10, hm1_1 _ _ hr]
    | s11_rel hr => rw [← f.m1.comm_s11, ← f.m1.comm_s11, hm1_1 _ _ hr]
  have hm2_0 : ∀ a b, Rel2S0 X a b → f.m2.f0 a = f.m2.f0 b := by
    intro a b h; cases h with
    | hs10_rel hr => rw [← f.comm_hs10_0, ← f.comm_hs10_0, hm1_0 _ _ hr]
    | hs11_rel hr => rw [← f.comm_hs11_0, ← f.comm_hs11_0, hm1_0 _ _ hr]
  have hm2_1 : ∀ a b, Rel2S1 X a b → f.m2.f1 a = f.m2.f1 b := by
    intro a b h; cases h with
    | hs10_rel hr => rw [← f.comm_hs10_1, ← f.comm_hs10_1, hm1_1 _ _ hr]
    | hs11_rel hr => rw [← f.comm_hs11_1, ← f.comm_hs11_1, hm1_1 _ _ hr]
    | s0_rel hr => rw [← f.m2.comm_s0, ← f.m2.comm_s0, hm2_0 _ _ hr]
  have hm2_2 : ∀ a b, Rel2S2 X a b → f.m2.f2 a = f.m2.f2 b := by
    intro a b h; cases h with
    | hs10_rel hr => rw [← f.comm_hs10_2, ← f.comm_hs10_2, hm1_2 _ _ hr]
    | hs11_rel hr => rw [← f.comm_hs11_2, ← f.comm_hs11_2, hm1_2 _ _ hr]
    | s10_rel hr => rw [← f.m2.comm_s10, ← f.m2.comm_s10, hm2_1 _ _ hr]
    | s11_rel hr => rw [← f.m2.comm_s11, ← f.m2.comm_s11, hm2_1 _ _ hr]
  let g : Tuple2Map (preFoldLeft X) Y :=
    { m0 :=
        { f0 := Quot.lift f.m0.f0 hm0_edge
          f1 := Quot.lift (fun x => Y.X0.s0 (f.m0.f0 x)) (fun _ _ h => congrArg Y.X0.s0 (hm0_edge _ _ h))
          f2 := Quot.lift (fun x => Y.X0.s10 (Y.X0.s0 (f.m0.f0 x)))
            (fun _ _ h => congrArg (fun u => Y.X0.s10 (Y.X0.s0 u)) (hm0_edge _ _ h))
          comm_d0 := fun q => by induction q using Quot.ind with | _ x => exact Y.X0.d0_s0 _
          comm_d1 := fun q => by induction q using Quot.ind with | _ x => exact Y.X0.d1_s0 _
          comm_s0 := fun q => by induction q using Quot.ind with | _ x => rfl
          comm_d20 := fun q => by induction q using Quot.ind with | _ x => exact Y.X0.d20_s10 _
          comm_d21 := fun q => by induction q using Quot.ind with | _ x => exact Y.X0.d21_s10 _
          comm_d22 := fun q => by induction q using Quot.ind with | _ x => dsimp [preFoldLeft, constSimp]; rw [Y.X0.d22_s10, Y.X0.d1_s0]
          comm_s10 := fun q => by induction q using Quot.ind with | _ x => rfl
          comm_s11 := fun q => by induction q using Quot.ind with | _ x => exact (isConst_s11_s0_eq hY _).symm }
      m1 :=
        { f0 := Quot.lift f.m1.f0 hm1_0
          f1 := Quot.lift f.m1.f1 hm1_1
          f2 := Quot.lift f.m1.f2 hm1_2
          comm_d0 := fun q => by induction q using Quot.ind with | _ e => exact f.m1.comm_d0 e
          comm_d1 := fun q => by induction q using Quot.ind with | _ e => exact f.m1.comm_d1 e
          comm_s0 := fun q => by induction q using Quot.ind with | _ x => exact f.m1.comm_s0 x
          comm_d20 := fun q => by induction q using Quot.ind with | _ t => exact f.m1.comm_d20 t
          comm_d21 := fun q => by induction q using Quot.ind with | _ t => exact f.m1.comm_d21 t
          comm_d22 := fun q => by induction q using Quot.ind with | _ t => exact f.m1.comm_d22 t
          comm_s10 := fun q => by induction q using Quot.ind with | _ e => exact f.m1.comm_s10 e
          comm_s11 := fun q => by induction q using Quot.ind with | _ e => exact f.m1.comm_s11 e }
      m2 :=
        { f0 := Quot.lift f.m2.f0 hm2_0
          f1 := Quot.lift f.m2.f1 hm2_1
          f2 := Quot.lift f.m2.f2 hm2_2
          comm_d0 := fun q => by induction q using Quot.ind with | _ e => exact f.m2.comm_d0 e
          comm_d1 := fun q => by induction q using Quot.ind with | _ e => exact f.m2.comm_d1 e
          comm_s0 := fun q => by induction q using Quot.ind with | _ x => exact f.m2.comm_s0 x
          comm_d20 := fun q => by induction q using Quot.ind with | _ t => exact f.m2.comm_d20 t
          comm_d21 := fun q => by induction q using Quot.ind with | _ t => exact f.m2.comm_d21 t
          comm_d22 := fun q => by induction q using Quot.ind with | _ t => exact f.m2.comm_d22 t
          comm_s10 := fun q => by induction q using Quot.ind with | _ e => exact f.m2.comm_s10 e
          comm_s11 := fun q => by induction q using Quot.ind with | _ e => exact f.m2.comm_s11 e }
      comm_hd0_0 := fun q => by induction q using Quot.ind with | _ x => exact f.comm_hd0_0 x
      comm_hd0_1 := fun q => by
        induction q using Quot.ind with | _ e =>
        dsimp [preFoldLeft]; rw [f.comm_hd0_1, ← f.m0.comm_d0, hY.1]
      comm_hd0_2 := fun q => by
        induction q using Quot.ind with | _ t =>
        dsimp [preFoldLeft]; rw [f.comm_hd0_2, ← f.m0.comm_d0, ← f.m0.comm_d20, hY.2]
      comm_hd1_0 := fun q => by induction q using Quot.ind with | _ x => exact f.comm_hd1_0 x
      comm_hd1_1 := fun q => by
        induction q using Quot.ind with | _ e =>
        dsimp [preFoldLeft]; rw [f.comm_hd1_1, ← f.m0.comm_d0, hY.1]
      comm_hd1_2 := fun q => by
        induction q using Quot.ind with | _ t =>
        dsimp [preFoldLeft]; rw [f.comm_hd1_2, ← f.m0.comm_d0, ← f.m0.comm_d20, hY.2]
      comm_hs0_0 := fun q => by induction q using Quot.ind with | _ x => exact f.comm_hs0_0 x
      comm_hs0_1 := fun q => by
        induction q using Quot.ind with | _ x =>
        dsimp [preFoldLeft]; rw [← Y.hs0.comm_s0, f.comm_hs0_0, f.m1.comm_s0]
      comm_hs0_2 := fun q => by
        induction q using Quot.ind with | _ x =>
        dsimp [preFoldLeft]; rw [← Y.hs0.comm_s10, ← Y.hs0.comm_s0, f.comm_hs0_0, f.m1.comm_s0, f.m1.comm_s10]
      comm_hd20_0 := fun q => by induction q using Quot.ind with | _ x => exact f.comm_hd20_0 x
      comm_hd20_1 := fun q => by induction q using Quot.ind with | _ e => exact f.comm_hd20_1 e
      comm_hd20_2 := fun q => by induction q using Quot.ind with | _ t => exact f.comm_hd20_2 t
      comm_hd21_0 := fun q => by induction q using Quot.ind with | _ x => exact f.comm_hd21_0 x
      comm_hd21_1 := fun q => by induction q using Quot.ind with | _ e => exact f.comm_hd21_1 e
      comm_hd21_2 := fun q => by induction q using Quot.ind with | _ t => exact f.comm_hd21_2 t
      comm_hd22_0 := fun q => by induction q using Quot.ind with | _ x => exact f.comm_hd22_0 x
      comm_hd22_1 := fun q => by induction q using Quot.ind with | _ e => exact f.comm_hd22_1 e
      comm_hd22_2 := fun q => by induction q using Quot.ind with | _ t => exact f.comm_hd22_2 t
      comm_hs10_0 := fun q => by induction q using Quot.ind with | _ x => exact f.comm_hs10_0 x
      comm_hs10_1 := fun q => by induction q using Quot.ind with | _ e => exact f.comm_hs10_1 e
      comm_hs10_2 := fun q => by induction q using Quot.ind with | _ t => exact f.comm_hs10_2 t
      comm_hs11_0 := fun q => by induction q using Quot.ind with | _ x => exact f.comm_hs11_0 x
      comm_hs11_1 := fun q => by induction q using Quot.ind with | _ e => exact f.comm_hs11_1 e
      comm_hs11_2 := fun q => by induction q using Quot.ind with | _ t => exact f.comm_hs11_2 t }
  refine ⟨g, ?_, ?_⟩
  · apply tuple2Map_ext
    · apply simpMap_ext
      · intro x; rfl
      · intro e; exact (congrArg Y.X0.s0 (f.m0.comm_d0 e).symm).trans (hY.1 (f.m0.f1 e))
      · intro t; exact (congrArg (fun u => Y.X0.s10 (Y.X0.s0 u)) ((f.m0.comm_d0 (X.X0.d20 t)).symm.trans (congrArg Y.X0.d0 (f.m0.comm_d20 t)).symm)).trans (hY.2 (f.m0.f2 t))
    · apply simpMap_ext <;> intro _ <;> rfl
    · apply simpMap_ext <;> intro _ <;> rfl
  · intro g' hg'
    apply tuple2Map_ext
    · apply simpMap_ext
      · intro q; induction q using Quot.ind with | _ x =>
        exact congrArg (fun m : Tuple2Map X Y => m.m0.f0 x) hg'
      · intro q; induction q using Quot.ind with | _ x =>
        have h1 := g'.m0.comm_s0 (Quot.mk (EdgeRel X.X0) x)
        dsimp [preFoldLeft, constSimp] at h1
        exact h1.symm.trans (congrArg Y.X0.s0 (congrArg (fun m : Tuple2Map X Y => m.m0.f0 x) hg'))
      · intro q; induction q using Quot.ind with | _ x =>
        have h1 := (g'.m0.comm_s10 (Quot.mk (EdgeRel X.X0) x)).symm.trans
          (congrArg Y.X0.s10 (g'.m0.comm_s0 (Quot.mk (EdgeRel X.X0) x)).symm)
        dsimp [preFoldLeft, constSimp] at h1
        exact h1.trans (congrArg (fun u => Y.X0.s10 (Y.X0.s0 u)) (congrArg (fun m : Tuple2Map X Y => m.m0.f0 x) hg'))
    · apply simpMap_ext
      · intro q; induction q using Quot.ind with | _ x => exact congrArg (fun m : Tuple2Map X Y => m.m1.f0 x) hg'
      · intro q; induction q using Quot.ind with | _ e => exact congrArg (fun m : Tuple2Map X Y => m.m1.f1 e) hg'
      · intro q; induction q using Quot.ind with | _ t => exact congrArg (fun m : Tuple2Map X Y => m.m1.f2 t) hg'
    · apply simpMap_ext
      · intro q; induction q using Quot.ind with | _ x => exact congrArg (fun m : Tuple2Map X Y => m.m2.f0 x) hg'
      · intro q; induction q using Quot.ind with | _ e => exact congrArg (fun m : Tuple2Map X Y => m.m2.f1 e) hg'
      · intro q; induction q using Quot.ind with | _ t => exact congrArg (fun m : Tuple2Map X Y => m.m2.f2 t) hg'

/-! ## Pillar 3: Obstruction at `counterExX` -/

private lemma counterExX_isTuple2Segal : IsTuple2Segal counterExX := by
  refine ⟨⟨fun a b h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)),
           fun p => ⟨p, rfl⟩⟩,
          ⟨fun a b h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)),
           fun p => ⟨p, rfl⟩⟩,
          ?_,
          ⟨fun a b h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)),
           fun p => ⟨p, rfl⟩⟩,
          ⟨fun a b h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)),
           fun p => ⟨p, rfl⟩⟩,
          ⟨fun a b h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)),
           fun p => ⟨p, rfl⟩⟩⟩
  · -- IsSegalSimp ceX2
    constructor
    · intro a b h
      have h22 := congrArg (fun p => p.1.1) h
      have h20 := congrArg (fun p => p.1.2) h
      exact Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext (congrArg (fun q => q.1.1) h22) (congrArg (fun q => q.1.1) h20)))
        (Subtype.ext (Prod.ext (congrArg (fun q => q.1.2) h22) (congrArg (fun q => q.1.2) h20))))
    · intro ⟨⟨a, b⟩, hab⟩
      have h1 : a.1.1.vtgt = b.1.1.vsrc := congrArg (fun p => p.1.1) hab
      have h2 : a.1.2.vtgt = b.1.2.vsrc := congrArg (fun p => p.1.2) hab
      refine ⟨⟨(⟨(a.1.1, b.1.1), h1⟩, ⟨(a.1.2, b.1.2), h2⟩), Subtype.ext (Prod.ext a.2 b.2)⟩, rfl⟩

private lemma counterExX_not_isFold2 : ¬ IsFold2 counterExX := by
  intro h
  have h1 := h.1 CeVEdge.v12
  cases h1

private def ceHEdgeClass : CeHEdge → Fin 5
  | .id ⟨0, _⟩ => ⟨0, by decide⟩
  | .id ⟨1, _⟩ => ⟨1, by decide⟩
  | .id ⟨2, _⟩ => ⟨1, by decide⟩
  | .id ⟨3, _⟩ => ⟨2, by decide⟩
  | .f01 => ⟨3, by decide⟩
  | .g23 => ⟨4, by decide⟩

private lemma ceHEdgeClass_respects : ∀ a b, Rel1S0 counterExX a b → ceHEdgeClass a = ceHEdgeClass b := by
  intro a b h
  cases h with | edge e =>
  cases e with
  | id i => rfl
  | v12 => rfl

private lemma preFoldLeft_counterExX_not_segal : ¬ IsTuple2Segal (preFoldLeft counterExX) := by
  intro h
  have hmatch : (preFoldLeft counterExX).hd0.f0 (Quot.mk (Rel1S0 counterExX) CeHEdge.f01) =
      (preFoldLeft counterExX).hd1.f0 (Quot.mk (Rel1S0 counterExX) CeHEdge.g23) :=
    Quot.sound ⟨CeVEdge.v12, rfl, rfl⟩
  obtain ⟨t, ht⟩ := h.2.2.2.1.2 ⟨(Quot.mk _ CeHEdge.f01, Quot.mk _ CeHEdge.g23), hmatch⟩
  induction t using Quot.ind with | _ p =>
  have h1 : Quot.mk (Rel1S0 counterExX) p.1.1 = Quot.mk (Rel1S0 counterExX) CeHEdge.f01 :=
    congrArg (fun q => q.1.1) ht
  have h2 : Quot.mk (Rel1S0 counterExX) p.1.2 = Quot.mk (Rel1S0 counterExX) CeHEdge.g23 :=
    congrArg (fun q => q.1.2) ht
  have hc1 : ceHEdgeClass p.1.1 = ⟨3, by decide⟩ :=
    congrArg (Quot.lift ceHEdgeClass ceHEdgeClass_respects) h1
  have hc2 : ceHEdgeClass p.1.2 = ⟨4, by decide⟩ :=
    congrArg (Quot.lift ceHEdgeClass ceHEdgeClass_respects) h2
  have hp1 : p.1.1 = CeHEdge.f01 := by
    cases h : p.1.1 with
    | id i =>
      rw [h] at hc1
      rcases i with ⟨n, hn⟩
      match n, hn with
      | 0, _ => cases hc1
      | 1, _ => cases hc1
      | 2, _ => cases hc1
      | 3, _ => cases hc1
    | f01 => rfl
    | g23 => rw [h] at hc1; cases hc1
  have hp2 : p.1.2 = CeHEdge.g23 := by
    cases h : p.1.2 with
    | id i =>
      rw [h] at hc2
      rcases i with ⟨n, hn⟩
      match n, hn with
      | 0, _ => cases hc2
      | 1, _ => cases hc2
      | 2, _ => cases hc2
      | 3, _ => cases hc2
    | f01 => rw [h] at hc2; cases hc2
    | g23 => rfl
  have hcontra := p.2
  rw [hp1, hp2] at hcontra
  cases hcontra

private lemma preFoldLeft_counterExX_vertDiscrete : IsVertDiscrete (preFoldLeft counterExX) := by
  refine ⟨constSimp_isConst _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro q
    induction q using Quot.ind with | _ e =>
    cases e with
    | hdeg v => exact (Quot.sound (Rel1S1.deg (X := counterExX) v)).symm
    | f01 => rfl
    | g23 => rfl
  · intro q
    induction q using Quot.ind with | _ t =>
    rcases t with ⟨⟨a, b⟩, hab⟩
    cases a with
    | hdeg v1 =>
      cases b with
      | hdeg v2 =>
        have hv : v1.tgt = v2.src := by injection hab
        exact (Quot.sound (Rel1S2.deg (X := counterExX) ⟨(v1, v2), hv⟩)).symm
      | f01 => cases hab
      | g23 => cases hab
    | f01 =>
      cases b with
      | hdeg _ => cases hab
      | f01 => rfl
      | g23 => cases hab
    | g23 =>
      cases b with
      | hdeg _ => cases hab
      | f01 => cases hab
      | g23 => rfl
  · intro q
    induction q using Quot.ind with | _ e =>
    rcases e with ⟨⟨a, b⟩, hab⟩
    cases a with
    | hdeg v1 =>
      cases b with
      | hdeg v2 =>
        have hv : v1 = v2 := hab
        subst hv
        exact (Quot.sound (Rel2S1.hs10_rel (X := counterExX) (Rel1S1.deg (X := counterExX) v1))).symm
      | f01 =>
        cases v1 with
        | id i => rfl
        | v12 => cases hab
      | g23 =>
        cases v1 with
        | id i => rfl
        | v12 => cases hab
    | f01 =>
      cases b with
      | hdeg v2 =>
        cases v2 with
        | id i => rfl
        | v12 => cases hab
      | f01 => cases hab
      | g23 => cases hab
    | g23 =>
      cases b with
      | hdeg v2 =>
        cases v2 with
        | id i => rfl
        | v12 => cases hab
      | f01 => cases hab
      | g23 => cases hab
  · intro q
    induction q using Quot.ind with | _ t =>
    rcases t with ⟨⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩⟩, hab⟩
    have h1 : ceHd0S1 a1 = ceHd1S1 b1 := congrArg (fun p => p.1.1) hab
    have h2 : ceHd0S1 a2 = ceHd1S1 b2 := congrArg (fun p => p.1.2) hab
    cases a1 with
    | hdeg u1 =>
      cases a2 with
      | hdeg u2 =>
        cases b1 with
        | hdeg v1 =>
          cases b2 with
          | hdeg v2 =>
            have hu1 : u1 = v1 := h1
            have hu2 : u2 = v2 := h2
            subst hu1; subst hu2
            have huv : u1.tgt = u2.src := by injection ha
            exact (Quot.sound (Rel2S2.hs10_rel (X := counterExX) (Rel1S2.deg (X := counterExX) ⟨(u1, u2), huv⟩))).symm
          | f01 => cases hb
          | g23 => cases hb
        | f01 =>
          cases b2 with
          | hdeg _ => cases hb
          | f01 =>
            cases u1 with
            | id i1 =>
              cases u2 with
              | id i2 => injection h1 with h1'; subst h1'; injection h2 with h2'; subst h2'; rfl
              | v12 => cases h2
            | v12 => cases h1
          | g23 => cases hb
        | g23 =>
          cases b2 with
          | hdeg _ => cases hb
          | f01 => cases hb
          | g23 =>
            cases u1 with
            | id i1 =>
              cases u2 with
              | id i2 => injection h1 with h1'; subst h1'; injection h2 with h2'; subst h2'; rfl
              | v12 => cases h2
            | v12 => cases h1
      | f01 => cases ha
      | g23 => cases ha
    | f01 =>
      cases a2 with
      | hdeg _ => cases ha
      | f01 =>
        cases b1 with
        | hdeg v1 =>
          cases b2 with
          | hdeg v2 =>
            cases v1 with
            | id i1 =>
              cases v2 with
              | id i2 => injection h1 with h1'; subst h1'; injection h2 with h2'; subst h2'; rfl
              | v12 => cases h2
            | v12 => cases h1
          | f01 => cases hb
          | g23 => cases hb
        | f01 => cases h1
        | g23 => cases h1
      | g23 => cases ha
    | g23 =>
      cases a2 with
      | hdeg _ => cases ha
      | f01 => cases ha
      | g23 =>
        cases b1 with
        | hdeg v1 =>
          cases b2 with
          | hdeg v2 =>
            cases v1 with
            | id i1 =>
              cases v2 with
              | id i2 => injection h1 with h1'; subst h1'; injection h2 with h2'; subst h2'; rfl
              | v12 => cases h2
            | v12 => cases h1
          | f01 => cases hb
          | g23 => cases hb
        | f01 => cases h1
        | g23 => cases h1

private def cePi0Class : Fin 4 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩

private lemma cePi0Class_respects : ∀ a b, EdgeRel ceX0 a b → cePi0Class a = cePi0Class b := by
  rintro a b ⟨e, rfl, rfl⟩
  cases e with
  | id i => rfl
  | v12 => rfl

private lemma preFoldLeft_counterExX_no_0_to_3 :
    ¬ ∃ e : (preFoldLeft counterExX).X1.S0,
        (preFoldLeft counterExX).hd1.f0 e = (preFoldUnit counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4) ∧
        (preFoldLeft counterExX).hd0.f0 e = (preFoldUnit counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4) := by
  rintro ⟨e, h1, h0⟩
  induction e using Quot.ind with | _ x =>
  have hc1 : cePi0Class x.src = ⟨0, by decide⟩ :=
    congrArg (Quot.lift cePi0Class cePi0Class_respects) h1
  have hc0 : cePi0Class x.tgt = ⟨2, by decide⟩ :=
    congrArg (Quot.lift cePi0Class cePi0Class_respects) h0
  cases x with
  | id i =>
    dsimp [CeHEdge.src, CeHEdge.tgt] at hc1 hc0
    rw [hc1] at hc0; cases hc0
  | f01 => cases hc0
  | g23 => cases hc1

/-! ## Pillar 4A: Universal Composite Left Adjoint `L = L_Seg ∘ L^pre` -/

private lemma composite_left_adjoint (Seg : Fold2Segalification) (X : Tuple2Simp) :
    IsFold2Segal (Seg.S (preFoldLeft X)) ∧
    ∀ (Y : Tuple2Simp), IsFold2Segal Y → ∀ f : Tuple2Map X Y,
      ∃ g : Tuple2Map (Seg.S (preFoldLeft X)) Y,
        Tuple2Map.comp g (Tuple2Map.comp (Seg.eta (preFoldLeft X)) (preFoldUnit X)) = f ∧
        ∀ g' : Tuple2Map (Seg.S (preFoldLeft X)) Y,
          Tuple2Map.comp g' (Tuple2Map.comp (Seg.eta (preFoldLeft X)) (preFoldUnit X)) = f → g' = g := by
  refine ⟨Seg.S_foldSegal (preFoldLeft X) (constSimp_isConst _), fun Y hY f => ?_⟩
  obtain ⟨h, hh, huniq⟩ := preFoldLeft_univ X Y hY.2 f
  obtain ⟨g, hg, guniq⟩ := Seg.univ (preFoldLeft X) Y (constSimp_isConst _) hY h
  refine ⟨g, ?_, ?_⟩
  · rw [← tuple2Map_comp_assoc, hg, hh]
  · intro g' hg'
    have h1 : Tuple2Map.comp (Tuple2Map.comp g' (Seg.eta (preFoldLeft X))) (preFoldUnit X) = f := by
      rw [tuple2Map_comp_assoc]; exact hg'
    exact guniq g' (huniq _ h1)

/-! ## Pillar 4B: Explicit Free Path-Category Segalification on Vertically Discrete 2-Fold Sets -/

private def pi0Hd0 (Z : Tuple2Simp) : Pi0 Z.X1 → Pi0 Z.X0 :=
  Quot.lift (fun x => Quot.mk (EdgeRel Z.X0) (Z.hd0.f0 x))
    (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound ⟨Z.hd0.f1 e, Z.hd0.comm_d1 e, Z.hd0.comm_d0 e⟩)

private def pi0Hd1 (Z : Tuple2Simp) : Pi0 Z.X1 → Pi0 Z.X0 :=
  Quot.lift (fun x => Quot.mk (EdgeRel Z.X0) (Z.hd1.f0 x))
    (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound ⟨Z.hd1.f1 e, Z.hd1.comm_d1 e, Z.hd1.comm_d0 e⟩)

private def pi0Hs0 (Z : Tuple2Simp) : Pi0 Z.X0 → Pi0 Z.X1 :=
  Quot.lift (fun x => Quot.mk (EdgeRel Z.X1) (Z.hs0.f0 x))
    (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound ⟨Z.hs0.f1 e, Z.hs0.comm_d1 e, Z.hs0.comm_d0 e⟩)

private def pi0Hd20 (Z : Tuple2Simp) : Pi0 Z.X2 → Pi0 Z.X1 :=
  Quot.lift (fun x => Quot.mk (EdgeRel Z.X1) (Z.hd20.f0 x))
    (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound ⟨Z.hd20.f1 e, Z.hd20.comm_d1 e, Z.hd20.comm_d0 e⟩)

private def pi0Hd21 (Z : Tuple2Simp) : Pi0 Z.X2 → Pi0 Z.X1 :=
  Quot.lift (fun x => Quot.mk (EdgeRel Z.X1) (Z.hd21.f0 x))
    (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound ⟨Z.hd21.f1 e, Z.hd21.comm_d1 e, Z.hd21.comm_d0 e⟩)

private def pi0Hd22 (Z : Tuple2Simp) : Pi0 Z.X2 → Pi0 Z.X1 :=
  Quot.lift (fun x => Quot.mk (EdgeRel Z.X1) (Z.hd22.f0 x))
    (fun _ _ ⟨e, h1, h0⟩ => h1 ▸ h0 ▸ Quot.sound ⟨Z.hd22.f1 e, Z.hd22.comm_d1 e, Z.hd22.comm_d0 e⟩)

private inductive FreeMor (Z : Tuple2Simp) : Pi0 Z.X0 → Pi0 Z.X0 → Type where
  | id (x : Pi0 Z.X0) : FreeMor Z x x
  | edge {x y : Pi0 Z.X0} (e : Pi0 Z.X1) (h1 : pi0Hd1 Z e = x) (h0 : pi0Hd0 Z e = y) : FreeMor Z x y
  | comp {x y z : Pi0 Z.X0} (a : FreeMor Z x y) (b : FreeMor Z y z) : FreeMor Z x z

private inductive FreeMorRel (Z : Tuple2Simp) : ∀ {x y : Pi0 Z.X0}, FreeMor Z x y → FreeMor Z x y → Prop where
  | id_left {x y : Pi0 Z.X0} (a : FreeMor Z x y) : FreeMorRel Z (.comp (.id x) a) a
  | id_right {x y : Pi0 Z.X0} (a : FreeMor Z x y) : FreeMorRel Z (.comp a (.id y)) a
  | hs0_id {x : Pi0 Z.X0} (h1 : pi0Hd1 Z (pi0Hs0 Z x) = x) (h0 : pi0Hd0 Z (pi0Hs0 Z x) = x) :
      FreeMorRel Z (.edge (pi0Hs0 Z x) h1 h0) (.id x)
  | tri {x y z : Pi0 Z.X0} (t : Pi0 Z.X2)
      (h22_1 : pi0Hd1 Z (pi0Hd22 Z t) = x) (h22_0 : pi0Hd0 Z (pi0Hd22 Z t) = y)
      (h20_1 : pi0Hd1 Z (pi0Hd20 Z t) = y) (h20_0 : pi0Hd0 Z (pi0Hd20 Z t) = z)
      (h21_1 : pi0Hd1 Z (pi0Hd21 Z t) = x) (h21_0 : pi0Hd0 Z (pi0Hd21 Z t) = z) :
      FreeMorRel Z (.comp (.edge (pi0Hd22 Z t) h22_1 h22_0) (.edge (pi0Hd20 Z t) h20_1 h20_0))
        (.edge (pi0Hd21 Z t) h21_1 h21_0)
  | comp_left {x y z : Pi0 Z.X0} {a1 a2 : FreeMor Z x y} (b : FreeMor Z y z) :
      FreeMorRel Z a1 a2 → FreeMorRel Z (.comp a1 b) (.comp a2 b)
  | comp_right {x y z : Pi0 Z.X0} (a : FreeMor Z x y) {b1 b2 : FreeMor Z y z} :
      FreeMorRel Z b1 b2 → FreeMorRel Z (.comp a b1) (.comp a b2)

private abbrev CatHom (Z : Tuple2Simp) (x y : Pi0 Z.X0) : Type :=
  Quot (@FreeMorRel Z x y)

private def catComp {Z : Tuple2Simp} {x y z : Pi0 Z.X0} :
    CatHom Z x y → CatHom Z y z → CatHom Z x z :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk _ (.comp a b))
      (fun _ _ hb => Quot.sound (FreeMorRel.comp_right a hb)))
    (fun _ _ ha => by
      funext b
      induction b using Quot.ind with | _ b =>
      exact Quot.sound (FreeMorRel.comp_left b ha))

private abbrev CatMor (Z : Tuple2Simp) : Type :=
  Σ x : Pi0 Z.X0, Σ y : Pi0 Z.X0, CatHom Z x y

private abbrev CatPair (Z : Tuple2Simp) : Type :=
  { p : CatMor Z × CatMor Z // p.1.2.1 = p.2.1 }

private def catPairComp {Z : Tuple2Simp} (p : CatPair Z) : CatMor Z :=
  match p with
  | ⟨(⟨x, y, f⟩, ⟨y', z, g⟩), h⟩ => by
    cases h
    exact ⟨x, z, catComp f g⟩

private def freeCatSegal (Z : Tuple2Simp) : Tuple2Simp where
  X0 := constSimp (Pi0 Z.X0)
  X1 := constSimp (CatMor Z)
  X2 := constSimp (CatPair Z)
  hd0 :=
    { f0 := fun m => m.2.1
      f1 := fun m => m.2.1
      f2 := fun m => m.2.1
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hd1 :=
    { f0 := fun m => m.1
      f1 := fun m => m.1
      f2 := fun m => m.1
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hs0 :=
    { f0 := fun x => ⟨x, x, Quot.mk _ (.id x)⟩
      f1 := fun x => ⟨x, x, Quot.mk _ (.id x)⟩
      f2 := fun x => ⟨x, x, Quot.mk _ (.id x)⟩
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hd20 :=
    { f0 := fun p => p.1.2
      f1 := fun p => p.1.2
      f2 := fun p => p.1.2
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hd21 :=
    { f0 := catPairComp
      f1 := catPairComp
      f2 := catPairComp
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hd22 :=
    { f0 := fun p => p.1.1
      f1 := fun p => p.1.1
      f2 := fun p => p.1.1
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hs10 :=
    { f0 := fun m => ⟨(⟨m.1, m.1, Quot.mk _ (.id m.1)⟩, m), rfl⟩
      f1 := fun m => ⟨(⟨m.1, m.1, Quot.mk _ (.id m.1)⟩, m), rfl⟩
      f2 := fun m => ⟨(⟨m.1, m.1, Quot.mk _ (.id m.1)⟩, m), rfl⟩
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hs11 :=
    { f0 := fun m => ⟨(m, ⟨m.2.1, m.2.1, Quot.mk _ (.id m.2.1)⟩), rfl⟩
      f1 := fun m => ⟨(m, ⟨m.2.1, m.2.1, Quot.mk _ (.id m.2.1)⟩), rfl⟩
      f2 := fun m => ⟨(m, ⟨m.2.1, m.2.1, Quot.mk _ (.id m.2.1)⟩), rfl⟩
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hd0_hs0_0 _ := rfl
  hd0_hs0_1 _ := rfl
  hd0_hs0_2 _ := rfl
  hd1_hs0_0 _ := rfl
  hd1_hs0_1 _ := rfl
  hd1_hs0_2 _ := rfl
  hd0_hd22_0 p := p.2
  hd0_hd22_1 p := p.2
  hd0_hd22_2 p := p.2
  hd1_hd21_0 p := by rcases p with ⟨⟨⟨x, y, f⟩, ⟨y', z, g⟩⟩, h⟩; cases h; rfl
  hd1_hd21_1 p := by rcases p with ⟨⟨⟨x, y, f⟩, ⟨y', z, g⟩⟩, h⟩; cases h; rfl
  hd1_hd21_2 p := by rcases p with ⟨⟨⟨x, y, f⟩, ⟨y', z, g⟩⟩, h⟩; cases h; rfl
  hd0_hd21_0 p := by rcases p with ⟨⟨⟨x, y, f⟩, ⟨y', z, g⟩⟩, h⟩; cases h; rfl
  hd0_hd21_1 p := by rcases p with ⟨⟨⟨x, y, f⟩, ⟨y', z, g⟩⟩, h⟩; cases h; rfl
  hd0_hd21_2 p := by rcases p with ⟨⟨⟨x, y, f⟩, ⟨y', z, g⟩⟩, h⟩; cases h; rfl
  hd20_hs10_0 _ := rfl
  hd20_hs10_1 _ := rfl
  hd20_hs10_2 _ := rfl
  hd21_hs10_0 m := by
    rcases m with ⟨x, y, f⟩
    induction f using Quot.ind with | _ a =>
    exact congrArg (fun q => (⟨x, y, q⟩ : CatMor Z)) (Quot.sound (FreeMorRel.id_left a))
  hd21_hs10_1 m := by
    rcases m with ⟨x, y, f⟩
    induction f using Quot.ind with | _ a =>
    exact congrArg (fun q => (⟨x, y, q⟩ : CatMor Z)) (Quot.sound (FreeMorRel.id_left a))
  hd21_hs10_2 m := by
    rcases m with ⟨x, y, f⟩
    induction f using Quot.ind with | _ a =>
    exact congrArg (fun q => (⟨x, y, q⟩ : CatMor Z)) (Quot.sound (FreeMorRel.id_left a))
  hd22_hs10_0 _ := rfl
  hd22_hs10_1 _ := rfl
  hd22_hs10_2 _ := rfl
  hd20_hs11_0 _ := rfl
  hd20_hs11_1 _ := rfl
  hd20_hs11_2 _ := rfl
  hd21_hs11_0 m := by
    rcases m with ⟨x, y, f⟩
    induction f using Quot.ind with | _ a =>
    exact congrArg (fun q => (⟨x, y, q⟩ : CatMor Z)) (Quot.sound (FreeMorRel.id_right a))
  hd21_hs11_1 m := by
    rcases m with ⟨x, y, f⟩
    induction f using Quot.ind with | _ a =>
    exact congrArg (fun q => (⟨x, y, q⟩ : CatMor Z)) (Quot.sound (FreeMorRel.id_right a))
  hd21_hs11_2 m := by
    rcases m with ⟨x, y, f⟩
    induction f using Quot.ind with | _ a =>
    exact congrArg (fun q => (⟨x, y, q⟩ : CatMor Z)) (Quot.sound (FreeMorRel.id_right a))
  hd22_hs11_0 _ := rfl
  hd22_hs11_1 _ := rfl
  hd22_hs11_2 _ := rfl

private lemma freeCatSegal_isFold2Segal (Z : Tuple2Simp) :
    IsFold2Segal (freeCatSegal Z) ∧ IsVertDiscrete (freeCatSegal Z) := by
  refine ⟨⟨⟨constSimp_isSegal _, constSimp_isSegal _, constSimp_isSegal _,
    ⟨fun a b h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)), fun p => ⟨p, rfl⟩⟩,
    ⟨fun a b h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)), fun p => ⟨p, rfl⟩⟩,
    ⟨fun a b h => Subtype.ext (Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.1.2) h)), fun p => ⟨p, rfl⟩⟩⟩,
    constSimp_isConst _⟩,
    ⟨constSimp_isConst _, constSimp_isConst _, constSimp_isConst _⟩⟩

private def pi0ToMor (Z : Tuple2Simp) (e : Pi0 Z.X1) : CatMor Z :=
  ⟨pi0Hd1 Z e, pi0Hd0 Z e, Quot.mk _ (.edge e rfl rfl)⟩

private def pi0ToPair (Z : Tuple2Simp) (t : Pi0 Z.X2) : CatPair Z :=
  ⟨(pi0ToMor Z (pi0Hd22 Z t), pi0ToMor Z (pi0Hd20 Z t)), by
    induction t using Quot.ind with | _ t =>
    exact congrArg (Quot.mk _) (Z.hd0_hd22_0 t)⟩

private def constMap {A : SimpSet} {T : Type} (f : Pi0 A → T) : SimpMap A (constSimp T) where
  f0 x := f (Quot.mk (EdgeRel A) x)
  f1 e := f (Quot.mk (EdgeRel A) (A.d0 e))
  f2 t := f (Quot.mk (EdgeRel A) (A.d0 (A.d20 t)))
  comm_d0 _ := rfl
  comm_d1 e := congrArg f (Quot.sound ⟨e, rfl, rfl⟩).symm
  comm_s0 x := congrArg (fun u => f (Quot.mk _ u)) (A.d0_s0 x).symm
  comm_d20 _ := rfl
  comm_d21 t := congrArg (fun u => f (Quot.mk _ u)) (A.d0_d21_eq_d0_d20 t).symm
  comm_d22 t := congrArg f (Quot.sound ⟨A.d20 t, (A.d0_d22_eq_d1_d20 t).symm, rfl⟩).symm
  comm_s10 e := congrArg (fun u => f (Quot.mk _ (A.d0 u))) (A.d20_s10 e).symm
  comm_s11 e := by dsimp [constSimp]; rw [A.d20_s11, A.d0_s0]

private lemma pi0Hd0_hs0 (Z : Tuple2Simp) (x : Pi0 Z.X0) : pi0Hd0 Z (pi0Hs0 Z x) = x := by
  induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (Z.hd0_hs0_0 x)

private lemma pi0Hd1_hs0 (Z : Tuple2Simp) (x : Pi0 Z.X0) : pi0Hd1 Z (pi0Hs0 Z x) = x := by
  induction x using Quot.ind with | _ x => exact congrArg (Quot.mk _) (Z.hd1_hs0_0 x)

private lemma catMor_edge_eq {Z : Tuple2Simp} {x y : Pi0 Z.X0} (e : Pi0 Z.X1)
    (h1 : pi0Hd1 Z e = x) (h0 : pi0Hd0 Z e = y) :
    (⟨x, y, Quot.mk _ (.edge e h1 h0)⟩ : CatMor Z) = pi0ToMor Z e := by
  cases h1; cases h0; rfl

private lemma catPairComp_edge_aux {Z : Tuple2Simp} {x y1 y2 z : Pi0 Z.X0}
    (e1 e2 : Pi0 Z.X1) (h1 : pi0Hd1 Z e1 = x) (h2 : pi0Hd0 Z e1 = y1)
    (h3 : pi0Hd1 Z e2 = y2) (h4 : pi0Hd0 Z e2 = z) (hy : y1 = y2) :
    catPairComp ⟨(⟨x, y1, Quot.mk _ (.edge e1 h1 h2)⟩, ⟨y2, z, Quot.mk _ (.edge e2 h3 h4)⟩), hy⟩ =
    ⟨x, z, Quot.mk _ (.comp (.edge e1 h1 h2) (.edge e2 (h3.trans hy.symm) h4))⟩ := by
  cases hy; rfl

private lemma pi0ToMor_hs0 (Z : Tuple2Simp) (x : Pi0 Z.X0) :
    (⟨x, x, Quot.mk _ (.id x)⟩ : CatMor Z) = pi0ToMor Z (pi0Hs0 Z x) :=
  (congrArg (fun q => (⟨x, x, q⟩ : CatMor Z)) (Quot.sound (FreeMorRel.hs0_id (pi0Hd1_hs0 Z x) (pi0Hd0_hs0 Z x))).symm).trans
    (catMor_edge_eq (pi0Hs0 Z x) (pi0Hd1_hs0 Z x) (pi0Hd0_hs0 Z x))

private lemma pi0ToMor_hd21 (Z : Tuple2Simp) (t : Pi0 Z.X2) :
    catPairComp (pi0ToPair Z t) = pi0ToMor Z (pi0Hd21 Z t) := by
  have h22_0 : pi0Hd0 Z (pi0Hd22 Z t) = pi0Hd1 Z (pi0Hd20 Z t) := by
    induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (Z.hd0_hd22_0 t)
  have h21_1 : pi0Hd1 Z (pi0Hd21 Z t) = pi0Hd1 Z (pi0Hd22 Z t) := by
    induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (Z.hd1_hd21_0 t)
  have h21_0 : pi0Hd0 Z (pi0Hd21 Z t) = pi0Hd0 Z (pi0Hd20 Z t) := by
    induction t using Quot.ind with | _ t => exact congrArg (Quot.mk _) (Z.hd0_hd21_0 t)
  exact (catPairComp_edge_aux (pi0Hd22 Z t) (pi0Hd20 Z t) rfl rfl rfl rfl h22_0).trans
    ((congrArg (fun q => (⟨_, _, q⟩ : CatMor Z)) (Quot.sound (FreeMorRel.tri t rfl rfl h22_0.symm rfl h21_1 h21_0))).trans
      (catMor_edge_eq (pi0Hd21 Z t) h21_1 h21_0))

private def freeCatUnit (Z : Tuple2Simp) : Tuple2Map Z (freeCatSegal Z) where
  m0 := pi0SimpMap Z.X0
  m1 := constMap (pi0ToMor Z)
  m2 := constMap (pi0ToPair Z)
  comm_hd0_0 _ := rfl
  comm_hd0_1 e := congrArg (Quot.mk _) (Z.hd0.comm_d0 e).symm
  comm_hd0_2 t := congrArg (Quot.mk _) (by rw [Z.hd0.comm_d20, Z.hd0.comm_d0])
  comm_hd1_0 _ := rfl
  comm_hd1_1 e := congrArg (Quot.mk _) (Z.hd1.comm_d0 e).symm
  comm_hd1_2 t := congrArg (Quot.mk _) (by rw [Z.hd1.comm_d20, Z.hd1.comm_d0])
  comm_hs0_0 x := pi0ToMor_hs0 Z (Quot.mk _ x)
  comm_hs0_1 e := (pi0ToMor_hs0 Z (Quot.mk _ (Z.X0.d0 e))).trans (congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (Z.hs0.comm_d0 e).symm)
  comm_hs0_2 t := (pi0ToMor_hs0 Z (Quot.mk _ (Z.X0.d0 (Z.X0.d20 t)))).trans
    (congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (by rw [Z.hs0.comm_d20, Z.hs0.comm_d0]))
  comm_hd20_0 _ := rfl
  comm_hd20_1 e := congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (Z.hd20.comm_d0 e).symm
  comm_hd20_2 t := congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (by rw [Z.hd20.comm_d20, Z.hd20.comm_d0])
  comm_hd21_0 x := pi0ToMor_hd21 Z (Quot.mk _ x)
  comm_hd21_1 e := (pi0ToMor_hd21 Z (Quot.mk _ (Z.X2.d0 e))).trans (congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (Z.hd21.comm_d0 e).symm)
  comm_hd21_2 t := (pi0ToMor_hd21 Z (Quot.mk _ (Z.X2.d0 (Z.X2.d20 t)))).trans
    (congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (by rw [Z.hd21.comm_d20, Z.hd21.comm_d0]))
  comm_hd22_0 _ := rfl
  comm_hd22_1 e := congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (Z.hd22.comm_d0 e).symm
  comm_hd22_2 t := congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (by rw [Z.hd22.comm_d20, Z.hd22.comm_d0])
  comm_hs10_0 x := Subtype.ext (Prod.ext
    ((pi0ToMor_hs0 Z _).trans (congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (Z.hd22_hs10_0 x).symm))
    (congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (Z.hd20_hs10_0 x).symm))
  comm_hs10_1 e := Subtype.ext (Prod.ext
    ((pi0ToMor_hs0 Z _).trans (congrArg (fun u => pi0ToMor Z (Quot.mk _ u))
      ((Z.hd22_hs10_0 (Z.X1.d0 e)).symm.trans (congrArg Z.hd22.f0 (Z.hs10.comm_d0 e).symm))))
    (congrArg (fun u => pi0ToMor Z (Quot.mk _ u))
      ((Z.hd20_hs10_0 (Z.X1.d0 e)).symm.trans (congrArg Z.hd20.f0 (Z.hs10.comm_d0 e).symm))))
  comm_hs10_2 t := Subtype.ext (Prod.ext
    ((pi0ToMor_hs0 Z _).trans (congrArg (fun u => pi0ToMor Z (Quot.mk _ u))
      ((Z.hd22_hs10_0 _).symm.trans (congrArg Z.hd22.f0 ((Z.hs10.comm_d0 _).symm.trans (congrArg Z.X2.d0 (Z.hs10.comm_d20 t).symm))))))
    (congrArg (fun u => pi0ToMor Z (Quot.mk _ u))
      ((Z.hd20_hs10_0 _).symm.trans (congrArg Z.hd20.f0 ((Z.hs10.comm_d0 _).symm.trans (congrArg Z.X2.d0 (Z.hs10.comm_d20 t).symm))))))
  comm_hs11_0 x := Subtype.ext (Prod.ext
    (congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (Z.hd22_hs11_0 x).symm)
    ((pi0ToMor_hs0 Z _).trans (congrArg (fun u => pi0ToMor Z (Quot.mk _ u)) (Z.hd20_hs11_0 x).symm)))
  comm_hs11_1 e := Subtype.ext (Prod.ext
    (congrArg (fun u => pi0ToMor Z (Quot.mk _ u))
      ((Z.hd22_hs11_0 (Z.X1.d0 e)).symm.trans (congrArg Z.hd22.f0 (Z.hs11.comm_d0 e).symm)))
    ((pi0ToMor_hs0 Z _).trans (congrArg (fun u => pi0ToMor Z (Quot.mk _ u))
      ((Z.hd20_hs11_0 (Z.X1.d0 e)).symm.trans (congrArg Z.hd20.f0 (Z.hs11.comm_d0 e).symm)))))
  comm_hs11_2 t := Subtype.ext (Prod.ext
    (congrArg (fun u => pi0ToMor Z (Quot.mk _ u))
      ((Z.hd22_hs11_0 _).symm.trans (congrArg Z.hd22.f0 ((Z.hs11.comm_d0 _).symm.trans (congrArg Z.X2.d0 (Z.hs11.comm_d20 t).symm)))))
    ((pi0ToMor_hs0 Z _).trans (congrArg (fun u => pi0ToMor Z (Quot.mk _ u))
      ((Z.hd20_hs11_0 _).symm.trans (congrArg Z.hd20.f0 ((Z.hs11.comm_d0 _).symm.trans (congrArg Z.X2.d0 (Z.hs11.comm_d20 t).symm)))))))

private noncomputable def segalComp0 {Y : Tuple2Simp} (hY : IsTuple2Segal Y)
    (a b : Y.X1.S0) (h : Y.hd0.f0 a = Y.hd1.f0 b) : Y.X1.S0 :=
  Y.hd21.f0 (Classical.choose (hY.2.2.2.1.2 ⟨(a, b), h⟩))

private lemma segalComp0_eq_hd21 {Y : Tuple2Simp} (hY : IsTuple2Segal Y) (t : Y.X2.S0) :
    segalComp0 hY (Y.hd22.f0 t) (Y.hd20.f0 t) (Y.hd0_hd22_0 t) = Y.hd21.f0 t := by
  dsimp [segalComp0]
  have huniq : Classical.choose (hY.2.2.2.1.2 ⟨(Y.hd22.f0 t, Y.hd20.f0 t), Y.hd0_hd22_0 t⟩) = t :=
    hY.2.2.2.1.1 _ _ (Classical.choose_spec (hY.2.2.2.1.2 ⟨(Y.hd22.f0 t, Y.hd20.f0 t), Y.hd0_hd22_0 t⟩))
  rw [huniq]

private lemma segalComp0_hd1 {Y : Tuple2Simp} (hY : IsTuple2Segal Y)
    (a b : Y.X1.S0) (h : Y.hd0.f0 a = Y.hd1.f0 b) :
    Y.hd1.f0 (segalComp0 hY a b h) = Y.hd1.f0 a := by
  dsimp [segalComp0]
  rw [Y.hd1_hd21_0]
  exact congrArg (fun p => Y.hd1.f0 p.1.1) (Classical.choose_spec (hY.2.2.2.1.2 ⟨(a, b), h⟩))

private lemma segalComp0_hd0 {Y : Tuple2Simp} (hY : IsTuple2Segal Y)
    (a b : Y.X1.S0) (h : Y.hd0.f0 a = Y.hd1.f0 b) :
    Y.hd0.f0 (segalComp0 hY a b h) = Y.hd0.f0 b := by
  dsimp [segalComp0]
  rw [Y.hd0_hd21_0]
  exact congrArg (fun p => Y.hd0.f0 p.1.2) (Classical.choose_spec (hY.2.2.2.1.2 ⟨(a, b), h⟩))

private lemma segalComp0_congr {Y : Tuple2Simp} (hY : IsTuple2Segal Y)
    {a1 a2 b1 b2 : Y.X1.S0} (ha : a1 = a2) (hb : b1 = b2)
    (h1 : Y.hd0.f0 a1 = Y.hd1.f0 b1) (h2 : Y.hd0.f0 a2 = Y.hd1.f0 b2) :
    segalComp0 hY a1 b1 h1 = segalComp0 hY a2 b2 h2 := by
  cases ha; cases hb; rfl

private lemma segalComp0_id_left {Y : Tuple2Simp} (hY : IsTuple2Segal Y) (a : Y.X1.S0) :
    segalComp0 hY (Y.hs0.f0 (Y.hd1.f0 a)) a (Y.hd0_hs0_0 _) = a :=
  (segalComp0_congr hY (Y.hd22_hs10_0 a).symm (Y.hd20_hs10_0 a).symm _ _).trans
    ((segalComp0_eq_hd21 hY (Y.hs10.f0 a)).trans (Y.hd21_hs10_0 a))

private lemma segalComp0_id_right {Y : Tuple2Simp} (hY : IsTuple2Segal Y) (a : Y.X1.S0) :
    segalComp0 hY a (Y.hs0.f0 (Y.hd0.f0 a)) (Y.hd1_hs0_0 _).symm = a :=
  (segalComp0_congr hY (Y.hd22_hs11_0 a).symm (Y.hd20_hs11_0 a).symm _ _).trans
    ((segalComp0_eq_hd21 hY (Y.hs11.f0 a)).trans (Y.hd21_hs11_0 a))

private def constToSimpMap {T : Type} {B : SimpSet} (hB : IsConstSimp B) (f : T → B.S0) :
    SimpMap (constSimp T) B where
  f0 := f
  f1 x := B.s0 (f x)
  f2 x := B.s10 (B.s0 (f x))
  comm_d0 x := B.d0_s0 (f x)
  comm_d1 x := B.d1_s0 (f x)
  comm_s0 _ := rfl
  comm_d20 x := B.d20_s10 (B.s0 (f x))
  comm_d21 x := B.d21_s10 (B.s0 (f x))
  comm_d22 x := (B.d22_s10 (B.s0 (f x))).trans (congrArg B.s0 (B.d1_s0 (f x)))
  comm_s10 _ := rfl
  comm_s11 x := (isConst_s11_s0_eq hB (f x)).symm

private noncomputable def evalFreeMor {Z Y : Tuple2Simp} (hY : IsTuple2Segal Y)
    (g0 : Pi0 Z.X0 → Y.X0.S0) (g1e : Pi0 Z.X1 → Y.X1.S0)
    (hg1e_d1 : ∀ e, Y.hd1.f0 (g1e e) = g0 (pi0Hd1 Z e))
    (hg1e_d0 : ∀ e, Y.hd0.f0 (g1e e) = g0 (pi0Hd0 Z e))
    {x y : Pi0 Z.X0} : FreeMor Z x y → { u : Y.X1.S0 // Y.hd1.f0 u = g0 x ∧ Y.hd0.f0 u = g0 y }
  | .id x => ⟨Y.hs0.f0 (g0 x), Y.hd1_hs0_0 _, Y.hd0_hs0_0 _⟩
  | .edge e h1 h0 => ⟨g1e e, (hg1e_d1 e).trans (congrArg g0 h1), (hg1e_d0 e).trans (congrArg g0 h0)⟩
  | .comp a b =>
    let ra := evalFreeMor hY g0 g1e hg1e_d1 hg1e_d0 a
    let rb := evalFreeMor hY g0 g1e hg1e_d1 hg1e_d0 b
    have hm : Y.hd0.f0 ra.1 = Y.hd1.f0 rb.1 := ra.2.2.trans rb.2.1.symm
    ⟨segalComp0 hY ra.1 rb.1 hm,
      (segalComp0_hd1 hY _ _ hm).trans ra.2.1,
      (segalComp0_hd0 hY _ _ hm).trans rb.2.2⟩

private lemma freeCatSegal_univ (Z Y : Tuple2Simp) (_hZ : IsVertDiscrete Z)
    (hY : IsFold2Segal Y) (hYv : IsVertDiscrete Y) (f : Tuple2Map Z Y) :
    ∃ g : Tuple2Map (freeCatSegal Z) Y,
      Tuple2Map.comp g (freeCatUnit Z) = f ∧
      ∀ g' : Tuple2Map (freeCatSegal Z) Y, Tuple2Map.comp g' (freeCatUnit Z) = f → g' = g := by
  have hf0_edge : ∀ a b, EdgeRel Z.X0 a b → f.m0.f0 a = f.m0.f0 b := by
    rintro a b ⟨e, rfl, rfl⟩; rw [← f.m0.comm_d1, ← f.m0.comm_d0, isConst_d1_eq_d0 hYv.1]
  have hf1_edge : ∀ a b, EdgeRel Z.X1 a b → f.m1.f0 a = f.m1.f0 b := by
    rintro a b ⟨e, rfl, rfl⟩; rw [← f.m1.comm_d1, ← f.m1.comm_d0, isConst_d1_eq_d0 hYv.2.1]
  have hf2_edge : ∀ a b, EdgeRel Z.X2 a b → f.m2.f0 a = f.m2.f0 b := by
    rintro a b ⟨e, rfl, rfl⟩; rw [← f.m2.comm_d1, ← f.m2.comm_d0, isConst_d1_eq_d0 hYv.2.2]
  let g0 : Pi0 Z.X0 → Y.X0.S0 := Quot.lift f.m0.f0 hf0_edge
  let g1e : Pi0 Z.X1 → Y.X1.S0 := Quot.lift f.m1.f0 hf1_edge
  let g2t : Pi0 Z.X2 → Y.X2.S0 := Quot.lift f.m2.f0 hf2_edge
  have hg1e_d1 : ∀ e, Y.hd1.f0 (g1e e) = g0 (pi0Hd1 Z e) := fun e => by
    induction e using Quot.ind with | _ e => exact f.comm_hd1_0 e
  have hg1e_d0 : ∀ e, Y.hd0.f0 (g1e e) = g0 (pi0Hd0 Z e) := fun e => by
    induction e using Quot.ind with | _ e => exact f.comm_hd0_0 e
  have hg1e_s0 : ∀ x, g1e (pi0Hs0 Z x) = Y.hs0.f0 (g0 x) := fun x => by
    induction x using Quot.ind with | _ x => exact (f.comm_hs0_0 x).symm
  have hg2t_20 : ∀ t, Y.hd20.f0 (g2t t) = g1e (pi0Hd20 Z t) := fun t => by
    induction t using Quot.ind with | _ t => exact f.comm_hd20_0 t
  have hg2t_21 : ∀ t, Y.hd21.f0 (g2t t) = g1e (pi0Hd21 Z t) := fun t => by
    induction t using Quot.ind with | _ t => exact f.comm_hd21_0 t
  have hg2t_22 : ∀ t, Y.hd22.f0 (g2t t) = g1e (pi0Hd22 Z t) := fun t => by
    induction t using Quot.ind with | _ t => exact f.comm_hd22_0 t
  have heval_rel : ∀ {x y : Pi0 Z.X0} (a b : FreeMor Z x y), FreeMorRel Z a b →
      (evalFreeMor hY.1 g0 g1e hg1e_d1 hg1e_d0 a).1 = (evalFreeMor hY.1 g0 g1e hg1e_d1 hg1e_d0 b).1 := by
    intro x y a b hrel
    induction hrel with
    | id_left a =>
      dsimp [evalFreeMor]
      exact (segalComp0_congr hY.1 (congrArg Y.hs0.f0 (evalFreeMor hY.1 g0 g1e hg1e_d1 hg1e_d0 a).2.1.symm) rfl _ _).trans
        (segalComp0_id_left hY.1 _)
    | id_right a =>
      dsimp [evalFreeMor]
      exact (segalComp0_congr hY.1 rfl (congrArg Y.hs0.f0 (evalFreeMor hY.1 g0 g1e hg1e_d1 hg1e_d0 a).2.2.symm) _ _).trans
        (segalComp0_id_right hY.1 _)
    | hs0_id h1 h0 =>
      dsimp [evalFreeMor]; exact hg1e_s0 _
    | tri t h22_1 h22_0 h20_1 h20_0 h21_1 h21_0 =>
      dsimp [evalFreeMor]
      exact (segalComp0_congr hY.1 (hg2t_22 t).symm (hg2t_20 t).symm _ _).trans
        ((segalComp0_eq_hd21 hY.1 (g2t t)).trans (hg2t_21 t))
    | comp_left b _ ih =>
      dsimp [evalFreeMor]
      exact segalComp0_congr hY.1 ih rfl _ _
    | comp_right a _ ih =>
      dsimp [evalFreeMor]
      exact segalComp0_congr hY.1 rfl ih _ _
  let g1 : CatMor Z → Y.X1.S0 := fun ⟨_, _, q⟩ => Quot.lift (fun a => (evalFreeMor hY.1 g0 g1e hg1e_d1 hg1e_d0 a).1) heval_rel q
  have hg1_d1 : ∀ m : CatMor Z, Y.hd1.f0 (g1 m) = g0 m.1 := by
    rintro ⟨x, y, q⟩; induction q using Quot.ind with | _ a => exact (evalFreeMor hY.1 g0 g1e hg1e_d1 hg1e_d0 a).2.1
  have hg1_d0 : ∀ m : CatMor Z, Y.hd0.f0 (g1 m) = g0 m.2.1 := by
    rintro ⟨x, y, q⟩; induction q using Quot.ind with | _ a => exact (evalFreeMor hY.1 g0 g1e hg1e_d1 hg1e_d0 a).2.2
  let g2 : CatPair Z → Y.X2.S0 := fun p =>
    Classical.choose (hY.1.2.2.2.1.2 ⟨(g1 p.1.1, g1 p.1.2), (hg1_d0 p.1.1).trans ((congrArg g0 p.2).trans (hg1_d1 p.1.2).symm)⟩)
  have hg2_22 : ∀ p : CatPair Z, Y.hd22.f0 (g2 p) = g1 p.1.1 := fun p =>
    congrArg (fun q => q.1.1) (Classical.choose_spec (hY.1.2.2.2.1.2 ⟨(g1 p.1.1, g1 p.1.2), _⟩))
  have hg2_20 : ∀ p : CatPair Z, Y.hd20.f0 (g2 p) = g1 p.1.2 := fun p =>
    congrArg (fun q => q.1.2) (Classical.choose_spec (hY.1.2.2.2.1.2 ⟨(g1 p.1.1, g1 p.1.2), _⟩))
  have hg2_21 : ∀ p : CatPair Z, Y.hd21.f0 (g2 p) = g1 (catPairComp p) := by
    rintro ⟨⟨⟨x, y, f1⟩, ⟨y', z, f2⟩⟩, h⟩
    cases h
    induction f1 using Quot.ind with | _ a =>
    induction f2 using Quot.ind with | _ b =>
    exact segalComp0_congr hY.1 rfl rfl _ _
  let g : Tuple2Map (freeCatSegal Z) Y :=
    { m0 := constToSimpMap hYv.1 g0
      m1 := constToSimpMap hYv.2.1 g1
      m2 := constToSimpMap hYv.2.2 g2
      comm_hd0_0 := hg1_d0
      comm_hd0_1 := fun m => (Y.hd0.comm_s0 (g1 m)).symm.trans (congrArg Y.X0.s0 (hg1_d0 m))
      comm_hd0_2 := fun m => (Y.hd0.comm_s10 _).symm.trans ((congrArg Y.X0.s10 (Y.hd0.comm_s0 _).symm).trans (congrArg (fun u => Y.X0.s10 (Y.X0.s0 u)) (hg1_d0 m)))
      comm_hd1_0 := hg1_d1
      comm_hd1_1 := fun m => (Y.hd1.comm_s0 (g1 m)).symm.trans (congrArg Y.X0.s0 (hg1_d1 m))
      comm_hd1_2 := fun m => (Y.hd1.comm_s10 _).symm.trans ((congrArg Y.X0.s10 (Y.hd1.comm_s0 _).symm).trans (congrArg (fun u => Y.X0.s10 (Y.X0.s0 u)) (hg1_d1 m)))
      comm_hs0_0 := fun _ => rfl
      comm_hs0_1 := fun x => (Y.hs0.comm_s0 (g0 x)).symm
      comm_hs0_2 := fun x => (Y.hs0.comm_s10 _).symm.trans (congrArg Y.X1.s10 (Y.hs0.comm_s0 (g0 x)).symm)
      comm_hd20_0 := hg2_20
      comm_hd20_1 := fun p => (Y.hd20.comm_s0 (g2 p)).symm.trans (congrArg Y.X1.s0 (hg2_20 p))
      comm_hd20_2 := fun p => (Y.hd20.comm_s10 _).symm.trans ((congrArg Y.X1.s10 (Y.hd20.comm_s0 _).symm).trans (congrArg (fun u => Y.X1.s10 (Y.X1.s0 u)) (hg2_20 p)))
      comm_hd21_0 := hg2_21
      comm_hd21_1 := fun p => (Y.hd21.comm_s0 (g2 p)).symm.trans (congrArg Y.X1.s0 (hg2_21 p))
      comm_hd21_2 := fun p => (Y.hd21.comm_s10 _).symm.trans ((congrArg Y.X1.s10 (Y.hd21.comm_s0 _).symm).trans (congrArg (fun u => Y.X1.s10 (Y.X1.s0 u)) (hg2_21 p)))
      comm_hd22_0 := hg2_22
      comm_hd22_1 := fun p => (Y.hd22.comm_s0 (g2 p)).symm.trans (congrArg Y.X1.s0 (hg2_22 p))
      comm_hd22_2 := fun p => (Y.hd22.comm_s10 _).symm.trans ((congrArg Y.X1.s10 (Y.hd22.comm_s0 _).symm).trans (congrArg (fun u => Y.X1.s10 (Y.X1.s0 u)) (hg2_22 p)))
      comm_hs10_0 := fun m => hY.1.2.2.2.1.1 _ _ (Subtype.ext (Prod.ext
        ((Y.hd22_hs10_0 (g1 m)).trans ((congrArg Y.hs0.f0 (hg1_d1 m)).trans (hg2_22 ((freeCatSegal Z).hs10.f0 m)).symm))
        ((Y.hd20_hs10_0 (g1 m)).trans (hg2_20 ((freeCatSegal Z).hs10.f0 m)).symm)))
      comm_hs10_1 := fun m => (Y.hs10.comm_s0 (g1 m)).symm.trans (congrArg Y.X2.s0 (hY.1.2.2.2.1.1 _ _ (Subtype.ext (Prod.ext
        ((Y.hd22_hs10_0 (g1 m)).trans ((congrArg Y.hs0.f0 (hg1_d1 m)).trans (hg2_22 ((freeCatSegal Z).hs10.f0 m)).symm))
        ((Y.hd20_hs10_0 (g1 m)).trans (hg2_20 ((freeCatSegal Z).hs10.f0 m)).symm)))))
      comm_hs10_2 := fun m => (Y.hs10.comm_s10 _).symm.trans ((congrArg Y.X2.s10 (Y.hs10.comm_s0 (g1 m)).symm).trans
        (congrArg (fun u => Y.X2.s10 (Y.X2.s0 u)) (hY.1.2.2.2.1.1 _ _ (Subtype.ext (Prod.ext
          ((Y.hd22_hs10_0 (g1 m)).trans ((congrArg Y.hs0.f0 (hg1_d1 m)).trans (hg2_22 ((freeCatSegal Z).hs10.f0 m)).symm))
          ((Y.hd20_hs10_0 (g1 m)).trans (hg2_20 ((freeCatSegal Z).hs10.f0 m)).symm))))))
      comm_hs11_0 := fun m => hY.1.2.2.2.1.1 _ _ (Subtype.ext (Prod.ext
        ((Y.hd22_hs11_0 (g1 m)).trans (hg2_22 ((freeCatSegal Z).hs11.f0 m)).symm)
        ((Y.hd20_hs11_0 (g1 m)).trans ((congrArg Y.hs0.f0 (hg1_d0 m)).trans (hg2_20 ((freeCatSegal Z).hs11.f0 m)).symm))))
      comm_hs11_1 := fun m => (Y.hs11.comm_s0 (g1 m)).symm.trans (congrArg Y.X2.s0 (hY.1.2.2.2.1.1 _ _ (Subtype.ext (Prod.ext
        ((Y.hd22_hs11_0 (g1 m)).trans (hg2_22 ((freeCatSegal Z).hs11.f0 m)).symm)
        ((Y.hd20_hs11_0 (g1 m)).trans ((congrArg Y.hs0.f0 (hg1_d0 m)).trans (hg2_20 ((freeCatSegal Z).hs11.f0 m)).symm))))))
      comm_hs11_2 := fun m => (Y.hs11.comm_s10 _).symm.trans ((congrArg Y.X2.s10 (Y.hs11.comm_s0 (g1 m)).symm).trans
        (congrArg (fun u => Y.X2.s10 (Y.X2.s0 u)) (hY.1.2.2.2.1.1 _ _ (Subtype.ext (Prod.ext
          ((Y.hd22_hs11_0 (g1 m)).trans (hg2_22 ((freeCatSegal Z).hs11.f0 m)).symm)
          ((Y.hd20_hs11_0 (g1 m)).trans ((congrArg Y.hs0.f0 (hg1_d0 m)).trans (hg2_20 ((freeCatSegal Z).hs11.f0 m)).symm))))))) }
  refine ⟨g, ?_, ?_⟩
  · apply tuple2Map_ext
    · apply simpMap_ext
      · intro x; rfl
      · intro e; exact (congrArg Y.X0.s0 (f.m0.comm_d0 e).symm).trans (hYv.1.1 (f.m0.f1 e))
      · intro t; exact (congrArg (fun u => Y.X0.s10 (Y.X0.s0 u)) ((f.m0.comm_d0 (Z.X0.d20 t)).symm.trans (congrArg Y.X0.d0 (f.m0.comm_d20 t)).symm)).trans (hYv.1.2 (f.m0.f2 t))
    · apply simpMap_ext
      · intro x; rfl
      · intro e; exact (congrArg Y.X1.s0 (f.m1.comm_d0 e).symm).trans (hYv.2.1.1 (f.m1.f1 e))
      · intro t; exact (congrArg (fun u => Y.X1.s10 (Y.X1.s0 u)) ((f.m1.comm_d0 (Z.X1.d20 t)).symm.trans (congrArg Y.X1.d0 (f.m1.comm_d20 t)).symm)).trans (hYv.2.1.2 (f.m1.f2 t))
    · have hg2_pt : ∀ x : Z.X2.S0, g2 (pi0ToPair Z (Quot.mk (EdgeRel Z.X2) x)) = f.m2.f0 x := fun x =>
        hY.1.2.2.2.1.1 _ _ (Subtype.ext (Prod.ext
          ((hg2_22 (pi0ToPair Z (Quot.mk (EdgeRel Z.X2) x))).trans (f.comm_hd22_0 x).symm)
          ((hg2_20 (pi0ToPair Z (Quot.mk (EdgeRel Z.X2) x))).trans (f.comm_hd20_0 x).symm)))
      apply simpMap_ext
      · exact hg2_pt
      · intro e
        exact (congrArg Y.X2.s0 ((hg2_pt (Z.X2.d0 e)).trans (f.m2.comm_d0 e).symm)).trans (hYv.2.2.1 (f.m2.f1 e))
      · intro t
        exact (congrArg (fun u => Y.X2.s10 (Y.X2.s0 u))
          ((hg2_pt (Z.X2.d0 (Z.X2.d20 t))).trans ((f.m2.comm_d0 (Z.X2.d20 t)).symm.trans (congrArg Y.X2.d0 (f.m2.comm_d20 t)).symm))).trans
          (hYv.2.2.2 (f.m2.f2 t))
  · intro g' hg'
    have hg'0 : ∀ x : Pi0 Z.X0, g'.m0.f0 x = g0 x := fun x => by
      induction x using Quot.ind with | _ x => exact congrArg (fun m : Tuple2Map Z Y => m.m0.f0 x) hg'
    have hg'1 : ∀ m : CatMor Z, g'.m1.f0 m = g1 m := by
      rintro ⟨x, y, q⟩
      induction q using Quot.ind with | _ a =>
      induction a with
      | id x =>
        have h := g'.comm_hs0_0 x
        dsimp [freeCatSegal] at h
        exact h.symm.trans (congrArg Y.hs0.f0 (hg'0 x))
      | edge e h1 h0 =>
        cases h1; cases h0
        induction e using Quot.ind with | _ e =>
        exact congrArg (fun m : Tuple2Map Z Y => m.m1.f0 e) hg'
      | comp a b iha ihb =>
        let pa : CatMor Z := ⟨_, _, Quot.mk _ a⟩
        let pb : CatMor Z := ⟨_, _, Quot.mk _ b⟩
        let pr : CatPair Z := ⟨(pa, pb), rfl⟩
        have h21 : g'.m1.f0 ⟨_, _, Quot.mk _ (.comp a b)⟩ = Y.hd21.f0 (g'.m2.f0 pr) := (g'.comm_hd21_0 pr).symm
        have h22 : Y.hd22.f0 (g'.m2.f0 pr) = g1 pa := (g'.comm_hd22_0 pr).trans iha
        have h20 : Y.hd20.f0 (g'.m2.f0 pr) = g1 pb := (g'.comm_hd20_0 pr).trans ihb
        have huniq : g'.m2.f0 pr = g2 pr := hY.1.2.2.2.1.1 _ _ (Subtype.ext (Prod.ext (h22.trans (hg2_22 pr).symm) (h20.trans (hg2_20 pr).symm)))
        exact h21.trans ((congrArg Y.hd21.f0 huniq).trans (hg2_21 pr))
    have hg'2 : ∀ p : CatPair Z, g'.m2.f0 p = g2 p := fun p =>
      hY.1.2.2.2.1.1 _ _ (Subtype.ext (Prod.ext
        ((g'.comm_hd22_0 p).trans ((hg'1 p.1.1).trans (hg2_22 p).symm))
        ((g'.comm_hd20_0 p).trans ((hg'1 p.1.2).trans (hg2_20 p).symm))))
    apply tuple2Map_ext
    · apply simpMap_ext
      · exact hg'0
      · intro x; exact (g'.m0.comm_s0 x).symm.trans (congrArg Y.X0.s0 (hg'0 x))
      · intro x; exact (g'.m0.comm_s10 x).symm.trans ((congrArg Y.X0.s10 (g'.m0.comm_s0 x).symm).trans (congrArg (fun u => Y.X0.s10 (Y.X0.s0 u)) (hg'0 x)))
    · apply simpMap_ext
      · exact hg'1
      · intro m; exact (g'.m1.comm_s0 m).symm.trans (congrArg Y.X1.s0 (hg'1 m))
      · intro m; exact (g'.m1.comm_s10 m).symm.trans ((congrArg Y.X1.s10 (g'.m1.comm_s0 m).symm).trans (congrArg (fun u => Y.X1.s10 (Y.X1.s0 u)) (hg'1 m)))
    · apply simpMap_ext
      · exact hg'2
      · intro p; exact (g'.m2.comm_s0 p).symm.trans (congrArg Y.X2.s0 (hg'2 p))
      · intro p; exact (g'.m2.comm_s10 p).symm.trans ((congrArg Y.X2.s10 (g'.m2.comm_s0 p).symm).trans (congrArg (fun u => Y.X2.s10 (Y.X2.s0 u)) (hg'2 p)))

private lemma freeCatSegal_counterExX_has_0_to_3 :
    ∃ e : (freeCatSegal (preFoldLeft counterExX)).X1.S0,
      (freeCatSegal (preFoldLeft counterExX)).hd1.f0 e =
        (freeCatUnit (preFoldLeft counterExX)).m0.f0 ((preFoldUnit counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4)) ∧
      (freeCatSegal (preFoldLeft counterExX)).hd0.f0 e =
        (freeCatUnit (preFoldLeft counterExX)).m0.f0 ((preFoldUnit counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4)) := by
  let x0 : Pi0 (preFoldLeft counterExX).X0 := (freeCatUnit (preFoldLeft counterExX)).m0.f0 ((preFoldUnit counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4))
  let x1 : Pi0 (preFoldLeft counterExX).X0 := (freeCatUnit (preFoldLeft counterExX)).m0.f0 ((preFoldUnit counterExX).m0.f0 (⟨1, by decide⟩ : Fin 4))
  let x3 : Pi0 (preFoldLeft counterExX).X0 := (freeCatUnit (preFoldLeft counterExX)).m0.f0 ((preFoldUnit counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4))
  let e1 : Pi0 (preFoldLeft counterExX).X1 := Quot.mk _ (Quot.mk _ CeHEdge.f01)
  let e2 : Pi0 (preFoldLeft counterExX).X1 := Quot.mk _ (Quot.mk _ CeHEdge.g23)
  have he2_1 : pi0Hd1 (preFoldLeft counterExX) e2 = x1 :=
    congrArg (Quot.mk _) (Quot.sound ⟨CeVEdge.v12, rfl, rfl⟩).symm
  let m : CatMor (preFoldLeft counterExX) :=
    ⟨x0, x3, Quot.mk _ (.comp (.edge e1 rfl rfl) (.edge e2 he2_1 rfl))⟩
  exact ⟨m, rfl, rfl⟩

end OMA.S_mo_509906

theorem OMA.solution : type_of% @OMA.S_mo_509906.main :=
  ⟨⟨OMA.S_mo_509906.haugsengRight, OMA.S_mo_509906.haugsengCounit,
    fun _ => OMA.S_mo_509906.constSimp_isConst _,
    OMA.S_mo_509906.haugsengRight_segal,
    OMA.S_mo_509906.haugsengRight_univ⟩,
   ⟨OMA.S_mo_509906.preFoldLeft, OMA.S_mo_509906.preFoldUnit,
    fun _ => rfl,
    fun _ => OMA.S_mo_509906.constSimp_isConst _,
    OMA.S_mo_509906.preFoldLeft_univ,
    ⟨OMA.S_mo_509906.counterExX_isTuple2Segal,
     OMA.S_mo_509906.counterExX_not_isFold2,
     OMA.S_mo_509906.preFoldLeft_counterExX_not_segal,
     OMA.S_mo_509906.preFoldLeft_counterExX_vertDiscrete,
     OMA.S_mo_509906.preFoldLeft_counterExX_no_0_to_3⟩,
    OMA.S_mo_509906.composite_left_adjoint,
    ⟨OMA.S_mo_509906.freeCatSegal, OMA.S_mo_509906.freeCatUnit,
     fun Z _ => OMA.S_mo_509906.freeCatSegal_isFold2Segal Z,
     OMA.S_mo_509906.freeCatSegal_univ,
     OMA.S_mo_509906.freeCatSegal_counterExX_has_0_to_3⟩⟩⟩



