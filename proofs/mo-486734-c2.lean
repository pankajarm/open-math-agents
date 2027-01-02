import OMAStatements.S_mo_486734_c2
open OMA.S_mo_486734_c2
variable {O A X : Type} {C : Base O A} {B : Data X O A}

private lemma tenCells (M : Monoidal C) {x y : O} {a b : A}
    (ha : C.H C.I x a) (hb : C.H C.I y b) :
    C.H C.I (C.prod x y) (C.ten a b) := by
  have h := M.typed ha hb
  rw [M.unitL] at h
  exact h

private lemma leftUnit (M : Monoidal C) (E : Enriched C B)
    {x y : X} {a : A} (ha : hom C B x y a) :
    comp C B x x y (B.e x) a = a := by
  have hi := (M.two.unit C.I).1
  have hx := (M.two.unit (B.obj x y)).1
  have hu := (E.unit x).1
  have hm := (E.mul x x y).1
  have hf := M.horiz hi ha hu hx
  rw [M.left ha, M.two.left hu, M.two.right ha] at hf
  have ht := M.typed hu hx
  rw [M.unitL] at ht
  rw [comp, ← hf, M.two.assoc ha ht hm, E.left, M.two.right ha]

private lemma rightUnit (M : Monoidal C) (E : Enriched C B)
    {x y : X} {a : A} (ha : hom C B x y a) :
    comp C B x y y a (B.e y) = a := by
  have hi := (M.two.unit C.I).1
  have hx := (M.two.unit (B.obj x y)).1
  have hu := (E.unit y).1
  have hm := (E.mul x y y).1
  have hf := M.horiz ha hi hx hu
  rw [M.right ha, M.two.right ha, M.two.left hu] at hf
  have ht := M.typed hx hu
  rw [M.unitR] at ht
  rw [comp, ← hf, M.two.assoc ha ht hm, E.right, M.two.right ha]

private lemma combine (M : Monoidal C) (E : Enriched C B)
    {w x y z : X} {a b d : A} (ha : hom C B w x a)
    (hb : hom C B x y b) (hd : hom C B y z d) :
    comp C B w y z (comp C B w x y a b) d =
    comp C B w x z a (comp C B x y z b d) := by
  have hab := tenCells M ha hb
  have hbd := tenCells M hb hd
  have hi := (M.two.unit (B.obj w x)).1
  have hj := (M.two.unit (B.obj y z)).1
  have hl := (E.mul w x y).1
  have hr := (E.mul x y z).1
  have h1 := M.horiz hab hd hl hj
  have h2 := M.horiz ha hbd hi hr
  rw [M.two.right hd] at h1
  rw [M.two.right ha] at h2
  unfold comp
  rw [← h1, ← h2, M.two.assoc (tenCells M hab hd) (M.typed hl hj) (E.mul w y z).1,
    M.two.assoc (tenCells M ha hbd) (M.typed hi hr) (E.mul w x z).1,
    M.assoc ha hb hd, E.assoc]

private lemma exchange (M : Monoidal C) (E : Enriched C B)
    {x y z : X} {a b r s : A} (ha : hom C B x y a) (hb : hom C B y z b)
    (hr : hom C B x y r) (hs : hom C B y z s) (har : C.V.t a = C.V.s r)
    (hbs : C.V.t b = C.V.s s) :
    C.V.v (comp C B x y z a b) (comp C B x y z r s) =
      comp C B x y z (C.V.v a r) (C.V.v b s) := by
  obtain ⟨hμ, h1, h2⟩ := E.mul x y z
  have ht : C.V.t (C.ten a b) = C.V.s (C.ten r s) := by
    rw [M.tgt ha hb, M.src hr hs, har, hbs]
  have hv := (M.two.hom _ _).right hμ
  rw [h2] at hv
  unfold comp
  rw [M.two.interchange (tenCells M ha hb) hμ (tenCells M hr hs) hμ ht (h2.trans h1.symm),
    M.vert ha hb hr hs har hbs, hv]

private lemma recover (M : Monoidal C) (E : Enriched C B) : recovers C B where
  hom x y := M.two.hom _ _
  unit := E.unit
  closed ha hb := M.two.closed (tenCells M ha hb) (E.mul _ _ _).1
  src {x y z a b} ha hb := by
    unfold comp
    rw [M.two.src (tenCells M ha hb) (E.mul x y z).1, M.src ha hb, (E.mul x y z).2.1]
  tgt {x y z a b} ha hb := by
    unfold comp
    rw [M.two.tgt (tenCells M ha hb) (E.mul x y z).1, M.tgt ha hb, (E.mul x y z).2.2]
  interchange := exchange M E
  left := leftUnit M E
  right := rightUnit M E
  assoc := combine M E

/- Deloop the zero monoid and the natural numbers twice, using
the same labels in the two presentations. -/
private def delooping (p : Prop) : Base Unit Nat where
  V := ⟨fun _ => 0, fun _ => 0, Nat.add⟩
  H _ _ a := a = 0 ∨ p
  e _ := 0
  h := Nat.add
  I := ()
  prod _ _ := ()
  ten := Nat.add

private def oneObjectData : Data Unit Unit Nat where
  obj _ _ := ()
  e _ := 0
  m _ _ _ := 0

private lemma addClosed {p : Prop} {a b : Nat} (ha : a = 0 ∨ p) (hb : b = 0 ∨ p) :
    a + b = 0 ∨ p := by
  rcases ha with rfl | h
  · simpa using hb
  · exact Or.inr h

private lemma localCat (p : Prop) (x y : Unit) :
    HomCat (delooping p).V ((delooping p).H x y) where
  source _ := ⟨Or.inl rfl, rfl, rfl⟩
  target _ := ⟨Or.inl rfl, rfl, rfl⟩
  left _ := Nat.zero_add _
  right _ := Nat.add_zero _
  comp ha hb _ := ⟨addClosed ha hb, rfl, rfl⟩
  assoc _ _ _ _ _ := Nat.add_assoc _ _ _

private lemma deloopingMono (p : Prop) : Monoidal (delooping p) where
  two :=
    { hom := localCat p
      unit := fun _ => ⟨Or.inl rfl, rfl, rfl⟩
      closed := fun ha hb => addClosed ha hb
      src := fun _ _ => rfl
      tgt := fun _ _ => rfl
      interchange := fun {x y z a b r s} _ _ _ _ _ _ => by
        change a + b + (r+s) = a + r + (b+s)
        omega
      left := fun _ => Nat.zero_add _
      right := fun _ => Nat.add_zero _
      assoc := fun _ _ _ => Nat.add_assoc _ _ _ }
  unitL _ := rfl
  unitR _ := rfl
  objAssoc _ _ _ := rfl
  typed ha hb := addClosed ha hb
  src _ _ := rfl
  tgt _ _ := rfl
  vert {x y z w a b r s} _ _ _ _ _ _ := by
    change a + b + (r+s) = a + r + (b+s)
    omega
  neutral _ _ := rfl
  horiz {x y z u v w a b r s} _ _ _ _ := by
    change a + b + (r+s) = a + r + (b+s)
    omega
  left _ := Nat.zero_add _
  right _ := Nat.add_zero _
  assoc _ _ _ := Nat.add_assoc _ _ _

private lemma oneObject (p : Prop) : Enriched (delooping p) oneObjectData where
  unit _ := ⟨Or.inl rfl, rfl, rfl⟩
  mul _ _ _ := ⟨Or.inl rfl, rfl, rfl⟩
  left _ _ := rfl
  right _ _ := rfl
  assoc _ _ _ _ := rfl

private lemma coreCells (p : Prop) (x y : Unit) (a : Nat) :
    reversible (delooping p).V ((delooping p).H x y) a ↔ a = 0 := by
  constructor
  · rintro ⟨_,b,_,_,_,h,_⟩
    change a + b = 0 at h
    omega
  · rintro rfl
    exact ⟨Or.inl rfl,0,Or.inl rfl,rfl,rfl,rfl,rfl⟩

private lemma agree (p q : Prop) : sameCore (delooping p) (delooping q) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun x y a => ⟨?_, (coreCells p x y a).trans
    (coreCells q x y a).symm⟩⟩
  exact ⟨fun h => ⟨Or.inl h.2.1.symm,h.2⟩,fun h => ⟨Or.inl h.2.1.symm,h.2⟩⟩

private lemma oneArrow (p : Prop) : singleArrow (delooping p) oneObjectData :=
  fun _ _ _ h => h.1.symm

private lemma lost :
    ¬ Nonempty (endos (delooping False) oneObjectData () ≃ endos (delooping True) oneObjectData ()) := by
  rintro ⟨e⟩
  let a : endos (delooping True) oneObjectData () := ⟨0,Or.inr True.intro,rfl,rfl⟩
  let b : endos (delooping True) oneObjectData () := ⟨1,Or.inr True.intro,rfl,rfl⟩
  have hz (x : endos (delooping False) oneObjectData ()) : x.val = 0 :=
    Or.resolve_right x.property.1 id
  have he : e.symm a = e.symm b :=
    Subtype.ext ((hz _).trans (hz _).symm)
  have h := e.symm.injective he
  exact Nat.zero_ne_one (congrArg Subtype.val h)

theorem OMA.solution : type_of% @OMA.S_mo_486734_c2.main := by
  refine ⟨fun _ _ M E => recover M E, delooping False, delooping True, oneObjectData,
    deloopingMono False, deloopingMono True, agree False True, oneObject False,
    oneObject True, recover (deloopingMono False) (oneObject False),
    recover (deloopingMono True) (oneObject True), oneArrow False, oneArrow True, lost⟩
