import OMAStatements.S_mo_343381_c2

open OMA.S_mo_343381_c2
variable {G A : Type} [Group G] [AddCommGroup A] (D : Data G A)

private theorem modifyIff (h : G) (P Q : G × A × A) :
    modify D h P Q ↔ same D h (readSquare P) (readSquare Q) := by
  constructor
  · rintro ⟨e,b,d,h₁,h₂⟩
    refine ⟨e,b,?_⟩
    change P.2.1 - P.2.2 = Q.2.1 - Q.2.2 + (b - D.act h b)
    rw [eq_sub_of_add_eq h₁,eq_sub_of_add_eq h₂]
    abel
  rintro ⟨e,b,hb⟩
  change P.2.1 - P.2.2 = Q.2.1 - Q.2.2 + (b - D.act h b) at hb
  refine ⟨e,b,D.act h b + Q.2.2 - P.2.2,?_,by abel⟩
  rw [sub_eq_iff_eq_add.mp hb]
  abel

private theorem actionZero (d : coherent D) (g : G) : D.act g 0 = 0 := by
  have h := d.2.2.1 g 0 0
  rw [zero_add] at h
  exact (add_left_cancel ((add_zero _).trans h)).symm

private theorem actionSub (d : coherent D) (g : G) (a b : A) :
    D.act g (a-b) = D.act g a - D.act g b := by
  apply eq_sub_iff_add_eq.mpr
  rw [← d.2.2.1,sub_add_cancel]

private theorem rel (d : coherent D) (h : G) : Equivalence (same D h) := by
  constructor
  · intro x
    exact ⟨rfl,0,by rw [actionZero D d,sub_zero,add_zero]⟩
  · rintro x y ⟨e,b,u⟩
    refine ⟨e.symm,0-b,?_⟩
    rw [actionSub D d,actionZero D d,u]
    abel
  · rintro x y z ⟨e,b,u⟩ ⟨f,c,v⟩
    refine ⟨e.trans f,b+c,?_⟩
    rw [d.2.2.1,u,v]
    abel

private theorem descend (d : coherent D) (g h k : G) (X Y : G × A)
    (hx : valid g h X) (hy : valid h k Y) :
    valid g k (paste D g h k X Y) ∧
      ∀ X' Y', same D h X X' → same D k Y Y' →
        same D k (paste D g h k X Y) (paste D g h k X' Y') := by
  unfold valid at hx hy
  constructor
  · change (Y.1*X.1)*g=k*(Y.1*X.1)
    rw [mul_assoc,hx,← mul_assoc,hy,mul_assoc]
  rintro X' Y' ⟨ex,b,eb⟩ ⟨ey,c,ec⟩
  refine ⟨by simp [paste,ex,ey], c + D.act Y.1 b,?_⟩
  simp only [paste,← ex,← ey,ec,eb,d.2.2.1, actionSub D d]
  have t : D.act Y.1 (D.act h b) = D.act k (D.act Y.1 b) := by
    rw [← d.2.1,hy,d.2.1]
  rw [t]
  abel

private theorem assoc (d : coherent D) (g h k l : G) (X Y Z : G × A)
    (hx : valid g h X) (hy : valid h k Y) (hz : valid k l Z) :
    same D l (paste D g h l X (paste D h k l Y Z))
      (paste D g k l (paste D g h k X Y) Z) := by
  unfold valid at hx hy hz
  refine ⟨mul_assoc _ _ _, D.α Z.1 Y.1 X.1,?_⟩
  have a := d.2.2.2.2 Z.1 Y.1 X.1 g
  have b := d.2.2.2.2 Z.1 Y.1 h X.1
  have c := d.2.2.2.2 Z.1 k Y.1 X.1
  have e := d.2.2.2.2 l Z.1 Y.1 X.1
  rw [hx] at a
  rw [hy] at b
  rw [hz] at c
  simp only [paste, twist, d.2.1, d.2.2.1, actionSub D d]
  apply sub_eq_zero.mp
  rw [show (0:A) = 0-0+0-0 by abel]
  conv_rhs =>
    arg 1
    arg 1
    arg 1
    rw [← b]
  conv_rhs =>
    arg 1
    arg 1
    arg 2
    rw [← a]
  conv_rhs =>
    arg 1
    arg 2
    rw [← e]
  conv_rhs =>
    arg 2
    rw [← c]
  abel

private theorem identities (d : coherent D) (g h : G) (X : G × A) :
    paste D g g h (1,0) X = X ∧ paste D g h h X (1,0) = X := by
  have e := d.2.2.2.1
  simp [paste,twist,actionZero D d,d.1,(fun x y => (e x y).1),
    (fun x y => (e x y).2.1), (fun x y => (e x y).2.2)]

private theorem rightInv (D : Data G A) (g h : G) (X : G × A) (hx : valid g h X) :
    ∃ Y, valid h g Y ∧ paste D g h g X Y = (1,0) := by
  refine ⟨(X.1⁻¹,-D.act X.1⁻¹ X.2 - twist D g h g X.1 X.1⁻¹),?_,?_⟩
  · unfold valid at hx
    change X.1⁻¹*h = g*X.1⁻¹
    apply (inv_mul_eq_iff_eq_mul).mpr
    rw [←mul_assoc,hx,mul_inv_cancel_right]
  · simp only [paste,inv_mul_cancel,Prod.mk.injEq,true_and]
    abel

private theorem inverses (d : coherent D) (g h : G) (X : G × A) (hx : valid g h X) :
    ∃ Y, valid h g Y ∧ paste D g h g X Y = (1,0) ∧
      same D h (paste D h g h Y X) (1,0) := by
  obtain ⟨Y,hy,eq⟩ := rightInv D g h X hx
  obtain ⟨Z,hz,eq'⟩ := rightInv D h g Y hy
  refine ⟨Y,hy,eq,?_⟩
  have e := assoc D d g h g h X Y Z hx hy hz
  rw [eq,eq',(identities D d g h X).2,(identities D d g h Z).1] at e
  have t := (descend D d h g h Y X hy hx).2 Y Z ((rel D d g).refl _) e
  rwa [eq'] at t

private theorem exampleCoherent : coherent ex := by
  refine ⟨fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,?_,?_⟩
  · intro x y
    simp [ex]
  · intro x y z t
    exact (show ∀ a b c d : ZMod 2, b*c*d - (a+b)*c*d + a*(b+c)*d -
      a*b*(c+d) + a*b*c = 0 by decide) x.toAdd y.toAdd z.toAdd t.toAdd

theorem OMA.solution : type_of% @OMA.S_mo_343381_c2.main := by
  refine ⟨?_,exampleCoherent,?_,?_,?_,?_⟩
  · intro G A _ _ D d
    refine ⟨modifyIff D,?_,rel D d,descend D d,assoc D d,?_⟩
    · rintro ⟨x,a⟩
      exact ⟨(x,a,0),by simp [readSquare]⟩
    · intro g h X hx
      exact ⟨(identities D d g h X).1,(identities D d g h X).2,inverses D d g h X hx⟩
  · intro g h P Q
    constructor
    · unfold valid
      rw [mul_comm P.1, mul_left_inj]
    · constructor
      · rintro ⟨hx,b,hb⟩
        exact Prod.ext hx (by simpa [ex] using hb)
      · rintro rfl
        exact (rel ex exampleCoherent h).refl _
  · exact ⟨fun _ _ h => Prod.ext (congrArg Multiplicative.ofAdd (Prod.mk.inj h).1)
      (Prod.mk.inj h).2,fun x => ⟨(Multiplicative.ofAdd x.1,x.2),rfl⟩⟩
  · constructor
    · rintro ⟨x,a⟩ ⟨y,b⟩ h
      have inj : ∀ x a y b : ZMod 2,
          ((x.val + 2*a.val : ℕ):ZMod 4) = ((y.val + 2*b.val : ℕ):ZMod 4) →
            x = y ∧ a = b := by decide
      obtain ⟨r,s⟩ := inj x.toAdd a y.toAdd b h
      exact Prod.ext (congrArg Multiplicative.ofAdd r) s
    · intro z
      have sur : ∀ z : ZMod 4, ∃ x a : ZMod 2, ((x.val + 2*a.val : ℕ):ZMod 4) = z := by decide
      obtain ⟨x,a,h⟩ := sur z
      exact ⟨(Multiplicative.ofAdd x,a),h⟩
  rintro ⟨x,a⟩ ⟨y,b⟩
  exact (show ∀ i a j b : ZMod 2,
      low (paste ex 1 1 1 (Multiplicative.ofAdd i,a) (Multiplicative.ofAdd j,b)) =
        low (Multiplicative.ofAdd i,a) + low (Multiplicative.ofAdd j,b) ∧
      let z : Two := Multiplicative.ofAdd 1
      high (paste ex z z z (Multiplicative.ofAdd i,a) (Multiplicative.ofAdd j,b)) =
        high (Multiplicative.ofAdd i,a) + high (Multiplicative.ofAdd j,b) by decide)
      x.toAdd a y.toAdd b
