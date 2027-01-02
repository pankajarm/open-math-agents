import OMAStatements.S_mo_499501_c2

open OMA.S_mo_499501_c2

private lemma repair {D E : Type} [Ring D] [Ring E] (p : D →+* E)
    (sq : ∀ x y, p x = 0 → p y = 0 → x * y = 0)
    (a b : D) (h : p a * p b = 1) :
    a * (b * (1 + (1 - a*b))) = 1 := by
  have e : p (1 - a*b) = 0 := by rw [map_sub, map_one, map_mul, h, sub_self]
  have z := sq _ _ e e
  rw [sub_mul, one_mul, mul_sub, mul_one] at z
  have w := sub_eq_zero.mp z
  rw [← mul_assoc, mul_add, mul_one, mul_sub, mul_one, ← w, add_sub_cancel]


private lemma liftGL {D E : Type} [Ring D] [Ring E] (p : D →+* E)
    (onto : Function.Surjective p)
    (sq : ∀ x y, p x = 0 → p y = 0 → x * y = 0) (u : Eˣ) :
    ∃ v : Dˣ, p v.val = u.val := by
  obtain ⟨a, ha⟩ := onto u.val
  obtain ⟨b, hb⟩ := onto u.inv
  let r := b * (1 + (1 - a*b))
  let l := (1 + (1 - b*a)) * b
  have hr : a*r = 1 := repair p sq a b (by rw [ha, hb, u.val_inv])
  have hl : l*a = 1 := by
    have h := repair p sq b a (by rw [hb, ha, u.inv_val])
    rw [← mul_assoc] at h
    dsimp only [l]
    rw [mul_assoc]
    simpa only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul] using h
  have eq : l = r := by rw [← one_mul r, ← hl, mul_assoc, hr, mul_one]
  rw [eq] at hl
  exact ⟨⟨a,r,hr,hl⟩,ha⟩

variable {T n : Type} [Ring T] [Fintype n] [DecidableEq n]
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable (f : B →+* A) (g : C →+* A)

private lemma matrixLift (onto : Function.Surjective f)
    (sq : ∀ x y, f x = 0 → f y = 0 → x * y = 0)
    (u : (Matrix n n A)ˣ) : ∃ v : (Matrix n n B)ˣ, f.mapMatrix v.val = u.val := by
  apply liftGL f.mapMatrix _ _ u
  · intro a
    choose b hb using fun i j => onto (a i j)
    exact ⟨Matrix.of b, Matrix.ext hb⟩
  · intro x y hx hy
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero (fun k _ => sq _ _
      (congrArg (fun w : Matrix n n A => w i k) hx)
      (congrArg (fun w : Matrix n n A => w k j) hy))

private def rotate (v : (Matrix n n B)ˣ) (X : Rep T n B) : Rep T n B where
  toFun t := v.val * X t * v.inv
  map_zero' := by simp
  map_add' x y := by rw [map_add, mul_add, add_mul]
  map_one' := by rw [map_one, mul_one, v.val_inv]
  map_mul' x y := by
    rw [map_mul]
    simp only [mul_assoc, ← mul_assoc v.inv v.val, v.inv_val, one_mul]

private lemma rotate_eq (v : (Matrix n n B)ˣ) (X : Rep T n B) (t : T) :
    rotate v X t * v.val = v.val * X t := by
  change (v.val * X t * v.inv) * v.val = _
  rw [mul_assoc, v.inv_val, mul_one]

private lemma separate (x y : Matrix n n (pairs f g))
    (a : (left f g).mapMatrix x = (left f g).mapMatrix y)
    (b : (right f g).mapMatrix x = (right f g).mapMatrix y) : x = y := by
  apply Matrix.ext
  intro i j
  exact Subtype.ext <| Prod.ext (congrArg (fun w : Matrix n n B => w i j) a)
    (congrArg (fun w : Matrix n n C => w i j) b)

private lemma glue (X : Rep T n B) (Y : Rep T n C)
    (h : ∀ t, f.mapMatrix (X t) = g.mapMatrix (Y t)) :
    ∃ Z : Rep T n (pairs f g), (left f g).mapMatrix.comp Z = X ∧
      (right f g).mapMatrix.comp Z = Y := by
  let M : T → Matrix n n (pairs f g) := fun t => Matrix.of fun i j =>
    ⟨(X t i j,Y t i j), congrArg (fun w : Matrix n n A => w i j) (h t)⟩
  have l (t : T) : (left f g).mapMatrix (M t) = X t := rfl
  have r (t : T) : (right f g).mapMatrix (M t) = Y t := rfl
  let Z : Rep T n (pairs f g) :=
    { toFun := M
      map_add' := fun x y => by
        apply separate f g <;> simp only [l, r, map_add]
      map_mul' := fun x y => by
        apply separate f g <;> simp only [l, r, map_mul]
      map_zero' := by
        apply separate f g <;> simp only [l, r, map_zero]
      map_one' := by
        apply separate f g <;> simp only [l, r, map_one] }
  exact ⟨Z, RingHom.ext l, RingHom.ext r⟩

theorem OMA.solution : type_of% @OMA.S_mo_499501_c2.main := by
  intro T n _ _ _ A B C _ _ _ f g onto sq X Y
  induction X using Quotient.inductionOn with
  | _ X =>
    induction Y using Quotient.inductionOn with
    | _ Y =>
      intro h
      change Quotient.mk (orbits T n A) (f.mapMatrix.comp X) =
        Quotient.mk (orbits T n A) (g.mapMatrix.comp Y) at h
      obtain ⟨u, hu⟩ := Quotient.exact h
      obtain ⟨v, hv⟩ := matrixLift f onto sq u
      have compat (t : T) : f.mapMatrix (rotate v X t) = g.mapMatrix (Y t) := by
        have e : f.mapMatrix (rotate v X t) * u.val = g.mapMatrix (Y t) * u.val := by
          rw [← hv, ← map_mul, rotate_eq, map_mul, hv]
          exact hu t
        have e' := congrArg (fun w => w * u.inv) e
        simpa only [mul_assoc, u.val_inv, mul_one] using e'
      obtain ⟨Z, a, b⟩ := glue f g (rotate v X) Y compat
      refine ⟨Quotient.mk _ Z, ?_, ?_⟩
      · change Quotient.mk (orbits T n B) ((left f g).mapMatrix.comp Z) =
          Quotient.mk _ X
        rw [a]
        exact (Quotient.sound (s := orbits T n B) (a := X) (b := rotate v X)
          ⟨v, fun t => (rotate_eq v X t).symm⟩).symm
      · change Quotient.mk (orbits T n C) ((right f g).mapMatrix.comp Z) =
          Quotient.mk _ Y
        rw [b]


