import OMAStatements.S_mo_498297
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224w5A

open OMA.S_mo_498297

theorem dAut_ext {D : DynkinDiagram} (d e : DynkinAut D) (h : d.toFun = e.toFun) : d = e := by
  have hi : d.invFun = e.invFun := by
    funext v
    have h1 := d.left_inv (e.invFun v)
    rw [h, e.right_inv] at h1
    exact h1
  cases d; cases e
  simp only at h hi
  subst h; subst hi; rfl

theorem sAut_ext {S : SatakeDiagram} (s t : SatakeAut S) (h : s.toDynkin.toFun = t.toDynkin.toFun) :
    s = t := by
  have := dAut_ext _ _ h
  cases s; cases t
  simp only at this
  subst this; rfl

theorem part1 (S : SatakeDiagram) :
      (∀ f g h : SatakeAut S,
        satakeAutComp (satakeAutComp f g) h = satakeAutComp f (satakeAutComp g h)) ∧
      (∀ f : SatakeAut S,
        satakeAutComp (satakeAutId S) f = f ∧
        satakeAutComp f (satakeAutId S) = f ∧
        satakeAutComp f (satakeAutInv f) = satakeAutId S ∧
        satakeAutComp (satakeAutInv f) f = satakeAutId S) ∧
      (∀ f g : SatakeAut S,
        (satakeAutComp f g).toDynkin = dynkinAutComp f.toDynkin g.toDynkin) ∧
      (∀ f g : SatakeAut S, f.toDynkin = g.toDynkin → f = g) := by
  refine ⟨fun f g h => sAut_ext _ _ rfl, fun f => ⟨sAut_ext _ _ rfl, sAut_ext _ _ rfl,
    sAut_ext _ _ ?_, sAut_ext _ _ ?_⟩, fun f g => rfl, fun f g h => sAut_ext _ _ (by rw [h])⟩
  · funext v; exact f.toDynkin.right_inv v
  · funext v; exact f.toDynkin.left_inv v

/-- D4 Cartan matrix: center 0. -/
def cD4 (u v : Fin 4) : Int := if u = v then 2 else if u = 0 ∨ v = 0 then -1 else 0

def okD (a b c d : Fin 4) : Bool :=
  decide (∀ u v : Fin 4, cD4 (![a, b, c, d] u) (![a, b, c, d] v) = cD4 u v)

def inL (a b c d : Fin 4) : Bool := (a, b, c, d) ∈ [((0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4)),
  (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1)]

theorem d4_tab : ∀ a b c d : Fin 4, okD a b c d = true → inL a b c d = true := by decide

theorem d4_cls (f : Fin 4 → Fin 4) (hf : ∀ u v, cD4 (f u) (f v) = cD4 u v) :
    f = ![0, 1, 2, 3] ∨ f = ![0, 1, 3, 2] ∨ f = ![0, 2, 1, 3] ∨ f = ![0, 2, 3, 1] ∨
      f = ![0, 3, 1, 2] ∨ f = ![0, 3, 2, 1] := by
  have he : f = ![f 0, f 1, f 2, f 3] := by funext x; fin_cases x <;> rfl
  have h := d4_tab (f 0) (f 1) (f 2) (f 3) (by unfold okD; rw [← he]; exact decide_eq_true hf)
  simp only [inL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    decide_eq_true_eq] at h
  rw [he]
  rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;> rw [h0, h1, h2, h3] <;> simp

abbrev D4 : DynkinDiagram := ⟨Fin 4, cD4⟩

def mkD4 (f g : Fin 4 → Fin 4) (h1 : ∀ v, g (f v) = v) (h2 : ∀ v, f (g v) = v)
    (h3 : ∀ u v, cD4 (f u) (f v) = cD4 u v) : DynkinAut D4 :=
  ⟨f, g, h1, h2, h3⟩

def e1 : DynkinAut D4 := mkD4 ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide) (by decide)
def e2 : DynkinAut D4 := mkD4 ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide) (by decide)
def e3 : DynkinAut D4 := mkD4 ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide) (by decide)
def e4 : DynkinAut D4 := mkD4 ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide) (by decide)
def e5 : DynkinAut D4 := mkD4 ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide) (by decide)
def e6 : DynkinAut D4 := mkD4 ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide) (by decide)

abbrev SD4 : SatakeDiagram where
  dynkin := D4
  isBlack := fun v => decide ((v : Fin 4) = 1)
  tau := fun v => v
  tau_invol := fun _ => rfl
  tau_cartan := fun _ _ => rfl
  tau_black := fun _ _ => rfl

def t1 : SatakeAut SD4 := ⟨e1, by decide, fun _ => rfl⟩
def t2 : SatakeAut SD4 := ⟨e2, by decide, fun _ => rfl⟩

theorem ne_of_fun {d e : DynkinAut D4} (h : d.toFun ≠ e.toFun) : d ≠ e := fun h' => h (by rw [h'])

theorem part2a : ∃ (SD4 : SatakeDiagram)
        (d₁ d₂ d₃ d₄ d₅ d₆ : DynkinAut SD4.dynkin)
        (s₁ s₂ : SatakeAut SD4),
      d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₁ ≠ d₄ ∧ d₁ ≠ d₅ ∧ d₁ ≠ d₆ ∧
      d₂ ≠ d₃ ∧ d₂ ≠ d₄ ∧ d₂ ≠ d₅ ∧ d₂ ≠ d₆ ∧
      d₃ ≠ d₄ ∧ d₃ ≠ d₅ ∧ d₃ ≠ d₆ ∧
      d₄ ≠ d₅ ∧ d₄ ≠ d₆ ∧ d₅ ≠ d₆ ∧
      (∀ d : DynkinAut SD4.dynkin,
        d = d₁ ∨ d = d₂ ∨ d = d₃ ∨ d = d₄ ∨ d = d₅ ∨ d = d₆) ∧
      s₁ ≠ s₂ ∧
      (∀ s : SatakeAut SD4, s = s₁ ∨ s = s₂) := by
  refine ⟨SD4, e1, e2, e3, e4, e5, e6, t1, t2, ?_⟩
  refine ⟨ne_of_fun (by decide), ne_of_fun (by decide), ne_of_fun (by decide),
    ne_of_fun (by decide), ne_of_fun (by decide), ne_of_fun (by decide),
    ne_of_fun (by decide), ne_of_fun (by decide), ne_of_fun (by decide),
    ne_of_fun (by decide), ne_of_fun (by decide), ne_of_fun (by decide),
    ne_of_fun (by decide), ne_of_fun (by decide), ne_of_fun (by decide), ?_, ?_, ?_⟩
  · intro d
    rcases d4_cls d.toFun d.map_cartan with h | h | h | h | h | h
    · exact Or.inl (dAut_ext _ _ h)
    · exact Or.inr (Or.inl (dAut_ext _ _ h))
    · exact Or.inr (Or.inr (Or.inl (dAut_ext _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (dAut_ext _ _ h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dAut_ext _ _ h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dAut_ext _ _ h)))))
  · intro h
    have := congrArg (fun s : SatakeAut SD4 => s.toDynkin.toFun 2) h
    exact absurd this (by decide)
  · intro s
    have hb := s.map_black 1
    have hc := d4_cls s.toDynkin.toFun s.toDynkin.map_cartan
    rcases hc with h | h | h | h | h | h
    · exact Or.inl (sAut_ext _ _ h)
    · exact Or.inr (sAut_ext _ _ h)
    all_goals (exfalso; rw [h] at hb; revert hb; decide)

/-- A3 Cartan matrix. -/
def cA3 (u v : Fin 3) : Int :=
  if u = v then 2 else if u.val + 1 = v.val ∨ v.val + 1 = u.val then -1 else 0

def okA (a b c : Fin 3) : Bool :=
  decide (∀ u v : Fin 3, cA3 (![a, b, c] u) (![a, b, c] v) = cA3 u v)

def inA (a b c : Fin 3) : Bool := (a, b, c) ∈ [((0 : Fin 3), (1 : Fin 3), (2 : Fin 3)), (2, 1, 0)]

theorem a3_tab : ∀ a b c : Fin 3, okA a b c = true → inA a b c = true := by decide

theorem a3_cls (f : Fin 3 → Fin 3) (hf : ∀ u v, cA3 (f u) (f v) = cA3 u v) :
    f = ![0, 1, 2] ∨ f = ![2, 1, 0] := by
  have he : f = ![f 0, f 1, f 2] := by funext x; fin_cases x <;> rfl
  have h := a3_tab (f 0) (f 1) (f 2) (by unfold okA; rw [← he]; exact decide_eq_true hf)
  simp only [inA, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
    decide_eq_true_eq] at h
  rw [he]
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2] <;> simp

abbrev SA3 : SatakeDiagram where
  dynkin := ⟨Fin 3, cA3⟩
  isBlack := fun _ => false
  tau := fun v => (![2, 1, 0] : Fin 3 → Fin 3) v
  tau_invol := by decide
  tau_cartan := by decide
  tau_black := fun _ h => absurd h (by decide)

def a1 : SatakeAut SA3 :=
  ⟨⟨fun v => v, fun v => v, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

def a2 : SatakeAut SA3 :=
  ⟨⟨fun v => (![2, 1, 0] : Fin 3 → Fin 3) v, fun v => (![2, 1, 0] : Fin 3 → Fin 3) v,
    by decide, by decide, by decide⟩, fun _ => rfl, by decide⟩

theorem part2b : ∃ (SA3 : SatakeDiagram) (s₁ s₂ : SatakeAut SA3),
      (∃ v : SA3.dynkin.V, SA3.tau v ≠ v) ∧
      s₁ ≠ s₂ ∧
      (∀ s : SatakeAut SA3, s = s₁ ∨ s = s₂) := by
  refine ⟨SA3, a1, a2, ⟨(0 : Fin 3), by decide⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fun s : SatakeAut SA3 => s.toDynkin.toFun 0) h
    exact absurd this (by decide)
  · intro s
    rcases a3_cls s.toDynkin.toFun s.toDynkin.map_cartan with h | h
    · exact Or.inl (sAut_ext _ _ (by rw [h]; funext v; fin_cases v <;> rfl))
    · exact Or.inr (sAut_ext _ _ (by rw [h]; rfl))

abbrev SA1 : SatakeDiagram where
  dynkin := ⟨Unit, fun _ _ => 2⟩
  isBlack := fun _ => false
  tau := fun v => v
  tau_invol := fun _ => rfl
  tau_cartan := fun _ _ => rfl
  tau_black := fun _ _ => rfl

theorem part3a : ∃ (SA1 : SatakeDiagram), (∀ s : SatakeAut SA1, s = satakeAutId SA1) :=
  ⟨SA1, fun s => sAut_ext _ _ (by funext v; rfl)⟩

def zR : RealLikeRing where
  carrier := Int
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_neg_cancel_right 0 |> fun _ x => Int.add_right_neg x
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  two_ne_zero := by decide
  sq_ne_neg_one := fun a h => by nlinarith [mul_self_nonneg a]

theorem part3b : ∃ R : RealLikeRing, R.one ≠ R.zero := ⟨zR, Int.one_ne_zero⟩

section ring
variable (R : RealLikeRing)

theorem r_add_zero (x : R.carrier) : R.add x R.zero = x := by rw [R.add_comm, R.zero_add]
theorem r_mul_one (x : R.carrier) : R.mul x R.one = x := by rw [R.mul_comm, R.one_mul]
theorem r_rdist (x y z : R.carrier) : R.mul (R.add x y) z = R.add (R.mul x z) (R.mul y z) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm z, R.mul_comm z]
theorem r_cancel (a b : R.carrier) (h : R.add a b = a) : b = R.zero := by
  have hn : R.add (R.neg a) a = R.zero := by rw [R.add_comm]; exact R.add_neg_cancel a
  calc b = R.add R.zero b := (R.zero_add b).symm
    _ = R.add (R.add (R.neg a) a) b := by rw [hn]
    _ = R.add (R.neg a) (R.add a b) := R.add_assoc _ _ _
    _ = R.zero := by rw [h, hn]
theorem r_zero_mul (x : R.carrier) : R.mul R.zero x = R.zero := by
  apply r_cancel R (R.mul R.zero x)
  rw [← r_rdist, R.zero_add]

def toCR : CommRing R.carrier where
  zero := R.zero
  one := R.one
  add := R.add
  mul := R.mul
  neg := R.neg
  sub := fun a b => R.add a (R.neg b)
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := r_add_zero R
  add_comm := R.add_comm
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  neg_add_cancel := fun a => by
    show R.add (R.neg a) a = R.zero
    rw [R.add_comm]; exact R.add_neg_cancel a
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := r_mul_one R
  left_distrib := R.left_distrib
  right_distrib := r_rdist R
  zero_mul := r_zero_mul R
  mul_zero := fun x => by
    show R.mul x R.zero = R.zero
    rw [R.mul_comm]; exact r_zero_mul R x
  mul_comm := R.mul_comm

end ring

theorem part3c (R : RealLikeRing) :
      (∀ x y : Sl2 R, sl2Outer R (sl2Add R x y) = sl2Add R (sl2Outer R x) (sl2Outer R y)) ∧
      (∀ x y : Sl2 R,
        sl2Outer R (sl2Bracket R x y) = sl2Bracket R (sl2Outer R x) (sl2Outer R y)) ∧
      (∀ x : Sl2 R, sl2Outer R (sl2Outer R x) = x) ∧
      (∃ x : Sl2 R, sl2Outer R x ≠ x) ∧
      (∀ (a b c d : R.carrier),
        R.add (R.mul a d) (R.neg (R.mul b c)) = R.one →
        ∃ x : Sl2 R, sl2Ad R a b c d x ≠ sl2Outer R x) := by
  let _ := toCR R
  have q1 : ∀ a b : R.carrier, R.add a b = a + b := fun _ _ => rfl
  have q2 : ∀ a b : R.carrier, R.mul a b = a * b := fun _ _ => rfl
  have q3 : ∀ a : R.carrier, R.neg a = -a := fun _ => rfl
  have q4 : R.zero = 0 := rfl
  have q5 : R.one = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [sl2Outer, sl2Add, q1, q3, Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [sl2Outer, sl2Bracket, q1, q2, q3, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩
    simp only [sl2Outer, q3, Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩ <;> ring
  · refine ⟨(R.zero, R.one, R.zero), fun h => ?_⟩
    have h2 := congrArg (fun p : Sl2 R => p.2.1) h
    simp only [sl2Outer] at h2
    apply R.sq_ne_neg_one R.one
    rw [q2, q3, q5] at *
    linear_combination -h2
  · intro a b c d _
    refine ⟨(R.zero, R.one, R.zero), fun h => ?_⟩
    have h2 := congrArg (fun p : Sl2 R => p.2.1) h
    simp only [sl2Ad, sl2Outer] at h2
    apply R.sq_ne_neg_one a
    simp only [q1, q2, q3, q4, q5] at *
    linear_combination h2

end OMA.X224w5A

theorem OMA.solution : type_of% @OMA.S_mo_498297.main :=
  ⟨OMA.X224w5A.part1, OMA.X224w5A.part2a, OMA.X224w5A.part2b, OMA.X224w5A.part3a,
    OMA.X224w5A.part3b, OMA.X224w5A.part3c⟩
