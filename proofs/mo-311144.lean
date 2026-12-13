import OMAStatements.S_mo_311144
import Mathlib

open OMA.S_mo_311144

instance W26inst (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => (A.add_comm a A.zero).trans (A.zero_add a)
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add_cancel
  nsmul := @nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩)

lemma W26add (A : AbGrp) (x y : A.Carrier) : A.add x y = x + y := rfl

def W26hom {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := f.toFun
  map_zero' := by
    have h := f.map_add A.zero A.zero
    rw [A.zero_add] at h
    rw [W26add] at h
    exact (left_eq_add.mp h)
  map_add' := f.map_add

lemma W26ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

lemma W26map0 {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := map_zero (W26hom f)
lemma W26mapadd {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
lemma W26mapsub {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := map_sub (W26hom f) x y

lemma W26mapcomp (F : ContraAbFunctor) {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B)
    (x : (F.obj C).Carrier) :
    (F.map (AbHom.comp g f)).toFun x = (F.map f).toFun ((F.map g).toFun x) := by
  rw [F.map_comp]; rfl

lemma W26mapid (F : ContraAbFunctor) (A : AbGrp) (x : (F.obj A).Carrier) :
    (F.map (AbHom.id A)).toFun x = x := by
  rw [F.map_id]; rfl

lemma W26rs (F : ContraAbFunctor) (A : AbGrp) (y : (F.obj zeroGrp).Carrier) :
    (F.map (AbHom.zero zeroGrp A)).toFun ((F.map (AbHom.zero A zeroGrp)).toFun y) = y := by
  have h1 : AbHom.comp (AbHom.zero A zeroGrp) (AbHom.zero zeroGrp A) = AbHom.id zeroGrp :=
    W26ext (fun x => rfl)
  rw [← W26mapcomp, h1, W26mapid]

lemma W26F0 (F : ContraAbFunctor) {A B : AbGrp} (x : (F.obj B).Carrier) :
    (F.map (AbHom.zero A B)).toFun x =
      (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp B)).toFun x) := by
  rw [← W26mapcomp]; rfl

/-! Part 1a -/

lemma W26_split {X Y : AbGrp} (r : AbHom X Y) (s : AbHom Y X)
    (hrs : ∀ y, r.toFun (s.toFun y) = y) :
    Nonempty (AbIso X (biproduct Y (kerSubgrp r))) := by
  have hk : ∀ x, r.toFun (x - s.toFun (r.toFun x)) = 0 := by
    intro x; rw [W26mapsub, hrs, sub_self]
  refine ⟨{ toHom := { toFun := fun x => (r.toFun x, ⟨x - s.toFun (r.toFun x), hk x⟩),
                       map_add := fun x y => ?_ },
            invHom := { toFun := fun p => s.toFun p.1 + p.2.1, map_add := fun p q => ?_ },
            left_inv := fun x => ?_, right_inv := fun p => ?_ }⟩
  · refine Prod.ext (W26mapadd r x y) (Subtype.ext ?_)
    show x + y - s.toFun (r.toFun (x + y)) =
      (x - s.toFun (r.toFun x)) + (y - s.toFun (r.toFun y))
    rw [W26mapadd r, W26mapadd s]; abel
  · show s.toFun (p.1 + q.1) + (p.2.1 + q.2.1) = (s.toFun p.1 + p.2.1) + (s.toFun q.1 + q.2.1)
    rw [W26mapadd s]; abel
  · show s.toFun (r.toFun x) + (x - s.toFun (r.toFun x)) = x
    abel
  · obtain ⟨y, k, hk'⟩ := p
    have hrk : r.toFun k = 0 := hk'
    refine Prod.ext ?_ (Subtype.ext ?_)
    · show r.toFun (s.toFun y + k) = y
      rw [W26mapadd, hrs, hrk, add_zero]
    · show s.toFun y + k - s.toFun (r.toFun (s.toFun y + k)) = k
      rw [W26mapadd r, hrs, hrk, add_zero]; abel

lemma W26_p1a (F : ContraAbFunctor) (A : AbGrp) :
    Nonempty (AbIso (F.obj A) (biproduct (F.obj zeroGrp) (cr1 F A))) :=
  W26_split (F.map (AbHom.zero zeroGrp A)) (F.map (AbHom.zero A zeroGrp)) (W26rs F A)

/-! Part 1b -/

lemma W26_p1b (F : ContraAbFunctor) :
    IsConstantContra F ↔ ∀ A : AbGrp, IsTrivialAb (cr1 F A) := by
  constructor
  · intro hF A x
    obtain ⟨x, hx⟩ := x
    have hx' : (F.map (AbHom.zero zeroGrp A)).toFun x = 0 := hx
    apply Subtype.ext
    show x = 0
    calc x = (F.map (AbHom.id A)).toFun x := (W26mapid F A x).symm
      _ = (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp A)).toFun x) := by
          rw [hF (AbHom.id A)]; rfl
      _ = 0 := by rw [hx', W26map0]
  · intro h A B f
    apply W26ext
    intro y
    have key : ∀ x : (F.obj A).Carrier,
        x = (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp A)).toFun x) := by
      intro x
      have hk : (F.map (AbHom.zero zeroGrp A)).toFun
          (x - (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp A)).toFun x)) = 0 := by
        rw [W26mapsub, W26rs, sub_self]
      have h2 : x - (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp A)).toFun x)
          = 0 := congrArg Subtype.val (h A ⟨_, hk⟩)
      exact sub_eq_zero.mp h2
    have hcomp : AbHom.comp f (AbHom.zero zeroGrp A) = AbHom.zero zeroGrp B :=
      W26ext (fun u => W26map0 f)
    calc (F.map f).toFun y
        = (F.map (AbHom.zero A zeroGrp)).toFun
            ((F.map (AbHom.zero zeroGrp A)).toFun ((F.map f).toFun y)) := key _
      _ = (F.map (AbHom.zero A zeroGrp)).toFun
            ((F.map (AbHom.comp f (AbHom.zero zeroGrp A))).toFun y) := by rw [W26mapcomp]
      _ = (F.map (AbHom.zero A zeroGrp)).toFun ((F.map (AbHom.zero zeroGrp B)).toFun y) := by
          rw [hcomp]

/-! Part 1c -/

def W26p1 (A V : AbGrp) : AbHom (biproduct A V) A where
  toFun p := p.1
  map_add _ _ := rfl

def W26p2 (A V : AbGrp) : AbHom (biproduct A V) V where
  toFun p := p.2
  map_add _ _ := rfl

lemma W26_iso_c {X FA FV F0 : AbGrp} (L : AbHom X FA) (R : AbHom X FV) (P : AbHom FV X)
    (rV : AbHom FV F0) (rA : AbHom FA F0) (sA : AbHom F0 FA)
    (hRP : ∀ y, R.toFun (P.toFun y) = y)
    (hLP : ∀ y, L.toFun (P.toFun y) = sA.toFun (rV.toFun y))
    (hrR : ∀ x, rV.toFun (R.toFun x) = rA.toFun (L.toFun x)) :
    Nonempty (AbIso (kerSubgrp L) (biproduct (kerSubgrp rV) (interKerSubgrp L R))) := by
  have hx0 : ∀ x : (kerSubgrp L).Carrier, L.toFun x.1 = 0 := fun x => x.2
  have h1 : ∀ x : (kerSubgrp L).Carrier, rV.toFun (R.toFun x.1) = 0 := by
    intro x; rw [hrR, hx0 x]; exact W26map0 rA
  have h2 : ∀ x : (kerSubgrp L).Carrier, L.toFun (x.1 - P.toFun (R.toFun x.1)) = 0 := by
    intro x; rw [W26mapsub, hLP, h1 x, hx0 x, W26map0, sub_zero]
  have h3 : ∀ x : (kerSubgrp L).Carrier, R.toFun (x.1 - P.toFun (R.toFun x.1)) = 0 := by
    intro x; rw [W26mapsub, hRP, sub_self]
  have h4 : ∀ (y : (kerSubgrp rV).Carrier) (z : (interKerSubgrp L R).Carrier),
      L.toFun (P.toFun y.1 + z.1) = 0 := by
    intro y z
    have hy : rV.toFun y.1 = 0 := y.2
    have hz : L.toFun z.1 = 0 := z.2.1
    rw [W26mapadd, hLP, hy, hz, W26map0, add_zero]
  refine ⟨{ toHom := { toFun := fun x => (⟨R.toFun x.1, h1 x⟩,
                                          ⟨x.1 - P.toFun (R.toFun x.1), h2 x, h3 x⟩),
                       map_add := fun x y => ?_ },
            invHom := { toFun := fun p => ⟨P.toFun p.1.1 + p.2.1, h4 p.1 p.2⟩,
                        map_add := fun p q => ?_ },
            left_inv := fun x => ?_, right_inv := fun p => ?_ }⟩
  · refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show R.toFun (x.1 + y.1) = R.toFun x.1 + R.toFun y.1
      exact W26mapadd R _ _
    · show x.1 + y.1 - P.toFun (R.toFun (x.1 + y.1)) =
        (x.1 - P.toFun (R.toFun x.1)) + (y.1 - P.toFun (R.toFun y.1))
      rw [W26mapadd R, W26mapadd P]; abel
  · apply Subtype.ext
    show P.toFun (p.1.1 + q.1.1) + (p.2.1 + q.2.1) =
      (P.toFun p.1.1 + p.2.1) + (P.toFun q.1.1 + q.2.1)
    rw [W26mapadd P]; abel
  · apply Subtype.ext
    show P.toFun (R.toFun x.1) + (x.1 - P.toFun (R.toFun x.1)) = x.1
    abel
  · obtain ⟨⟨y, hy⟩, ⟨z, hz1, hz2⟩⟩ := p
    have hz2' : R.toFun z = 0 := hz2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show R.toFun (P.toFun y + z) = y
      rw [W26mapadd, hRP, hz2', add_zero]
    · show P.toFun y + z - P.toFun (R.toFun (P.toFun y + z)) = z
      rw [W26mapadd R, hRP, hz2', add_zero]; abel

lemma W26_p1c (F : ContraAbFunctor) (A V : AbGrp) :
    Nonempty (AbIso (dirDeriv F A V) (biproduct (cr1 F V) (cr2 F A V))) := by
  refine W26_iso_c (F.map (biproductInl A V)) (F.map (biproductInr A V)) (F.map (W26p2 A V))
    (F.map (AbHom.zero zeroGrp V)) (F.map (AbHom.zero zeroGrp A)) (F.map (AbHom.zero A zeroGrp))
    (fun y => ?_) (fun y => ?_) (fun x => ?_)
  · rw [← W26mapcomp]; exact W26mapid F V y
  · rw [← W26mapcomp]; exact W26F0 F y
  · rw [← W26mapcomp, ← W26mapcomp]; rfl

/-! Part 1d -/

def W26pair {A B C : AbGrp} (f : AbHom A B) (g : AbHom A C) : AbHom A (biproduct B C) where
  toFun a := (f.toFun a, g.toFun a)
  map_add x y := Prod.ext (f.map_add x y) (g.map_add x y)

def W26sum (B : AbGrp) : AbHom (biproduct B B) B where
  toFun p := B.add p.1 p.2
  map_add x y := by
    show (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2)
    abel

lemma W26_idsplit (A B : AbGrp) :
    AbHom.add (AbHom.comp (biproductInl A B) (W26p1 A B))
      (AbHom.comp (biproductInr A B) (W26p2 A B)) = AbHom.id (biproduct A B) :=
  W26ext (fun x => Prod.ext (add_zero x.1) (zero_add x.2))

lemma W26_suml (B : AbGrp) : AbHom.comp (W26sum B) (biproductInl B B) = AbHom.id B :=
  W26ext (fun b => add_zero b)

lemma W26_sumr (B : AbGrp) : AbHom.comp (W26sum B) (biproductInr B B) = AbHom.id B :=
  W26ext (fun b => zero_add b)

lemma W26_decomp (F : ContraAbFunctor) (hred : IsReducedContra F)
    (h : ∀ A B : AbGrp, IsTrivialAb (cr2 F A B)) (A B : AbGrp)
    (y : (F.obj (biproduct A B)).Carrier) :
    y = (F.map (W26p1 A B)).toFun ((F.map (biproductInl A B)).toFun y) +
        (F.map (W26p2 A B)).toFun ((F.map (biproductInr A B)).toFun y) := by
  have hzAB : ∀ (X Y : AbGrp) (z : (F.obj Y).Carrier), (F.map (AbHom.zero X Y)).toFun z = 0 := by
    intro X Y z
    rw [W26F0, hred ((F.map (AbHom.zero zeroGrp Y)).toFun z)]
    exact W26map0 _
  have hL : (F.map (biproductInl A B)).toFun
      (y - (F.map (W26p1 A B)).toFun ((F.map (biproductInl A B)).toFun y)
         - (F.map (W26p2 A B)).toFun ((F.map (biproductInr A B)).toFun y)) = 0 := by
    rw [W26mapsub, W26mapsub, ← W26mapcomp F (W26p1 A B) (biproductInl A B),
      ← W26mapcomp F (W26p2 A B) (biproductInl A B),
      show AbHom.comp (W26p1 A B) (biproductInl A B) = AbHom.id A from rfl,
      show AbHom.comp (W26p2 A B) (biproductInl A B) = AbHom.zero A B from rfl,
      W26mapid, hzAB, sub_self, sub_zero]
  have hR : (F.map (biproductInr A B)).toFun
      (y - (F.map (W26p1 A B)).toFun ((F.map (biproductInl A B)).toFun y)
         - (F.map (W26p2 A B)).toFun ((F.map (biproductInr A B)).toFun y)) = 0 := by
    rw [W26mapsub, W26mapsub, ← W26mapcomp F (W26p1 A B) (biproductInr A B),
      ← W26mapcomp F (W26p2 A B) (biproductInr A B),
      show AbHom.comp (W26p1 A B) (biproductInr A B) = AbHom.zero B A from rfl,
      show AbHom.comp (W26p2 A B) (biproductInr A B) = AbHom.id B from rfl,
      W26mapid, hzAB, sub_zero, sub_self]
  have he : y - (F.map (W26p1 A B)).toFun ((F.map (biproductInl A B)).toFun y)
      - (F.map (W26p2 A B)).toFun ((F.map (biproductInr A B)).toFun y) = 0 :=
    congrArg Subtype.val (h A B ⟨_, hL, hR⟩)
  rw [sub_sub, sub_eq_zero] at he
  exact he

lemma W26_p1d (F : ContraAbFunctor) (hred : IsReducedContra F) :
    IsAdditiveContra F ↔ ∀ A B : AbGrp, IsTrivialAb (cr2 F A B) := by
  constructor
  · intro hadd A B x
    obtain ⟨x, h1, h2⟩ := x
    have h1' : (F.map (biproductInl A B)).toFun x = 0 := h1
    have h2' : (F.map (biproductInr A B)).toFun x = 0 := h2
    apply Subtype.ext
    show x = 0
    calc x = (F.map (AbHom.id (biproduct A B))).toFun x := (W26mapid F _ x).symm
      _ = (F.map (AbHom.add (AbHom.comp (biproductInl A B) (W26p1 A B))
            (AbHom.comp (biproductInr A B) (W26p2 A B)))).toFun x := by rw [W26_idsplit]
      _ = (F.map (AbHom.comp (biproductInl A B) (W26p1 A B))).toFun x +
          (F.map (AbHom.comp (biproductInr A B) (W26p2 A B))).toFun x :=
            congrArg (fun φ => AbHom.toFun φ x) (hadd _ _)
      _ = 0 := by rw [W26mapcomp, W26mapcomp, h1', h2', W26map0, W26map0, add_zero]
  · intro h A B f g
    apply W26ext
    intro x
    have hy : (F.map (W26sum B)).toFun x =
        (F.map (W26p1 B B)).toFun x + (F.map (W26p2 B B)).toFun x := by
      have hd := W26_decomp F hred h B B ((F.map (W26sum B)).toFun x)
      rw [← W26mapcomp F (W26sum B) (biproductInl B B) x,
        ← W26mapcomp F (W26sum B) (biproductInr B B) x, W26_suml, W26_sumr] at hd
      simpa only [W26mapid] using hd
    show (F.map (AbHom.add f g)).toFun x = (F.map f).toFun x + (F.map g).toFun x
    calc (F.map (AbHom.add f g)).toFun x
        = (F.map (W26pair f g)).toFun ((F.map (W26sum B)).toFun x) := by
          rw [← W26mapcomp]; rfl
      _ = (F.map (W26pair f g)).toFun
            ((F.map (W26p1 B B)).toFun x + (F.map (W26p2 B B)).toFun x) := by
          rw [hy]
      _ = (F.map f).toFun x + (F.map g).toFun x := by
          rw [W26mapadd, ← W26mapcomp, ← W26mapcomp]; rfl

/-! Part 1e, 1f, 1g -/

lemma W26_p1e (K A : AbGrp) : IsTrivialAb (cr1 (constContra K) A) :=
  fun x => Subtype.ext x.2

lemma W26_p1f : IsNontrivialAb (cr1 dualIntFunctor intGrp) ∧
    ∀ A B : AbGrp, IsTrivialAb (cr2 dualIntFunctor A B) := by
  constructor
  · refine ⟨⟨AbHom.id intGrp, rfl⟩, fun h => ?_⟩
    have h2 : (1 : Int) = 0 := congrArg (fun φ => AbHom.toFun φ.1 (1 : Int)) h
    exact absurd h2 (by decide)
  · intro A B x
    obtain ⟨φ, h1, h2⟩ := x
    apply Subtype.ext
    apply W26ext
    intro p
    obtain ⟨a, b⟩ := p
    show AbHom.toFun φ (a, b) = 0
    have e1 : AbHom.toFun φ (a, B.zero) = 0 := congrArg (fun ψ => AbHom.toFun ψ a) h1
    have e2 : AbHom.toFun φ (A.zero, b) = 0 := congrArg (fun ψ => AbHom.toFun ψ b) h2
    have hab : ((a, b) : (biproduct A B).Carrier) = (biproduct A B).add (a, B.zero) (A.zero, b) :=
      Prod.ext (add_zero a).symm (zero_add b).symm
    calc AbHom.toFun φ (a, b)
        = AbHom.toFun φ ((biproduct A B).add (a, B.zero) (A.zero, b)) := congrArg _ hab
      _ = AbHom.toFun φ (a, B.zero) + AbHom.toFun φ (A.zero, b) := AbHom.map_add φ _ _
      _ = 0 := by rw [e1, e2, add_zero]

lemma W26bext {A : AbGrp} {β γ : BilinInt A} (h : ∀ x y, β.eval x y = γ.eval x y) : β = γ := by
  cases β; cases γ; congr; funext x y; exact h x y

def W26beta : BilinInt (biproduct intGrp intGrp) where
  eval x y := Int.mul x.1 y.2
  add_left x y z := Int.add_mul x.1 y.1 z.2
  add_right x y z := Int.mul_add x.1 y.2 z.2

lemma W26_cr3_aux {A B C : AbGrp} (β : BilinInt (biproduct (biproduct A B) C))
    (tAB : ∀ (a : A.Carrier) (b : B.Carrier) (a' : A.Carrier) (b' : B.Carrier),
      β.eval ((a, b), C.zero) ((a', b'), C.zero) = 0)
    (tAC : ∀ (a : A.Carrier) (c : C.Carrier) (a' : A.Carrier) (c' : C.Carrier),
      β.eval ((a, B.zero), c) ((a', B.zero), c') = 0)
    (tBC : ∀ (b : B.Carrier) (c : C.Carrier) (b' : B.Carrier) (c' : C.Carrier),
      β.eval ((A.zero, b), c) ((A.zero, b'), c') = 0)
    (x y : (biproduct (biproduct A B) C).Carrier) : β.eval x y = 0 := by
  obtain ⟨⟨a, b⟩, c⟩ := x
  obtain ⟨⟨a', b'⟩, c'⟩ := y
  obtain ⟨ea, hea⟩ : ∃ e : (biproduct (biproduct A B) C).Carrier, e = ((a, B.zero), C.zero) :=
    ⟨_, rfl⟩
  obtain ⟨eb, heb⟩ : ∃ e : (biproduct (biproduct A B) C).Carrier, e = ((A.zero, b), C.zero) :=
    ⟨_, rfl⟩
  obtain ⟨ec, hec⟩ : ∃ e : (biproduct (biproduct A B) C).Carrier, e = ((A.zero, B.zero), c) :=
    ⟨_, rfl⟩
  obtain ⟨fa, hfa⟩ : ∃ e : (biproduct (biproduct A B) C).Carrier, e = ((a', B.zero), C.zero) :=
    ⟨_, rfl⟩
  obtain ⟨fb, hfb⟩ : ∃ e : (biproduct (biproduct A B) C).Carrier, e = ((A.zero, b'), C.zero) :=
    ⟨_, rfl⟩
  obtain ⟨fc, hfc⟩ : ∃ e : (biproduct (biproduct A B) C).Carrier, e = ((A.zero, B.zero), c') :=
    ⟨_, rfl⟩
  have hx : (((a, b), c) : (biproduct (biproduct A B) C).Carrier) =
      (biproduct (biproduct A B) C).add ((biproduct (biproduct A B) C).add ea eb) ec := by
    subst hea heb hec
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show a = a + 0 + 0
      rw [add_zero, add_zero]
    · show b = 0 + b + 0
      rw [zero_add, add_zero]
    · show c = 0 + 0 + c
      rw [zero_add, zero_add]
  have hy : (((a', b'), c') : (biproduct (biproduct A B) C).Carrier) =
      (biproduct (biproduct A B) C).add ((biproduct (biproduct A B) C).add fa fb) fc := by
    subst hfa hfb hfc
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show a' = a' + 0 + 0
      rw [add_zero, add_zero]
    · show b' = 0 + b' + 0
      rw [zero_add, add_zero]
    · show c' = 0 + 0 + c'
      rw [zero_add, zero_add]
  have t1 : β.eval ea fa = 0 := by subst hea hfa; exact tAB a B.zero a' B.zero
  have t2 : β.eval ea fb = 0 := by subst hea hfb; exact tAB a B.zero A.zero b'
  have t3 : β.eval ea fc = 0 := by subst hea hfc; exact tAC a C.zero A.zero c'
  have t4 : β.eval eb fa = 0 := by subst heb hfa; exact tAB A.zero b a' B.zero
  have t5 : β.eval eb fb = 0 := by subst heb hfb; exact tAB A.zero b A.zero b'
  have t6 : β.eval eb fc = 0 := by subst heb hfc; exact tBC b C.zero B.zero c'
  have t7 : β.eval ec fa = 0 := by subst hec hfa; exact tAC A.zero c a' C.zero
  have t8 : β.eval ec fb = 0 := by subst hec hfb; exact tBC B.zero c b' C.zero
  have t9 : β.eval ec fc = 0 := by subst hec hfc; exact tAC A.zero c A.zero c'
  rw [hx, hy, BilinInt.add_left, BilinInt.add_left, BilinInt.add_right, BilinInt.add_right,
    BilinInt.add_right, BilinInt.add_right, BilinInt.add_right, BilinInt.add_right]
  omega

lemma W26_cr3 (A B C : AbGrp) : IsTrivialAb (cr3 bilinIntFunctor A B C) := by
  intro x
  obtain ⟨β, hAB, hAC, hBC⟩ := x
  apply Subtype.ext
  apply W26bext
  intro x y
  exact W26_cr3_aux β
    (fun a b a' b' =>
      congrArg (fun (γ : BilinInt (biproduct A B)) => γ.eval (a, b) (a', b')) hAB)
    (fun a c a' c' =>
      congrArg (fun (γ : BilinInt (biproduct A C)) => γ.eval (a, c) (a', c')) hAC)
    (fun b c b' c' =>
      congrArg (fun (γ : BilinInt (biproduct B C)) => γ.eval (b, c) (b', c')) hBC) x y

lemma W26_p1g : IsNontrivialAb (cr2 bilinIntFunctor intGrp intGrp) ∧
    ∀ A B C : AbGrp, IsTrivialAb (cr3 bilinIntFunctor A B C) := by
  refine ⟨⟨⟨W26beta, W26bext (fun x y => Int.mul_zero x), W26bext (fun x y => Int.zero_mul y)⟩,
    fun h => ?_⟩, W26_cr3⟩
  have h3 : (1 : Int) = 0 :=
    congrArg (fun γ => BilinInt.eval γ.1 ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int))) h
  exact absurd h3 (by decide)

/-! Part 2 -/

lemma W26_p2a (T : DeltaFunctor) {A B C : AbGrp} (ses : ShortExactSeq A B C) :
    (∀ c : ((T.obj 0).obj C).Carrier,
        ∃ b : ((T.obj 0).obj B).Carrier, ((T.obj 0).map ses.p).toFun b = c) ↔
      (∀ c : ((T.obj 0).obj C).Carrier,
        (T.delta 0 ses).toFun c = ((T.obj 1).obj A).zero) :=
  ⟨fun h c => (T.exact_right 0 ses c).mpr (h c), fun h c => (T.exact_right 0 ses c).mp (h c)⟩

lemma W26_p2b (T : DeltaFunctor) (A : AbGrp) (hA : IsTrivialAb ((T.obj 1).obj A)) {B C : AbGrp}
    (ses : ShortExactSeq A B C) (c : ((T.obj 0).obj C).Carrier) :
    ∃ b : ((T.obj 0).obj B).Carrier, ((T.obj 0).map ses.p).toFun b = c :=
  (T.exact_right 0 ses c).mp (hA _)

lemma W26_p2c (T : DeltaFunctor) {A I Q : AbGrp} (ses : ShortExactSeq A I Q)
    (hI : IsTrivialAb ((T.obj 1).obj I)) :
    (∀ a : ((T.obj 1).obj A).Carrier,
        ∃ q : ((T.obj 0).obj Q).Carrier, (T.delta 0 ses).toFun q = a) ∧
      (∀ q : ((T.obj 0).obj Q).Carrier,
        (T.delta 0 ses).toFun q = ((T.obj 1).obj A).zero ↔
          ∃ x : ((T.obj 0).obj I).Carrier, ((T.obj 0).map ses.p).toFun x = q) :=
  ⟨fun a => (T.exact_left 0 ses a).mp (hI _), fun q => T.exact_right 0 ses q⟩

lemma W26_p2d (T : DeltaFunctor) (n : Nat) {A I Q : AbGrp} (ses : ShortExactSeq A I Q)
    (h1 : IsTrivialAb ((T.obj n).obj I)) (h2 : IsTrivialAb ((T.obj (n + 1)).obj I)) :
    (∀ q₁ q₂ : ((T.obj n).obj Q).Carrier,
        (T.delta n ses).toFun q₁ = (T.delta n ses).toFun q₂ → q₁ = q₂) ∧
      (∀ a : ((T.obj (n + 1)).obj A).Carrier,
        ∃ q : ((T.obj n).obj Q).Carrier, (T.delta n ses).toFun q = a) := by
  refine ⟨fun q₁ q₂ hq => ?_, fun a => (T.exact_left n ses a).mp (h2 _)⟩
  have h0 : (T.delta n ses).toFun (q₁ - q₂) = 0 := by rw [W26mapsub, hq, sub_self]
  obtain ⟨b, hb⟩ := (T.exact_right n ses (q₁ - q₂)).mp h0
  have hb0 : b = 0 := h1 b
  rw [hb0, W26map0] at hb
  exact sub_eq_zero.mp hb.symm

/-! Part 3 -/

lemma W26tt {A : AbGrp} (x : (twoTorsionGrp A).Carrier) : x.1 + x.1 = 0 := x.2

lemma W26t0mem {A B : AbGrp} (f : AbHom A B) (x : (twoTorsionGrp A).Carrier) :
    f.toFun x.1 + f.toFun x.1 = 0 := by
  rw [← W26mapadd, W26tt x, W26map0]

def W26t0map {A B : AbGrp} (f : AbHom A B) : AbHom (twoTorsionGrp A) (twoTorsionGrp B) where
  toFun x := ⟨f.toFun x.1, W26t0mem f x⟩
  map_add x y := Subtype.ext (f.map_add x.1 y.1)

def W26T0 : AddFunctor where
  obj := twoTorsionGrp
  map f := W26t0map f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add_hom _ _ := rfl

lemma W26mk_eq {A : AbGrp} {x y : A.Carrier} :
    Quotient.mk (modTwoSetoid A) x = Quotient.mk (modTwoSetoid A) y ↔
      ∃ z : A.Carrier, x - y = z + z :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def W26t1map {A B : AbGrp} (f : AbHom A B) : AbHom (modTwoGrp A) (modTwoGrp B) where
  toFun := Quotient.lift (fun a => Quotient.mk (modTwoSetoid B) (f.toFun a)) (fun x y hxy => by
    obtain ⟨z, hz⟩ := hxy
    have hz' : x - y = z + z := hz
    refine W26mk_eq.mpr ⟨f.toFun z, ?_⟩
    rw [← W26mapsub, ← W26mapadd, hz'])
  map_add x y := Quotient.inductionOn₂ x y (fun a b =>
    congrArg (Quotient.mk (modTwoSetoid B)) (f.map_add a b))

def W26T1 : AddFunctor where
  obj := modTwoGrp
  map f := W26t1map f
  map_id _ := W26ext (fun q => Quotient.inductionOn q (fun _ => rfl))
  map_comp _ _ := W26ext (fun q => Quotient.inductionOn q (fun _ => rfl))
  map_add_hom _ _ := W26ext (fun q => Quotient.inductionOn q (fun _ => rfl))

def W26Tz : AddFunctor where
  obj _ := zeroGrp
  map _ := AbHom.id zeroGrp
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add_hom _ _ := W26ext (fun _ => rfl)

def W26T : Nat → AddFunctor
  | 0 => W26T0
  | 1 => W26T1
  | _ + 2 => W26Tz

noncomputable def W26lift {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : C.Carrier) :
    B.Carrier :=
  Classical.choose (ses.p_surj c)

lemma W26lift_spec {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : C.Carrier) :
    ses.p.toFun (W26lift ses c) = c :=
  Classical.choose_spec (ses.p_surj c)

lemma W26dmem {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : (twoTorsionGrp C).Carrier) :
    ∃ a, ses.i.toFun a = W26lift ses c.1 + W26lift ses c.1 := by
  apply (ses.exact _).mp
  show ses.p.toFun (W26lift ses c.1 + W26lift ses c.1) = 0
  rw [W26mapadd, W26lift_spec]
  exact W26tt c

noncomputable def W26dval {A B C : AbGrp} (ses : ShortExactSeq A B C)
    (c : (twoTorsionGrp C).Carrier) : A.Carrier :=
  Classical.choose (W26dmem ses c)

lemma W26dval_spec {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : (twoTorsionGrp C).Carrier) :
    ses.i.toFun (W26dval ses c) = W26lift ses c.1 + W26lift ses c.1 :=
  Classical.choose_spec (W26dmem ses c)

lemma W26dkey {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : (twoTorsionGrp C).Carrier)
    (b : B.Carrier) (a : A.Carrier) (hb : ses.p.toFun b = c.1) (ha : ses.i.toFun a = b + b) :
    Quotient.mk (modTwoSetoid A) (W26dval ses c) = Quotient.mk (modTwoSetoid A) a := by
  have hk : ses.p.toFun (W26lift ses c.1 - b) = 0 := by
    rw [W26mapsub, W26lift_spec, hb, sub_self]
  obtain ⟨a', ha'⟩ := (ses.exact (W26lift ses c.1 - b)).mp hk
  apply W26mk_eq.mpr
  refine ⟨a', ?_⟩
  apply ses.i_inj
  rw [W26mapsub, W26mapadd, W26dval_spec, ha, ha']
  abel

noncomputable def W26d0 {A B C : AbGrp} (ses : ShortExactSeq A B C) :
    AbHom (twoTorsionGrp C) (modTwoGrp A) where
  toFun c := Quotient.mk (modTwoSetoid A) (W26dval ses c)
  map_add c c' := by
    show Quotient.mk (modTwoSetoid A) (W26dval ses ((twoTorsionGrp C).add c c')) =
      Quotient.mk (modTwoSetoid A) (A.add (W26dval ses c) (W26dval ses c'))
    apply W26dkey ses _ (W26lift ses c.1 + W26lift ses c'.1)
    · show ses.p.toFun (W26lift ses c.1 + W26lift ses c'.1) = c.1 + c'.1
      rw [W26mapadd, W26lift_spec, W26lift_spec]
    · show ses.i.toFun (W26dval ses c + W26dval ses c') = _
      rw [W26mapadd, W26dval_spec, W26dval_spec]
      abel

noncomputable def W26delta (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C) :
    AbHom ((W26T n).obj C) ((W26T (n + 1)).obj A) :=
  match n with
  | 0 => W26d0 ses
  | 1 => AbHom.zero _ _
  | _ + 2 => AbHom.zero _ _

lemma W26_lez {A B C : AbGrp} (ses : ShortExactSeq A B C) (a₁ a₂ : (twoTorsionGrp A).Carrier)
    (h : (W26t0map ses.i).toFun a₁ = (W26t0map ses.i).toFun a₂) : a₁ = a₂ :=
  Subtype.ext (ses.i_inj _ _ (congrArg Subtype.val h))

lemma W26_em0 {A B C : AbGrp} (ses : ShortExactSeq A B C) (b : (twoTorsionGrp B).Carrier) :
    (W26t0map ses.p).toFun b = (twoTorsionGrp C).zero ↔
      ∃ a, (W26t0map ses.i).toFun a = b := by
  constructor
  · intro h
    have h' : ses.p.toFun b.1 = C.zero := congrArg Subtype.val h
    obtain ⟨a, ha⟩ := (ses.exact b.1).mp h'
    have ha2 : a + a = 0 := by
      apply ses.i_inj
      rw [W26mapadd, ha, W26tt b, W26map0]
    exact ⟨⟨a, ha2⟩, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    apply Subtype.ext
    show ses.p.toFun (ses.i.toFun a.1) = C.zero
    exact (ses.exact _).mpr ⟨a.1, rfl⟩

lemma W26_em1 {A B C : AbGrp} (ses : ShortExactSeq A B C) (b : (modTwoGrp B).Carrier) :
    (W26t1map ses.p).toFun b = (modTwoGrp C).zero ↔
      ∃ a, (W26t1map ses.i).toFun a = b := by
  refine Quotient.inductionOn b (fun x => ?_)
  constructor
  · intro h
    have h' : Quotient.mk (modTwoSetoid C) (ses.p.toFun x) = Quotient.mk (modTwoSetoid C) 0 := h
    obtain ⟨z, hz⟩ := W26mk_eq.mp h'
    obtain ⟨y, hy⟩ := ses.p_surj z
    have hk : ses.p.toFun (x - (y + y)) = 0 := by
      rw [W26mapsub, W26mapadd, hy, ← hz, sub_zero, sub_self]
    obtain ⟨a, ha⟩ := (ses.exact (x - (y + y))).mp hk
    refine ⟨Quotient.mk (modTwoSetoid A) a, ?_⟩
    show Quotient.mk (modTwoSetoid B) (ses.i.toFun a) = Quotient.mk (modTwoSetoid B) x
    refine W26mk_eq.mpr ⟨-y, ?_⟩
    rw [ha]; abel
  · rintro ⟨q, hq⟩
    revert hq
    refine Quotient.inductionOn q (fun a ha => ?_)
    have ha' : Quotient.mk (modTwoSetoid B) (ses.i.toFun a) = Quotient.mk (modTwoSetoid B) x := ha
    obtain ⟨z, hz⟩ := W26mk_eq.mp ha'
    have hpa : ses.p.toFun (ses.i.toFun a) = 0 := (ses.exact _).mpr ⟨a, rfl⟩
    have hx : x = ses.i.toFun a - (z + z) := by rw [← hz]; abel
    show Quotient.mk (modTwoSetoid C) (ses.p.toFun x) = Quotient.mk (modTwoSetoid C) 0
    refine W26mk_eq.mpr ⟨-(ses.p.toFun z), ?_⟩
    rw [hx, W26mapsub, W26mapadd, hpa]
    abel

lemma W26_em (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C)
    (b : ((W26T n).obj B).Carrier) :
    ((W26T n).map ses.p).toFun b = ((W26T n).obj C).zero ↔
      ∃ a, ((W26T n).map ses.i).toFun a = b :=
  match n, b with
  | 0, b => W26_em0 ses b
  | 1, b => W26_em1 ses b
  | _ + 2, b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩

lemma W26_er0 {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : (twoTorsionGrp C).Carrier) :
    (W26d0 ses).toFun c = (modTwoGrp A).zero ↔
      ∃ b : (twoTorsionGrp B).Carrier, (W26t0map ses.p).toFun b = c := by
  constructor
  · intro h
    have h' : Quotient.mk (modTwoSetoid A) (W26dval ses c) = Quotient.mk (modTwoSetoid A) 0 := h
    obtain ⟨z, hz⟩ := W26mk_eq.mp h'
    rw [sub_zero] at hz
    have e := W26dval_spec ses c
    rw [hz, W26mapadd] at e
    have hmem : (W26lift ses c.1 - ses.i.toFun z) + (W26lift ses c.1 - ses.i.toFun z) = 0 := by
      calc (W26lift ses c.1 - ses.i.toFun z) + (W26lift ses c.1 - ses.i.toFun z)
          = (W26lift ses c.1 + W26lift ses c.1) - (ses.i.toFun z + ses.i.toFun z) := by abel
        _ = 0 := by rw [e, sub_self]
    have hpi : ses.p.toFun (ses.i.toFun z) = 0 := (ses.exact _).mpr ⟨z, rfl⟩
    refine ⟨⟨W26lift ses c.1 - ses.i.toFun z, hmem⟩, ?_⟩
    apply Subtype.ext
    show ses.p.toFun (W26lift ses c.1 - ses.i.toFun z) = c.1
    rw [W26mapsub, W26lift_spec, hpi, sub_zero]
  · rintro ⟨b, hb⟩
    have hb' : ses.p.toFun b.1 = c.1 := congrArg Subtype.val hb
    have hi0 : ses.i.toFun 0 = b.1 + b.1 := by rw [W26tt b, W26map0]
    exact W26dkey ses c b.1 0 hb' hi0

lemma W26_er1 {A B C : AbGrp} (ses : ShortExactSeq A B C) (c : (modTwoGrp C).Carrier) :
    ∃ b : (modTwoGrp B).Carrier, (W26t1map ses.p).toFun b = c := by
  refine Quotient.inductionOn c (fun x => ?_)
  obtain ⟨b, hb⟩ := ses.p_surj x
  exact ⟨Quotient.mk (modTwoSetoid B) b, congrArg (Quotient.mk (modTwoSetoid C)) hb⟩

lemma W26_er (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C)
    (c : ((W26T n).obj C).Carrier) :
    (W26delta n ses).toFun c = ((W26T (n + 1)).obj A).zero ↔
      ∃ b, ((W26T n).map ses.p).toFun b = c :=
  match n, c with
  | 0, c => W26_er0 ses c
  | 1, c => ⟨fun _ => W26_er1 ses c, fun _ => rfl⟩
  | _ + 2, c => ⟨fun _ => ⟨c, rfl⟩, fun _ => rfl⟩

lemma W26_el0 {A B C : AbGrp} (ses : ShortExactSeq A B C) (a : (modTwoGrp A).Carrier) :
    (W26t1map ses.i).toFun a = (modTwoGrp B).zero ↔
      ∃ c : (twoTorsionGrp C).Carrier, (W26d0 ses).toFun c = a := by
  refine Quotient.inductionOn a (fun x => ?_)
  constructor
  · intro h
    have h' : Quotient.mk (modTwoSetoid B) (ses.i.toFun x) = Quotient.mk (modTwoSetoid B) 0 := h
    obtain ⟨z, hz⟩ := W26mk_eq.mp h'
    rw [sub_zero] at hz
    have hzc : ses.p.toFun z + ses.p.toFun z = 0 := by
      rw [← W26mapadd, ← hz]
      exact (ses.exact _).mpr ⟨x, rfl⟩
    exact ⟨⟨ses.p.toFun z, hzc⟩, W26dkey ses ⟨ses.p.toFun z, hzc⟩ z x rfl hz⟩
  · rintro ⟨c, hc⟩
    have hc' : Quotient.mk (modTwoSetoid A) (W26dval ses c) = Quotient.mk (modTwoSetoid A) x := hc
    obtain ⟨z, hz⟩ := W26mk_eq.mp hc'
    have hx : x = W26dval ses c - (z + z) := by rw [← hz]; abel
    show Quotient.mk (modTwoSetoid B) (ses.i.toFun x) = Quotient.mk (modTwoSetoid B) 0
    refine W26mk_eq.mpr ⟨W26lift ses c.1 - ses.i.toFun z, ?_⟩
    rw [hx, W26mapsub, W26mapadd, W26dval_spec]
    abel

lemma W26_el (n : Nat) {A B C : AbGrp} (ses : ShortExactSeq A B C)
    (a : ((W26T (n + 1)).obj A).Carrier) :
    ((W26T (n + 1)).map ses.i).toFun a = ((W26T (n + 1)).obj B).zero ↔
      ∃ c, (W26delta n ses).toFun c = a :=
  match n, a with
  | 0, a => W26_el0 ses a
  | 1, _ => ⟨fun _ => ⟨Quotient.mk (modTwoSetoid C) C.zero, rfl⟩, fun _ => rfl⟩
  | _ + 2, _ => ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩

noncomputable def W26TT : DeltaFunctor where
  obj := W26T
  delta := @W26delta
  left_exact_zero := @W26_lez
  exact_mid := @W26_em
  exact_right := @W26_er
  exact_left := @W26_el

def W26I (x : intGrp.Carrier) : Int := x

lemma W26_p3 : ∃ T : DeltaFunctor,
      (∀ A : AbGrp, (T.obj 0).obj A = twoTorsionGrp A ∧ (T.obj 1).obj A = modTwoGrp A) ∧
      (∃ c : ((T.obj 0).obj zmod2Grp).Carrier,
        (T.delta 0 doubleIntSES).toFun c ≠ ((T.obj 1).obj intGrp).zero) ∧
      (IsNontrivialAb zmod3Grp ∧ IsTrivialAb ((T.obj 1).obj zmod3Grp)) := by
  refine ⟨W26TT, fun A => ⟨rfl, rfl⟩, ⟨⟨true, rfl⟩, ?_⟩, ⟨⟨1, by decide⟩, ?_⟩, ?_⟩
  · intro h
    have h1 : (W26d0 doubleIntSES).toFun ⟨true, rfl⟩ =
        Quotient.mk (modTwoSetoid intGrp) (1 : Int) :=
      W26dkey doubleIntSES ⟨true, rfl⟩ (1 : Int) (1 : Int) rfl rfl
    have h2 : Quotient.mk (modTwoSetoid intGrp) (1 : Int) =
        Quotient.mk (modTwoSetoid intGrp) intGrp.zero := h1.symm.trans h
    obtain ⟨z, hz⟩ := Quotient.exact h2
    have hz' : (1 : Int) + -0 = W26I z + W26I z := hz
    omega
  · intro h
    exact absurd (congrArg Fin.val h) (by decide)
  · intro q
    refine Quotient.inductionOn q (fun x => ?_)
    apply Quotient.sound
    refine ⟨zmod3Grp.add x x, ?_⟩
    obtain ⟨x, hx⟩ := x
    apply Fin.ext
    show (x + (3 - 0) % 3) % 3 = ((x + x) % 3 + (x + x) % 3) % 3
    omega

theorem OMA.solution : type_of% @OMA.S_mo_311144.main :=
  ⟨W26_p1a, W26_p1b, W26_p1c, W26_p1d, W26_p1e, W26_p1f, W26_p1g, W26_p2a, W26_p2b, W26_p2c,
    W26_p2d, W26_p3⟩
