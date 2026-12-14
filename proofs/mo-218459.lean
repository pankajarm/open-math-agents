import OMAStatements.S_mo_218459
import Mathlib

namespace OMA.S_mo_218459

variable {G H : Type}

theorem AbGroup.addZero (A : AbGroup G) (x : G) : A.add x A.zero = x := by
  rw [A.add_comm]; exact A.zero_add x

theorem AbGroup.addRightNeg (A : AbGroup G) (x : G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm]; exact A.add_left_neg x

theorem AbGroup.addLeftCancel (A : AbGroup G) {x y z : G}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 : A.add (A.neg x) (A.add x y) = A.add (A.neg x) (A.add x z) := by rw [h]
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

theorem AbGroup.addRightCancel (A : AbGroup G) {x y z : G}
    (h : A.add y x = A.add z x) : y = z := by
  refine A.addLeftCancel (x := x) ?_
  rw [A.add_comm x y, A.add_comm x z]; exact h

theorem AbGroup.subAdd (A : AbGroup G) (x y : G) : A.add (A.sub x y) y = x := by
  show A.add (A.add x (A.neg y)) y = x
  rw [A.add_assoc, A.add_left_neg, A.addZero]

theorem AbGroup.subSelf (A : AbGroup G) (x : G) : A.sub x x = A.zero := A.addRightNeg x

theorem AbGroup.eqOfSubEqZero (A : AbGroup G) {x y : G} (h : A.sub x y = A.zero) : x = y := by
  have h2 := A.subAdd x y
  rw [h, A.zero_add] at h2
  exact h2.symm

theorem AbGroup.subSubCancel (A : AbGroup G) (x y : G) : A.sub x (A.sub x y) = y := by
  refine A.addRightCancel (x := A.sub x y) ?_
  rw [A.subAdd, A.add_comm y (A.sub x y), A.subAdd]

theorem AbHom.mapZero {A : AbGroup G} {B : AbGroup H} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  refine B.addLeftCancel (x := f.toFun A.zero) ?_
  rw [← f.map_add, A.zero_add, B.addZero]

theorem AbHom.mapNeg {A : AbGroup G} {B : AbGroup H} (f : AbHom A B) (x : G) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  refine B.addRightCancel (x := f.toFun x) ?_
  rw [← f.map_add, A.add_left_neg, f.mapZero, B.add_left_neg]

theorem AbHom.mapSub {A : AbGroup G} {B : AbGroup H} (f : AbHom A B) (x y : G) :
    f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  show f.toFun (A.add x (A.neg y)) = B.add (f.toFun x) (B.neg (f.toFun y))
  rw [f.map_add, f.mapNeg]

section Step

variable {A't At A''t B't Bt B''t Ct : Type}
    {A' : AbGroup A't} {A : AbGroup At} {A'' : AbGroup A''t}
    {B' : AbGroup B't} {B : AbGroup Bt} {B'' : AbGroup B''t} {C : AbGroup Ct}

theorem stepKey (D : InductionDiagram A' A A'' B' B B'' C)
    (hsurj : ∀ z : B''t, ∃ w : A''t, D.dGrad.toFun w = z) (y : Bt) :
    ∃ x : At, ∃ y' : B't, D.bot.incl.toFun y' = B.sub y (D.dCurr.toFun x) := by
  obtain ⟨w, hw⟩ := hsurj (D.bot.proj.toFun y)
  obtain ⟨x, hx⟩ := D.top.proj_surj w
  refine ⟨x, ?_⟩
  have hp : D.bot.proj.toFun (B.sub y (D.dCurr.toFun x)) = B''.zero := by
    rw [D.bot.proj.mapSub, D.comm_right, hx, hw, B''.subSelf]
  exact (D.bot.exact_mid _).1 hp

theorem exactCurr (D : InductionDiagram A' A A'' B' B B'' C)
    (hprev : ExactAt D.dPrev D.normPrev)
    (hsurj : ∀ z : B''t, ∃ w : A''t, D.dGrad.toFun w = z) :
    ExactAt D.dCurr D.norm := by
  intro y
  constructor
  · intro hy
    obtain ⟨x, y', hy'⟩ := stepKey D hsurj y
    have hn : D.normPrev.toFun y' = C.zero := by
      show D.norm.toFun (D.bot.incl.toFun y') = C.zero
      rw [hy', D.norm.mapSub, hy, D.weil_recip, C.subSelf]
    obtain ⟨x', hx'⟩ := (hprev y').1 hn
    refine ⟨A.add (D.top.incl.toFun x') x, ?_⟩
    rw [D.dCurr.map_add, D.comm_left, hx', hy', B.subAdd]
  · rintro ⟨x, rfl⟩
    exact D.weil_recip x

theorem injCurr (D : InductionDiagram A' A A'' B' B B'' C)
    (hpi : ∀ x y : A't, D.dPrev.toFun x = D.dPrev.toFun y → x = y)
    (hgi : ∀ w₁ w₂ : A''t, D.dGrad.toFun w₁ = D.dGrad.toFun w₂ → w₁ = w₂) :
    ∀ x y : At, D.dCurr.toFun x = D.dCurr.toFun y → x = y := by
  intro x y hxy
  have hd : D.dCurr.toFun (A.sub x y) = B.zero := by
    rw [D.dCurr.mapSub, hxy, B.subSelf]
  have h2 : D.dGrad.toFun (D.top.proj.toFun (A.sub x y)) = D.dGrad.toFun A''.zero := by
    rw [← D.comm_right, hd, D.bot.proj.mapZero, D.dGrad.mapZero]
  have h3 : D.top.proj.toFun (A.sub x y) = A''.zero := hgi _ _ h2
  obtain ⟨x', hx'⟩ := (D.top.exact_mid _).1 h3
  have h4 : D.dPrev.toFun x' = D.dPrev.toFun A'.zero := by
    refine D.bot.incl_inj _ _ ?_
    rw [← D.comm_left, hx', hd, D.dPrev.mapZero, D.bot.incl.mapZero]
  have h5 : x' = A'.zero := hpi _ _ h4
  have h6 : A.sub x y = A.zero := by rw [← hx', h5, D.top.incl.mapZero]
  exact A.eqOfSubEqZero h6

theorem preimEquiv (D : InductionDiagram A' A A'' B' B B'' C)
    (hgi : ∀ w₁ w₂ : A''t, D.dGrad.toFun w₁ = D.dGrad.toFun w₂ → w₁ = w₂) :
    ∀ y' : B't, (∃ x : At, D.dCurr.toFun x = D.bot.incl.toFun y') ↔
      (∃ x' : A't, D.dPrev.toFun x' = y') := by
  intro y'
  constructor
  · rintro ⟨x, hx⟩
    have h1 : D.bot.proj.toFun (D.bot.incl.toFun y') = B''.zero :=
      (D.bot.exact_mid _).2 ⟨y', rfl⟩
    have h2 : D.dGrad.toFun (D.top.proj.toFun x) = D.dGrad.toFun A''.zero := by
      rw [← D.comm_right, hx, h1, D.dGrad.mapZero]
    obtain ⟨x', hx'⟩ := (D.top.exact_mid _).1 (hgi _ _ h2)
    refine ⟨x', ?_⟩
    refine D.bot.incl_inj _ _ ?_
    rw [← D.comm_left, hx', hx]
  · rintro ⟨x', rfl⟩
    exact ⟨D.top.incl.toFun x', D.comm_left x'⟩

theorem part1 (D : InductionDiagram A' A A'' B' B B'' C) :
    (ExactAt D.dPrev D.normPrev →
        (∀ z : B''t, ∃ w : A''t, D.dGrad.toFun w = z) →
        ExactAt D.dCurr D.norm) ∧
      ((∀ x y : A't, D.dPrev.toFun x = D.dPrev.toFun y → x = y) →
        (∀ w₁ w₂ : A''t, D.dGrad.toFun w₁ = D.dGrad.toFun w₂ → w₁ = w₂) →
        (∀ x y : At, D.dCurr.toFun x = D.dCurr.toFun y → x = y)) ∧
      ((∀ z : B''t, ∃ w : A''t, D.dGrad.toFun w = z) →
        ∀ y : Bt, ∃ y' : B't, ∃ x : At, B.sub y (D.bot.incl.toFun y') = D.dCurr.toFun x) ∧
      ((∀ w₁ w₂ : A''t, D.dGrad.toFun w₁ = D.dGrad.toFun w₂ → w₁ = w₂) →
        ∀ y' : B't, (∃ x : At, D.dCurr.toFun x = D.bot.incl.toFun y') ↔
                    (∃ x' : A't, D.dPrev.toFun x' = y')) := by
  refine ⟨exactCurr D, injCurr D, ?_, preimEquiv D⟩
  intro hsurj y
  obtain ⟨x, y', hy'⟩ := stepKey D hsurj y
  exact ⟨y', x, by rw [hy', B.subSubCancel]⟩

end Step

section Filt

variable {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}

theorem filtExact (P : MerkurjevFiltration M D F) (n : Nat) :
    (∀ x : Mt, (P.Mfilt n).mem x → (P.boundary.toFun x = D.zero ↔ (P.Mfilt 0).mem x)) ∧
    (∀ y : Dt, (P.Dfilt n).mem y →
      (P.norm.toFun y = F.zero ↔ ∃ x : Mt, (P.Mfilt n).mem x ∧ P.boundary.toFun x = y)) := by
  induction n with
  | zero =>
    refine ⟨fun x hx => ⟨fun _ => hx, fun h => P.boundary_zero_M0 x h⟩, ?_⟩
    intro y hy
    constructor
    · intro h0
      have hy0 : y = D.zero := P.D0_exact y hy h0
      exact ⟨M.zero, (P.Mfilt 0).zero_mem, by rw [P.boundary.mapZero, hy0]⟩
    · rintro ⟨x, _, rfl⟩
      exact P.weil_recip x
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro x hx
      refine ⟨fun h0 => ?_, fun h => P.boundary_zero_M0 x h⟩
      have hmem : (P.Dfilt n).mem (P.boundary.toFun x) := by
        rw [h0]; exact (P.Dfilt n).zero_mem
      exact (ih1 x (P.prop46_4_inj n x hx hmem)).1 h0
    · intro y hy
      constructor
      · intro h0
        obtain ⟨x, hxm, hxd⟩ := P.prop46_4_surj n y hy
        have hn : P.norm.toFun (D.sub y (P.boundary.toFun x)) = F.zero := by
          rw [P.norm.mapSub, h0, P.weil_recip, F.subSelf]
        obtain ⟨x2, hx2m, hx2⟩ := (ih2 _ hxd).1 hn
        refine ⟨M.add x x2, (P.Mfilt (n + 1)).add_mem hxm (P.M_mono n x2 hx2m), ?_⟩
        rw [P.boundary.map_add, hx2,
          D.add_comm (P.boundary.toFun x) (D.sub y (P.boundary.toFun x)), D.subAdd]
      · rintro ⟨x, _, rfl⟩
        exact P.weil_recip x

theorem limitExact (P : MerkurjevFiltration M D F)
    (hM : ∀ x : Mt, ∃ n : Nat, (P.Mfilt n).mem x)
    (hD : ∀ y : Dt, ∃ n : Nat, (P.Dfilt n).mem y) :
    (∀ x : Mt, P.boundary.toFun x = D.zero ↔ (P.Mfilt 0).mem x) ∧
    ExactAt P.boundary P.norm := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · obtain ⟨n, hn⟩ := hM x
    exact (filtExact P n).1 x hn
  · constructor
    · intro h
      obtain ⟨n, hn⟩ := hD y
      obtain ⟨x, _, hx⟩ := ((filtExact P n).2 y hn).1 h
      exact ⟨x, hx⟩
    · rintro ⟨x, rfl⟩
      exact P.weil_recip x

end Filt

section Model

def zAb : AbGroup Int where
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := by intro x y z; ring
  zero_add := by intro x; ring
  add_left_neg := by intro x; ring
  add_comm := by intro x y; ring

def pAb : AbGroup (Int × (Nat → Int)) where
  zero := (0, fun _ => 0)
  add := fun x y => (x.1 + y.1, fun k => x.2 k + y.2 k)
  neg := fun x => (-x.1, fun k => -x.2 k)
  add_assoc := by
    intro x y z
    refine Prod.ext ?_ (funext fun k => ?_)
    · show x.1 + y.1 + z.1 = x.1 + (y.1 + z.1); ring
    · show x.2 k + y.2 k + z.2 k = x.2 k + (y.2 k + z.2 k); ring
  zero_add := by
    intro x
    refine Prod.ext ?_ (funext fun k => ?_)
    · show (0 : Int) + x.1 = x.1; ring
    · show (0 : Int) + x.2 k = x.2 k; ring
  add_left_neg := by
    intro x
    refine Prod.ext ?_ (funext fun k => ?_)
    · show -x.1 + x.1 = (0 : Int); ring
    · show -x.2 k + x.2 k = (0 : Int); ring
  add_comm := by
    intro x y
    refine Prod.ext ?_ (funext fun k => ?_)
    · show x.1 + y.1 = y.1 + x.1; ring
    · show x.2 k + y.2 k = y.2 k + x.2 k; ring

def mFilt (n : Nat) : AbSubgroup pAb where
  mem := fun x => ∀ k : Nat, n ≤ k → x.2 k = 0
  zero_mem := by intro k _; rfl
  add_mem := by
    intro x y hx hy k hk
    show x.2 k + y.2 k = 0
    rw [hx k hk, hy k hk]; ring
  neg_mem := by
    intro x hx k hk
    show -x.2 k = 0
    rw [hx k hk]; ring

def dFilt (n : Nat) : AbSubgroup pAb where
  mem := fun y => y.1 = 0 ∧ ∀ k : Nat, n ≤ k → y.2 k = 0
  zero_mem := ⟨rfl, fun _ _ => rfl⟩
  add_mem := by
    intro x y hx hy
    refine ⟨?_, fun k hk => ?_⟩
    · show x.1 + y.1 = 0
      rw [hx.1, hy.1]; ring
    · show x.2 k + y.2 k = 0
      rw [hx.2 k hk, hy.2 k hk]; ring
  neg_mem := by
    intro x hx
    refine ⟨?_, fun k hk => ?_⟩
    · show -x.1 = 0
      rw [hx.1]; ring
    · show -x.2 k = 0
      rw [hx.2 k hk]; ring

def bdry : AbHom pAb pAb where
  toFun := fun x => (0, x.2)
  map_add := by
    intro x y
    refine Prod.ext ?_ (funext fun k => ?_)
    · show (0 : Int) = 0 + 0; ring
    · show x.2 k + y.2 k = x.2 k + y.2 k; ring

def nrm : AbHom pAb zAb where
  toFun := fun y => y.1
  map_add := by intro x y; rfl

def mkFil : MerkurjevFiltration pAb pAb zAb where
  Mfilt := mFilt
  Dfilt := dFilt
  M_mono := by intro n x hx k hk; exact hx k (by omega)
  D_mono := by intro n y hy; exact ⟨hy.1, fun k hk => hy.2 k (by omega)⟩
  boundary := bdry
  norm := nrm
  boundary_preserves := by intro n x hx; exact ⟨rfl, fun k hk => hx k hk⟩
  boundary_zero_M0 := by
    intro x hx
    exact Prod.ext rfl (funext fun k => hx k (Nat.zero_le k))
  weil_recip := by intro x; rfl
  D0_exact := by
    intro y hy h
    exact Prod.ext h (funext fun k => hy.2 k (Nat.zero_le k))
  prop46_4_inj := by intro n x hx hd k hk; exact hd.2 k hk
  prop46_4_surj := by
    intro n y hy
    refine ⟨(0, y.2), fun k hk => hy.2 k hk, ?_, fun k hk => ?_⟩
    · show y.1 + -(0 : Int) = 0
      rw [hy.1]; ring
    · show y.2 k + -(y.2 k) = (0 : Int)
      ring

end Model

end OMA.S_mo_218459

open OMA.S_mo_218459 in
theorem OMA.solution : type_of% @OMA.S_mo_218459.main :=
  ⟨fun Δ => part1 Δ, fun P n => filtExact P n, fun P hM hD => limitExact P hM hD,
    ⟨pAb, pAb, zAb, mkFil, ⟨(1, fun _ => 0), by decide⟩,
      ⟨(1, fun _ => 0), fun _ _ => rfl, fun h => absurd (congrArg Prod.fst h) (by decide)⟩⟩⟩
