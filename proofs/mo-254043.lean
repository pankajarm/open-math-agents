import OMAStatements.S_mo_254043
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace OMA.S_mo_254043_Proof

open OMA.S_mo_254043

private def abToAddCommGroup (G : AbGroup) : AddCommGroup G.Carrier :=
  letI : Add G.Carrier := ⟨G.add⟩
  letI : Zero G.Carrier := ⟨G.zero⟩
  letI : Neg G.Carrier := ⟨G.neg⟩
  { add_assoc := G.add_assoc
    add_comm := G.add_comm
    zero_add := G.zero_add
    add_zero := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
    neg_add_cancel := fun a => (G.add_comm (G.neg a) a).trans (G.add_neg a)
    nsmul := nsmulRec
    zsmul := zsmulRec }

private lemma cosetRel_equiv (G : AbGroup) (H : Subgroup G) : Equivalence (cosetRel G H) := by
  letI : AddCommGroup G.Carrier := abToAddCommGroup G
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change H.mem (x + -x)
    rw [add_neg_cancel]
    exact H.zero_mem
  · intro x y hxy
    have hneg := H.neg_mem hxy
    change H.mem (-(x + -y)) at hneg
    change H.mem (y + -x)
    have heq : y + -x = -(x + -y) := by abel
    rw [heq]
    exact hneg
  · intro x y z hxy hyz
    have hadd := H.add_mem hxy hyz
    change H.mem ((x + -y) + (y + -z)) at hadd
    change H.mem (x + -z)
    have heq : x + -z = (x + -y) + (y + -z) := by abel
    rw [heq]
    exact hadd

private lemma quot_exact_of_equiv {α : Type} {r : α → α → Prop} (heq : Equivalence r)
    {x y : α} (h : Quot.mk r x = Quot.mk r y) : r x y := by
  let f : Quot r → Prop :=
    Quot.lift (fun z => r x z) (fun a b hab => propext
      ⟨fun hxa => heq.trans hxa hab, fun hxb => heq.trans hxb (heq.symm hab)⟩)
  have hf : f (Quot.mk r x) = f (Quot.mk r y) := congrArg f h
  exact hf.mp (heq.refl x)

private lemma quot_cosetRel_iff (G : AbGroup) (H : Subgroup G) (x y : G.Carrier) :
    (Quot.mk (cosetRel G H) x : SubQuotient G H) = Quot.mk (cosetRel G H) y ↔
      cosetRel G H x y :=
  ⟨quot_exact_of_equiv (cosetRel_equiv G H), Quot.sound⟩

private lemma divQuot_mk_iff (S : AdelicSystem) (D D' : Subgroup S.A)
    (x y : { z : S.A.Carrier // D'.mem z }) :
    (Quot.mk _ x : DivQuot S D D') = Quot.mk _ y ↔ D.mem (S.A.add x.val (S.A.neg y.val)) := by
  have heq : Equivalence (fun a b : { z : S.A.Carrier // D'.mem z } =>
      D.mem (S.A.add a.val (S.A.neg b.val))) :=
    ⟨fun a => (cosetRel_equiv S.A D).refl a.val,
     fun h => (cosetRel_equiv S.A D).symm h,
     fun h1 h2 => (cosetRel_equiv S.A D).trans h1 h2⟩
  exact ⟨quot_exact_of_equiv heq, fun h => Quot.sound h⟩

private lemma part1 (S : AdelicSystem) (D D' : Subgroup S.A) (hsub : ∀ x, D.mem x → D'.mem x) :
    (∀ x y : H0 S D, mapH0 hsub x = mapH0 hsub y → x = y) ∧
    (∀ x : H0 S D', mapH0ToQuot D D' x = Quot.mk _ ⟨S.A.zero, D'.zero_mem⟩ ↔
      ∃ y : H0 S D, mapH0 hsub y = x) ∧
    (∀ q : DivQuot S D D', connectingMap D D' q = Quot.mk _ S.A.zero ↔
      ∃ x : H0 S D', mapH0ToQuot D D' x = q) ∧
    (∀ c : H1 S D, mapH1 hsub c = Quot.mk _ S.A.zero ↔
      ∃ q : DivQuot S D D', connectingMap D D' q = c) ∧
    (∀ c' : H1 S D', ∃ c : H1 S D, mapH1 hsub c = c') := by
  letI : AddCommGroup S.A.Carrier := abToAddCommGroup S.A
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (congrArg (fun z : H0 S D' => z.val) h)
  · intro x
    rw [mapH0ToQuot, divQuot_mk_iff]
    constructor
    · intro hx
      have hx' : D.mem x.val := by
        change D.mem (x.val + -0) at hx
        simpa using hx
      exact ⟨⟨x.val, x.property.1, hx'⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      change D.mem (y.val + -0)
      simpa using y.property.2
  · intro q
    obtain ⟨⟨z, hz⟩, rfl⟩ := Quot.exists_rep q
    change (Quot.mk (cosetRel S.A (sumSubgroup S.K D)) z : H1 S D) = Quot.mk _ S.A.zero ↔ _
    rw [quot_cosetRel_iff]
    constructor
    · rintro ⟨a, b, ha, hb, heq⟩
      have hz_eq : z = a + b := by
        change z + -0 = a + b at heq
        simpa using heq
      have haD' : D'.mem a := by
        have h1 : D'.mem (z + -b) := D'.add_mem hz (D'.neg_mem (hsub b hb))
        have h2 : a = z + -b := by rw [hz_eq]; abel
        rw [h2]; exact h1
      refine ⟨⟨a, ha, haD'⟩, ?_⟩
      rw [mapH0ToQuot, divQuot_mk_iff]
      change D.mem (a + -z)
      have h3 : a + -z = -b := by rw [hz_eq]; abel
      rw [h3]
      exact D.neg_mem hb
    · rintro ⟨x, hx⟩
      rw [mapH0ToQuot, divQuot_mk_iff] at hx
      change D.mem (x.val + -z) at hx
      refine ⟨x.val, -(x.val + -z), x.property.1, D.neg_mem hx, ?_⟩
      change z + -0 = x.val + -(x.val + -z)
      abel
  · intro c
    obtain ⟨z, rfl⟩ := Quot.exists_rep c
    change (Quot.mk (cosetRel S.A (sumSubgroup S.K D')) z : H1 S D') = Quot.mk _ S.A.zero ↔ _
    rw [quot_cosetRel_iff]
    constructor
    · rintro ⟨a, b, ha, hb, heq⟩
      have hz_eq : z = a + b := by
        change z + -0 = a + b at heq
        simpa using heq
      refine ⟨Quot.mk _ ⟨b, hb⟩, ?_⟩
      change (Quot.mk (cosetRel S.A (sumSubgroup S.K D)) b : H1 S D) = Quot.mk _ z
      rw [quot_cosetRel_iff]
      refine ⟨-a, 0, S.K.neg_mem ha, D.zero_mem, ?_⟩
      change b + -z = -a + 0
      rw [hz_eq]; abel
    · rintro ⟨q, hq⟩
      obtain ⟨⟨b, hb⟩, rfl⟩ := Quot.exists_rep q
      change (Quot.mk (cosetRel S.A (sumSubgroup S.K D)) b : H1 S D) = Quot.mk _ z at hq
      rw [quot_cosetRel_iff] at hq
      rcases hq with ⟨a, d, ha, hd, heq⟩
      change b + -z = a + d at heq
      refine ⟨-a, b + -d, S.K.neg_mem ha, D'.add_mem hb (D'.neg_mem (hsub d hd)), ?_⟩
      change z + -0 = -a + (b + -d)
      have h1 : z = b + -(a + d) := by
        calc
          z = b + -(b + -z) := by abel
          _ = b + -(a + d) := by rw [heq]
      rw [h1]; abel
  · intro c'
    obtain ⟨z, rfl⟩ := Quot.exists_rep c'
    exact ⟨Quot.mk _ z, rfl⟩

/-! ### Part 2: Multiplicative Riemann–Roch / Euler characteristic law -/

private lemma hasCard_fintype {α : Type} {n : Nat} (h : HasCard α n) :
    ∃ (inst : Fintype α), @Fintype.card α inst = n := by
  rcases h with ⟨toFin, ofFin, hl, hr⟩
  let e : α ≃ Fin n := ⟨toFin, ofFin, hl, hr⟩
  letI : Fintype α := Fintype.ofEquiv (Fin n) e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

private lemma card_eq_fiber_mul_range {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (k : Nat)
    (hfib : ∀ y : Set.range f, Fintype.card { x : α // f x = y.1 } = k) :
    Fintype.card α = k * Fintype.card (Set.range f) := by
  classical
  let e : α ≃ Σ y : Set.range f, { x : α // f x = y.1 } :=
    { toFun := fun x => ⟨⟨f x, x, rfl⟩, ⟨x, rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ => by
        dsimp only at hx
        subst hx
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp [hfib, mul_comm]

private lemma part2 (S : AdelicSystem) (D D' : Subgroup S.A) (hsub : ∀ x, D.mem x → D'.mem x)
    (h0 h0' deg h1 h1' : Nat)
    (c0 : HasCard (H0 S D) h0)
    (c0' : HasCard (H0 S D') h0')
    (cdeg : HasCard (DivQuot S D D') deg)
    (c1 : HasCard (H1 S D) h1)
    (c1' : HasCard (H1 S D') h1') :
    h0' * h1 = h0 * deg * h1' := by
  classical
  letI : AddCommGroup S.A.Carrier := abToAddCommGroup S.A
  rcases hasCard_fintype c0 with ⟨inst0, hcard0⟩
  rcases hasCard_fintype c0' with ⟨inst0', hcard0'⟩
  rcases hasCard_fintype cdeg with ⟨instdeg, hcarddeg⟩
  rcases hasCard_fintype c1 with ⟨inst1, hcard1⟩
  rcases hasCard_fintype c1' with ⟨inst1', hcard1'⟩
  have hEx := part1 S D D' hsub
  -- 1. h0' = h0 * |range mapH0ToQuot|
  have hstep1 : h0' = h0 * Fintype.card (Set.range (mapH0ToQuot D D')) := by
    rw [← hcard0', ← hcard0]
    apply card_eq_fiber_mul_range (mapH0ToQuot D D')
    rintro ⟨q, ⟨x0, rfl⟩⟩
    let e : { x : H0 S D' // mapH0ToQuot D D' x = mapH0ToQuot D D' x0 } ≃ H0 S D :=
      { toFun := fun ⟨x, hx⟩ =>
          ⟨x.val + -x0.val,
            S.K.add_mem x.property.1 (S.K.neg_mem x0.property.1),
            (divQuot_mk_iff S D D' ⟨x.val, x.property.2⟩ ⟨x0.val, x0.property.2⟩).mp hx⟩
        invFun := fun y =>
          ⟨⟨y.val + x0.val,
              S.K.add_mem y.property.1 x0.property.1,
              D'.add_mem (hsub y.val y.property.2) x0.property.2⟩,
            (divQuot_mk_iff S D D' _ _).mpr (by
              change D.mem ((y.val + x0.val) + -x0.val)
              simpa using y.property.2)⟩
        left_inv := fun ⟨x, _⟩ => by
          apply Subtype.ext; apply Subtype.ext
          change (x.val + -x0.val) + x0.val = x.val; abel
        right_inv := fun y => by
          apply Subtype.ext
          change (y.val + x0.val) + -x0.val = y.val; abel }
    exact Fintype.card_congr e
  -- 2. deg = |range mapH0ToQuot| * |range connectingMap|
  have hstep2 : deg = Fintype.card (Set.range (mapH0ToQuot D D')) *
      Fintype.card (Set.range (connectingMap D D')) := by
    rw [← hcarddeg]
    apply card_eq_fiber_mul_range (connectingMap D D')
    rintro ⟨c, ⟨q0, rfl⟩⟩
    obtain ⟨⟨z0, hz0⟩, rfl⟩ := Quot.exists_rep q0
    let e : { q : DivQuot S D D' // connectingMap D D' q = connectingMap D D' (Quot.mk _ ⟨z0, hz0⟩) } ≃
        Set.range (mapH0ToQuot D D') :=
      { toFun := fun ⟨q, hq⟩ =>
          ⟨Quot.liftOn q
              (fun x => Quot.mk _ ⟨x.val + -z0, D'.add_mem x.property (D'.neg_mem hz0)⟩)
              (fun x y hxy => (divQuot_mk_iff S D D' _ _).mpr (by
                change D.mem ((x.val + -z0) + -(y.val + -z0))
                have : (x.val + -z0) + -(y.val + -z0) = x.val + -y.val := by abel
                rw [this]; exact hxy)),
            by
              obtain ⟨⟨z, hz⟩, rfl⟩ := Quot.exists_rep q
              change (Quot.mk (cosetRel S.A (sumSubgroup S.K D)) z : H1 S D) = Quot.mk _ z0 at hq
              rw [quot_cosetRel_iff] at hq
              exact (hEx.2.2.1 _).mp ((quot_cosetRel_iff S.A (sumSubgroup S.K D) _ _).mpr (by
                change (sumSubgroup S.K D).mem ((z + -z0) + -0)
                rw [neg_zero, add_zero]
                exact hq))⟩
        invFun := fun ⟨r, hr⟩ =>
          ⟨Quot.liftOn r
              (fun x => Quot.mk _ ⟨x.val + z0, D'.add_mem x.property hz0⟩)
              (fun x y hxy => (divQuot_mk_iff S D D' _ _).mpr (by
                change D.mem ((x.val + z0) + -(y.val + z0))
                have : (x.val + z0) + -(y.val + z0) = x.val + -y.val := by abel
                rw [this]; exact hxy)),
            by
              obtain ⟨⟨z, hz⟩, rfl⟩ := Quot.exists_rep r
              have h0 := (hEx.2.2.1 (Quot.mk _ ⟨z, hz⟩)).mpr hr
              change (Quot.mk (cosetRel S.A (sumSubgroup S.K D)) z : H1 S D) = Quot.mk _ S.A.zero at h0
              rw [quot_cosetRel_iff] at h0
              change (Quot.mk (cosetRel S.A (sumSubgroup S.K D)) (z + z0) : H1 S D) = Quot.mk _ z0
              rw [quot_cosetRel_iff]
              change (sumSubgroup S.K D).mem ((z + z0) + -z0)
              change (sumSubgroup S.K D).mem (z + -0) at h0
              simpa using h0⟩
        left_inv := fun ⟨q, _⟩ => by
          apply Subtype.ext
          obtain ⟨⟨z, hz⟩, rfl⟩ := Quot.exists_rep q
          apply (divQuot_mk_iff S D D' _ _).mpr
          change D.mem (((z + -z0) + z0) + -z)
          have : ((z + -z0) + z0) + -z = 0 := by abel
          rw [this]; exact D.zero_mem
        right_inv := fun ⟨r, _⟩ => by
          apply Subtype.ext
          obtain ⟨⟨z, hz⟩, rfl⟩ := Quot.exists_rep r
          apply (divQuot_mk_iff S D D' _ _).mpr
          change D.mem (((z + z0) + -z0) + -z)
          have : ((z + z0) + -z0) + -z = 0 := by abel
          rw [this]; exact D.zero_mem }
    exact Fintype.card_congr e
  -- 3. h1 = |range connectingMap| * h1'
  have hstep3 : h1 = Fintype.card (Set.range (connectingMap D D')) * h1' := by
    have hsurj : Fintype.card (Set.range (mapH1 hsub)) = h1' := by
      rw [← hcard1']
      exact Fintype.card_congr
        { toFun := fun y => y.1
          invFun := fun c' => ⟨c', hEx.2.2.2.2 c'⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [← hcard1, ← hsurj]
    apply card_eq_fiber_mul_range (mapH1 hsub)
    rintro ⟨c', ⟨c0, rfl⟩⟩
    obtain ⟨z0, rfl⟩ := Quot.exists_rep c0
    let e : { c : H1 S D // mapH1 hsub c = mapH1 hsub (Quot.mk _ z0) } ≃
        Set.range (connectingMap D D') :=
      { toFun := fun ⟨c, hc⟩ =>
          ⟨Quot.liftOn c
              (fun z => Quot.mk _ (z + -z0))
              (fun z₁ z₂ h12 => Quot.sound (by
                change (sumSubgroup S.K D).mem ((z₁ + -z0) + -(z₂ + -z0))
                have : (z₁ + -z0) + -(z₂ + -z0) = z₁ + -z₂ := by abel
                rw [this]; exact h12)),
            by
              obtain ⟨z, rfl⟩ := Quot.exists_rep c
              change (Quot.mk (cosetRel S.A (sumSubgroup S.K D')) z : H1 S D') = Quot.mk _ z0 at hc
              rw [quot_cosetRel_iff] at hc
              exact (hEx.2.2.2.1 _).mp ((quot_cosetRel_iff S.A (sumSubgroup S.K D') _ _).mpr (by
                change (sumSubgroup S.K D').mem ((z + -z0) + -0)
                rw [neg_zero, add_zero]
                exact hc))⟩
        invFun := fun ⟨r, hr⟩ =>
          ⟨Quot.liftOn r
              (fun z => Quot.mk _ (z + z0))
              (fun z₁ z₂ h12 => Quot.sound (by
                change (sumSubgroup S.K D).mem ((z₁ + z0) + -(z₂ + z0))
                have : (z₁ + z0) + -(z₂ + z0) = z₁ + -z₂ := by abel
                rw [this]; exact h12)),
            by
              obtain ⟨z, rfl⟩ := Quot.exists_rep r
              have h0 := (hEx.2.2.2.1 (Quot.mk _ z)).mpr hr
              change (Quot.mk (cosetRel S.A (sumSubgroup S.K D')) z : H1 S D') = Quot.mk _ S.A.zero at h0
              rw [quot_cosetRel_iff] at h0
              change (Quot.mk (cosetRel S.A (sumSubgroup S.K D')) (z + z0) : H1 S D') = Quot.mk _ z0
              rw [quot_cosetRel_iff]
              change (sumSubgroup S.K D').mem ((z + z0) + -z0)
              change (sumSubgroup S.K D').mem (z + -0) at h0
              simpa using h0⟩
        left_inv := fun ⟨c, _⟩ => by
          apply Subtype.ext
          obtain ⟨z, rfl⟩ := Quot.exists_rep c
          apply (quot_cosetRel_iff S.A (sumSubgroup S.K D) _ _).mpr
          change (sumSubgroup S.K D).mem (((z + -z0) + z0) + -z)
          have : ((z + -z0) + z0) + -z = 0 := by abel
          rw [this]; exact (sumSubgroup S.K D).zero_mem
        right_inv := fun ⟨r, _⟩ => by
          apply Subtype.ext
          obtain ⟨z, rfl⟩ := Quot.exists_rep r
          apply (quot_cosetRel_iff S.A (sumSubgroup S.K D) _ _).mpr
          change (sumSubgroup S.K D).mem (((z + z0) + -z0) + -z)
          have : ((z + z0) + -z0) + -z = 0 := by abel
          rw [this]; exact (sumSubgroup S.K D).zero_mem }
    exact Fintype.card_congr e
  rw [hstep1, hstep2, hstep3]
  ring

/-! ### Part 3: Nontriviality witness -/

private def abZ2 : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg x := x
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide

private def zeroSubZ2 : Subgroup abZ2 where
  mem x := x = false
  zero_mem := rfl
  add_mem := by rintro _ _ rfl rfl; rfl
  neg_mem := by rintro _ rfl; rfl

private def topSubZ2 : Subgroup abZ2 where
  mem _ := True
  zero_mem := trivial
  add_mem := fun _ _ => trivial
  neg_mem := fun _ => trivial

private lemma part3 :
    ∃ (S : AdelicSystem) (D D' : Subgroup S.A),
      (∀ x, D.mem x → D'.mem x) ∧
      HasCard (H1 S D) 2 ∧
      HasCard (H1 S D') 1 := by
  let S : AdelicSystem := ⟨abZ2, zeroSubZ2⟩
  refine ⟨S, zeroSubZ2, topSubZ2, fun _ _ => trivial, ?_, ?_⟩
  · refine ⟨
      Quot.lift (fun b : Bool => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩) (by
        rintro a b ⟨x, y, hx, hy, hxy⟩
        change x = false at hx
        change y = false at hy
        subst hx; subst hy
        change xor a b = false at hxy
        cases a <;> cases b <;> cases hxy <;> rfl),
      fun i => Quot.mk _ (if i.val = 0 then false else true),
      ?_, ?_⟩
    · intro c
      obtain ⟨b, rfl⟩ := Quot.exists_rep c
      cases b <;> rfl
    · intro ⟨i, hi⟩
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ _ => omega
  · refine ⟨fun _ => ⟨0, by decide⟩, fun _ => Quot.mk _ false, ?_, ?_⟩
    · intro c
      obtain ⟨b, rfl⟩ := Quot.exists_rep c
      apply Quot.sound
      refine ⟨false, b, rfl, trivial, ?_⟩
      cases b <;> rfl
    · intro ⟨i, hi⟩
      cases i with
      | zero => rfl
      | succ _ => omega

end OMA.S_mo_254043_Proof

theorem OMA.solution : type_of% @OMA.S_mo_254043.main :=
  ⟨OMA.S_mo_254043_Proof.part1,
   OMA.S_mo_254043_Proof.part2,
   OMA.S_mo_254043_Proof.part3⟩
