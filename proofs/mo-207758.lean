import OMAStatements.S_mo_207758

namespace OMA.S_mo_207758.Proof

open OMA.S_mo_207758

/-! ### Basic `Grp` and `NerveMap` lemmas -/

private theorem grp_mul_left_cancel (G : Grp) {a b c : G.Carrier} (h : G.mul a b = G.mul a c) :
    b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_mul_right_cancel (G : Grp) {a b c : G.Carrier} (h : G.mul a c = G.mul b c) :
    a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_right_inv, G.mul_one, G.mul_one] at h1
  exact h1

private theorem nerveMap_ext {H G : Grp} {f f' : NerveMap H G} (h1 : f.f1 = f'.f1) : f = f' := by
  have h2 : f.f2 = f'.f2 := by
    funext ⟨x, y⟩
    exact Prod.ext
      ((f.d2_comm x y).trans ((congrFun h1 x).trans (f'.d2_comm x y).symm))
      ((f.d0_comm x y).trans ((congrFun h1 y).trans (f'.d0_comm x y).symm))
  cases f; cases f'; simp only at h1 h2; subst h1; subst h2; rfl

private theorem grpHom_ext {H G : Grp} {φ φ' : GrpHom H G} (h : φ.toFun = φ'.toFun) : φ = φ' := by
  cases φ; cases φ'; simp only at h; subst h; rfl

private def homToNerve {H G : Grp} (φ : GrpHom H G) : NerveMap H G where
  f1 := φ.toFun
  f2 := fun p => (φ.toFun p.1, φ.toFun p.2)
  s0_comm := φ.map_one
  d0_comm := fun _ _ => rfl
  d1_comm := fun x y => (φ.map_mul x y).symm
  d2_comm := fun _ _ => rfl
  s0_2_comm := fun _ => Prod.ext φ.map_one rfl
  s1_2_comm := fun _ => Prod.ext rfl φ.map_one

private theorem nervePi1_homToNerve {H G : Grp} (φ : GrpHom H G) :
    nervePi1 (homToNerve φ) = φ :=
  grpHom_ext rfl

private theorem homToNerve_nervePi1 {H G : Grp} (f : NerveMap H G) :
    homToNerve (nervePi1 f) = f :=
  nerveMap_ext rfl

/-! ### Part 1: Exact `K(G, 1)` classification -/

private theorem part1 (H G : Grp) :
    (∃ Φ : BasedHtpyClass H G → GrpHom H G,
      (∀ f : NerveMap H G, Φ (Quot.mk _ f) = nervePi1 f) ∧ IsBijective Φ) ∧
    (∃ Ψ : FreeHtpyClass H G → ConjClass H G,
      (∀ f : NerveMap H G, Ψ (Quot.mk _ f) = Quot.mk _ (nervePi1 f)) ∧ IsBijective Ψ) := by
  constructor
  · let Φ : BasedHtpyClass H G → GrpHom H G :=
      Quot.lift nervePi1 fun f f' ⟨ht, hh0⟩ => by
        apply grpHom_ext
        funext x
        have h1 := ht.lower_tri x
        have h2 := ht.upper_tri x
        rw [hh0, G.mul_one] at h1
        rw [hh0, G.one_mul] at h2
        exact h1.trans h2.symm
    refine ⟨Φ, fun _ => rfl, ?_, ?_⟩
    · intro c₁ c₂ heq
      induction c₁ using Quot.ind with
      | _ f₁ =>
        induction c₂ using Quot.ind with
        | _ f₂ =>
          have hf1 : f₁.f1 = f₂.f1 := congrArg GrpHom.toFun heq
          have hfeq : f₁ = f₂ := nerveMap_ext hf1
          rw [hfeq]
    · intro φ
      exact ⟨Quot.mk _ (homToNerve φ), nervePi1_homToNerve φ⟩
  · let Ψ : FreeHtpyClass H G → ConjClass H G :=
      Quot.lift (fun f => Quot.mk _ (nervePi1 f)) fun f f' ⟨ht⟩ =>
        Quot.sound ⟨ht.h0, fun x => (ht.lower_tri x).trans (ht.upper_tri x).symm⟩
    let Ψinv : ConjClass H G → FreeHtpyClass H G :=
      Quot.lift (fun φ => Quot.mk _ (homToNerve φ)) fun φ φ' ⟨g, hg⟩ =>
        Quot.sound ⟨{
          h0 := g
          diag := fun x => G.mul (φ.toFun x) g
          lower_tri := fun _ => rfl
          upper_tri := fun x => (hg x).symm
        }⟩
    have hleft : ∀ c : FreeHtpyClass H G, Ψinv (Ψ c) = c := by
      intro c
      induction c using Quot.ind with
      | _ f => exact congrArg (Quot.mk _) (homToNerve_nervePi1 f)
    have hright : ∀ c : ConjClass H G, Ψ (Ψinv c) = c := by
      intro c
      induction c using Quot.ind with
      | _ φ => exact congrArg (Quot.mk _) (nervePi1_homToNerve φ)
    refine ⟨Ψ, fun _ => rfl, ?_, ?_⟩
    · intro c₁ c₂ heq
      rw [← hleft c₁, ← hleft c₂, heq]
    · intro c
      exact ⟨Ψinv c, hright c⟩

/-! ### Part 2: Homotopy Dehn-Nielsen-Baer isomorphism & injectivity -/

private def selfEquivToAut {G : Grp} (e : NerveSelfEquiv G) : GrpAut G :=
  let gR := e.right_htpy.h0
  let gL := e.left_htpy.h0
  let f := nervePi1 e.toMap
  let g := nervePi1 e.invMap
  have hfg : ∀ x, G.mul (f.toFun (g.toFun x)) gR = G.mul gR x :=
    fun x => (e.right_htpy.lower_tri x).trans (e.right_htpy.upper_tri x).symm
  have hgf : ∀ x, G.mul (g.toFun (f.toFun x)) gL = G.mul gL x :=
    fun x => (e.left_htpy.lower_tri x).trans (e.left_htpy.upper_tri x).symm
  have hf_inj : ∀ x y, f.toFun x = f.toFun y → x = y := by
    intro x y hxy
    have h1 := hgf x
    have h2 := hgf y
    rw [hxy] at h1
    exact grp_mul_left_cancel G (h1.symm.trans h2)
  let invFun : G.Carrier → G.Carrier :=
    fun y => g.toFun (G.mul (G.mul (G.inv gR) y) gR)
  have hright : ∀ y, f.toFun (invFun y) = y := by
    intro y
    have h1 := hfg (G.mul (G.mul (G.inv gR) y) gR)
    have h2 : G.mul gR (G.mul (G.mul (G.inv gR) y) gR) = G.mul y gR := by
      rw [← G.mul_assoc gR, ← G.mul_assoc gR, G.mul_right_inv, G.one_mul]
    rw [h2] at h1
    exact grp_mul_right_cancel G h1
  {
    toHom := f
    invHom := {
      toFun := invFun
      map_one := by
        simp only [invFun, G.mul_one, G.mul_left_inv, g.map_one]
      map_mul := fun x y => by
        simp only [invFun]
        have hmul : G.mul (G.mul (G.inv gR) (G.mul x y)) gR =
            G.mul (G.mul (G.mul (G.inv gR) x) gR) (G.mul (G.mul (G.inv gR) y) gR) := by
          rw [G.mul_assoc (G.mul (G.inv gR) x), ← G.mul_assoc gR, ← G.mul_assoc gR,
              G.mul_right_inv, G.one_mul, G.mul_assoc, G.mul_assoc, ← G.mul_assoc (G.inv gR) x]
        rw [hmul, g.map_mul]
    }
    left_inv := fun x => hf_inj _ _ (hright (f.toFun x))
    right_inv := hright
  }

private def autToSelfEquiv {G : Grp} (a : GrpAut G) : NerveSelfEquiv G where
  toMap := homToNerve a.toHom
  invMap := homToNerve a.invHom
  left_htpy := {
    h0 := G.one
    diag := fun x => x
    lower_tri := fun x => by
      show G.mul (a.invHom.toFun (a.toHom.toFun x)) G.one = x
      rw [a.left_inv, G.mul_one]
    upper_tri := fun x => G.one_mul x
  }
  right_htpy := {
    h0 := G.one
    diag := fun x => x
    lower_tri := fun x => by
      show G.mul (a.toHom.toFun (a.invHom.toFun x)) G.one = x
      rw [a.right_inv, G.mul_one]
    upper_tri := fun x => G.one_mul x
  }

private theorem part2 (G : Grp) :
    ∃ dnb : HomotopyAut G → OutGrp G,
      IsBijective dnb ∧
      (∀ e₁ e₂ : NerveSelfEquiv G,
        ∃ a₁ a₂ : GrpAut G,
          dnb (Quot.mk _ e₁) = Quot.mk _ a₁ ∧
          dnb (Quot.mk _ e₂) = Quot.mk _ a₂ ∧
          (∀ (e₁₂ : NerveSelfEquiv G),
            e₁₂.toMap = nerveComp e₂.toMap e₁.toMap →
            dnb (Quot.mk _ e₁₂) = Quot.mk _ (grpAutComp a₂ a₁))) ∧
      (∀ (Mod : Type) (toHAut : Mod → HomotopyAut G),
        (∀ m₁ m₂, toHAut m₁ = toHAut m₂ → m₁ = m₂) →
        ∀ m₁ m₂, dnb (toHAut m₁) = dnb (toHAut m₂) → m₁ = m₂) := by
  let dnb : HomotopyAut G → OutGrp G :=
    Quot.lift (fun e => Quot.mk _ (selfEquivToAut e)) fun e₁ e₂ ⟨ht⟩ =>
      Quot.sound ⟨ht.h0, fun x => (ht.lower_tri x).trans (ht.upper_tri x).symm⟩
  let dnbInv : OutGrp G → HomotopyAut G :=
    Quot.lift (fun a => Quot.mk _ (autToSelfEquiv a)) fun a₁ a₂ ⟨g, hg⟩ =>
      Quot.sound ⟨{
        h0 := g
        diag := fun x => G.mul (a₁.toHom.toFun x) g
        lower_tri := fun _ => rfl
        upper_tri := fun x => (hg x).symm
      }⟩
  have hleft : ∀ c : HomotopyAut G, dnbInv (dnb c) = c := by
    intro c
    induction c using Quot.ind with
    | _ e =>
      exact Quot.sound ⟨{
        h0 := G.one
        diag := fun x => e.toMap.f1 x
        lower_tri := fun x => G.mul_one (e.toMap.f1 x)
        upper_tri := fun x => G.one_mul (e.toMap.f1 x)
      }⟩
  have hright : ∀ c : OutGrp G, dnb (dnbInv c) = c := by
    intro c
    induction c using Quot.ind with
    | _ a =>
      exact Quot.sound ⟨G.one, fun x => by
        show G.mul (a.toHom.toFun x) G.one = G.mul G.one (a.toHom.toFun x)
        rw [G.mul_one, G.one_mul]⟩
  have hbij : IsBijective dnb :=
    ⟨fun c₁ c₂ heq => by rw [← hleft c₁, ← hleft c₂, heq], fun c => ⟨dnbInv c, hright c⟩⟩
  refine ⟨dnb, hbij, ?_, ?_⟩
  · intro e₁ e₂
    refine ⟨selfEquivToAut e₁, selfEquivToAut e₂, rfl, rfl, fun e₁₂ hcomp => ?_⟩
    apply Quot.sound
    refine ⟨G.one, fun x => ?_⟩
    show G.mul (e₁₂.toMap.f1 x) G.one = G.mul G.one (e₂.toMap.f1 (e₁.toMap.f1 x))
    rw [hcomp, G.mul_one, G.one_mul]
    rfl
  · intro Mod toHAut hinj m₁ m₂ heq
    exact hinj m₁ m₂ (hbij.1 _ _ heq)

/-! ### Part 3: Self-homotopies of `id_{BG}`, centerless `S₃`, and torus `ℤ²` -/

/-- The symmetric group `S₃` on `Fin 6` (0=e, 1=(12), 2=(23), 3=(13), 4=(123), 5=(132)). -/
private def s3Mul (a b : Fin 6) : Fin 6 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => ⟨0, by decide⟩
  | 1, 2 => ⟨4, by decide⟩
  | 1, 3 => ⟨5, by decide⟩
  | 1, 4 => ⟨2, by decide⟩
  | 1, 5 => ⟨3, by decide⟩
  | 2, 1 => ⟨5, by decide⟩
  | 2, 2 => ⟨0, by decide⟩
  | 2, 3 => ⟨4, by decide⟩
  | 2, 4 => ⟨3, by decide⟩
  | 2, 5 => ⟨1, by decide⟩
  | 3, 1 => ⟨4, by decide⟩
  | 3, 2 => ⟨5, by decide⟩
  | 3, 3 => ⟨0, by decide⟩
  | 3, 4 => ⟨1, by decide⟩
  | 3, 5 => ⟨2, by decide⟩
  | 4, 1 => ⟨3, by decide⟩
  | 4, 2 => ⟨1, by decide⟩
  | 4, 3 => ⟨2, by decide⟩
  | 4, 4 => ⟨5, by decide⟩
  | 4, 5 => ⟨0, by decide⟩
  | 5, 1 => ⟨2, by decide⟩
  | 5, 2 => ⟨3, by decide⟩
  | 5, 3 => ⟨1, by decide⟩
  | 5, 4 => ⟨0, by decide⟩
  | _, _ => ⟨4, by decide⟩

private def s3Inv (a : Fin 6) : Fin 6 :=
  match a.val with
  | 4 => ⟨5, by decide⟩
  | 5 => ⟨4, by decide⟩
  | _ => a

private def s3Grp : Grp where
  Carrier := Fin 6
  one := ⟨0, by decide⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide

private theorem part3 :
    (∀ G : Grp,
      ∃ γ : NerveHtpy (nerveId G) (nerveId G) → Center G,
        (∀ ht, (γ ht).val = ht.h0) ∧ IsBijective γ) ∧
    (∃ G : Grp,
      (∃ a b : G.Carrier, G.mul a b ≠ G.mul b a) ∧
      (∀ z : Center G, z.val = G.one) ∧
      (∀ ht : NerveHtpy (nerveId G) (nerveId G), ht.h0 = G.one)) ∧
    (∃ ht : NerveHtpy (nerveId z2TorusGrp) (nerveId z2TorusGrp),
      ht.h0 ≠ z2TorusGrp.one) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G
    let γ : NerveHtpy (nerveId G) (nerveId G) → Center G :=
      fun ht => ⟨ht.h0, fun x => (ht.lower_tri x).trans (ht.upper_tri x).symm⟩
    refine ⟨γ, fun _ => rfl, ?_, ?_⟩
    · intro ht₁ ht₂ heq
      have hh0 : ht₁.h0 = ht₂.h0 := congrArg Subtype.val heq
      have hdiag : ht₁.diag = ht₂.diag := by
        funext x
        rw [← ht₁.lower_tri x, ← ht₂.lower_tri x, hh0]
      cases ht₁; cases ht₂; simp only at hh0 hdiag; subst hh0; subst hdiag; rfl
    · intro z
      refine ⟨{
        h0 := z.val
        diag := fun x => G.mul x z.val
        lower_tri := fun _ => rfl
        upper_tri := fun x => (z.property x).symm
      }, rfl⟩
  · refine ⟨s3Grp, ⟨⟨1, by decide⟩, ⟨2, by decide⟩, by show s3Mul ⟨1, by decide⟩ ⟨2, by decide⟩ ≠ s3Mul ⟨2, by decide⟩ ⟨1, by decide⟩; decide⟩, ?_, ?_⟩
    · intro ⟨z, hz⟩
      have h : ∀ z : Fin 6, (∀ x : Fin 6, s3Mul x z = s3Mul z x) → z = ⟨0, by decide⟩ := by decide
      exact h z hz
    · intro ht
      have hz : ∀ x : Fin 6, s3Mul x ht.h0 = s3Mul ht.h0 x :=
        fun x => (ht.lower_tri x).trans (ht.upper_tri x).symm
      have h : ∀ z : Fin 6, (∀ x : Fin 6, s3Mul x z = s3Mul z x) → z = ⟨0, by decide⟩ := by decide
      exact h ht.h0 hz
  · refine ⟨{
      h0 := (1, 0)
      diag := fun x => (x.1 + 1, x.2)
      lower_tri := fun x => Prod.ext rfl (Int.add_zero x.2)
      upper_tri := fun x => Prod.ext (Int.add_comm 1 x.1) (Int.zero_add x.2)
    }, ?_⟩
    intro heq
    have h1 : (1 : Int) = 0 := congrArg Prod.fst heq
    omega

/-! ### Part 4: Sharpness without asphericity (`B(ℤ/2)` and `B(ℤ/2) × K(ℤ/2, 2)`) -/

private def nonTrivMapToKA2 : MapToKA2 z2Grp z2Ab where
  c2 := fun g₁ g₂ => g₁ && g₂
  s0_deg := fun _ => rfl
  s1_deg := fun g => by cases g <;> rfl
  d3_cond := fun g₁ g₂ g₃ => by cases g₁ <;> cases g₂ <;> cases g₃ <;> rfl

private def twistProdSelfMap : ProdSelfMap z2Grp z2Ab where
  onBase := nerveId z2Grp
  onFiber := fun g₁ g₂ a => xor a (g₁ && g₂)
  fiber_s0 := fun _ => rfl
  fiber_s1 := fun g => by cases g <;> rfl
  fiber_d3 := fun g₁ g₂ g₃ a₀ a₁ a₂ a₃ h => by
    cases g₁ <;> cases g₂ <;> cases g₃ <;> cases a₀ <;> cases a₁ <;> cases a₂ <;> cases a₃ <;>
      first | rfl | cases h

private theorem part4 :
    (∃ f : MapToKA2 z2Grp z2Ab, ¬ HtpyToKA2 (zeroMapToKA2 z2Grp z2Ab) f) ∧
    (∃ Φ : ProdSelfMap z2Grp z2Ab,
      prodSelfComp Φ Φ = prodSelfId z2Grp z2Ab ∧
      Φ.onBase = nerveId z2Grp ∧
      (∀ a : Bool, Φ.onFiber false false a = a) ∧
      ¬ ProdSelfHtpy (prodSelfId z2Grp z2Ab) Φ) := by
  constructor
  · refine ⟨nonTrivMapToKA2, fun ⟨β, hβ0, hβ⟩ => ?_⟩
    have h1 := hβ true true
    simp only [nonTrivMapToKA2, zeroMapToKA2, z2Grp, z2Ab] at h1
    have h2 : β false = false := hβ0
    rw [show xor true true = false from rfl, h2] at h1
    cases hbt : β true <;> simp [hbt] at h1
  · refine ⟨twistProdSelfMap, ?_, rfl, fun a => by cases a <;> rfl, fun ⟨_, β, hβ0, hβ⟩ => ?_⟩
    · have hbase : (prodSelfComp twistProdSelfMap twistProdSelfMap).onBase = nerveId z2Grp :=
        nerveMap_ext rfl
      have hfib : (prodSelfComp twistProdSelfMap twistProdSelfMap).onFiber =
          (prodSelfId z2Grp z2Ab).onFiber := by
        funext g₁ g₂ a
        cases g₁ <;> cases g₂ <;> cases a <;> rfl
      cases hcomp : prodSelfComp twistProdSelfMap twistProdSelfMap with
      | mk b f s0 s1 d3 =>
        simp only [hcomp] at hbase hfib
        subst hbase; subst hfib; rfl
    · have h1 := hβ true true false
      simp only [twistProdSelfMap, prodSelfId, z2Grp, z2Ab] at h1
      have h2 : β false = false := hβ0
      rw [show xor true true = false from rfl, h2] at h1
      cases hbt : β true <;> simp [hbt] at h1

end OMA.S_mo_207758.Proof

theorem OMA.solution : type_of% @OMA.S_mo_207758.main :=
  ⟨OMA.S_mo_207758.Proof.part1,
   OMA.S_mo_207758.Proof.part2,
   OMA.S_mo_207758.Proof.part3,
   OMA.S_mo_207758.Proof.part4⟩
