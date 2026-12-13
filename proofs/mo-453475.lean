import OMAStatements.S_mo_453475
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_453475
namespace OMA.S_mo_453475.Pf

universe v

instance gMul (G : GroupObj.{v}) : Mul G.Carrier := ⟨G.mul⟩
instance gOne (G : GroupObj.{v}) : One G.Carrier := ⟨G.one⟩
instance gInv (G : GroupObj.{v}) : Inv G.Carrier := ⟨G.inv⟩
instance gGrp (G : GroupObj.{v}) : Group G.Carrier :=
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.inv_mul

@[simp] theorem mul_eq (G : GroupObj.{v}) (a b : G.Carrier) : G.mul a b = a * b := rfl
@[simp] theorem one_eq (G : GroupObj.{v}) : G.one = 1 := rfl
@[simp] theorem inv_eq (G : GroupObj.{v}) (a : G.Carrier) : G.inv a = a⁻¹ := rfl

section
variable {Γ H : GroupObj.{v}} (ρ : GrpAutAction Γ H)

@[simp] theorem act_mul_e (γ : Γ.Carrier) (a b : H.Carrier) :
    ρ.act γ (a * b) = ρ.act γ a * ρ.act γ b := ρ.act_mul_elem γ a b
@[simp] theorem act_one_e (γ : Γ.Carrier) : ρ.act γ 1 = 1 := by
  have h := ρ.act_mul_elem γ 1 1
  simp only [mul_eq] at h
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)
@[simp] theorem act_inv_e (γ : Γ.Carrier) (a : H.Carrier) : ρ.act γ a⁻¹ = (ρ.act γ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← act_mul_e, inv_mul_cancel, act_one_e]
@[simp] theorem act_one_g (h : H.Carrier) : ρ.act 1 h = h := ρ.act_one h
@[simp] theorem act_mul_g (γ₁ γ₂ : Γ.Carrier) (h : H.Carrier) :
    ρ.act (γ₁ * γ₂) h = ρ.act γ₁ (ρ.act γ₂ h) := ρ.act_mul_grp γ₁ γ₂ h

theorem conj_conj (a b : H.Carrier) (x : SdpCarrier H Γ) :
    sdpConjLeft ρ a (sdpConjLeft ρ b x) = sdpConjLeft ρ (a * b) x := by
  unfold sdpConjLeft
  simp only [mul_eq, inv_eq, mul_inv_rev, act_mul_e, act_inv_e, Prod.mk.injEq, and_true]
  group

theorem conj_one (x : SdpCarrier H Γ) : sdpConjLeft ρ 1 x = x := by
  unfold sdpConjLeft
  simp

theorem conj_hom (w : H.Carrier) (x y : SdpCarrier H Γ) :
    sdpConjLeft ρ w (sdpMul ρ x y) = sdpMul ρ (sdpConjLeft ρ w x) (sdpConjLeft ρ w y) := by
  unfold sdpConjLeft sdpMul
  simp only [mul_eq, inv_eq, act_mul_e, act_inv_e, act_mul_g, Prod.mk.injEq, and_true]
  group

end

theorem part1 : ∀ (H Γ : GroupObj.{v}) (ρ : GrpAutAction Γ H),
      (∀ x y z, sdpMul ρ (sdpMul ρ x y) z = sdpMul ρ x (sdpMul ρ y z)) ∧
      (∀ x, sdpMul ρ (sdpOne H Γ) x = x) ∧
      (∀ x, sdpMul ρ x (sdpOne H Γ) = x) ∧
      (∀ x, sdpMul ρ (sdpInv ρ x) x = sdpOne H Γ) ∧
      (∀ x, sdpMul ρ x (sdpInv ρ x) = sdpOne H Γ) ∧
      (∀ g x, sdpConjLeft ρ g x =
        sdpMul ρ (sdpMul ρ (g, Γ.one) x) (sdpInv ρ (g, Γ.one))) := by
  intro H Γ ρ
  refine ⟨fun x y z => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun g x => ?_⟩
  · simp only [sdpMul, mul_eq, act_mul_e, act_mul_g, mul_assoc]
  · simp [sdpMul, sdpOne]
  · simp [sdpMul, sdpOne]
  · simp only [sdpMul, sdpInv, sdpOne, mul_eq, inv_eq, one_eq, ← act_mul_e, inv_mul_cancel,
      act_one_e]
  · simp only [sdpMul, sdpInv, sdpOne, mul_eq, inv_eq, one_eq]
    rw [← act_mul_g, mul_inv_cancel, act_one_g, mul_inv_cancel]
  · simp only [sdpMul, sdpInv, sdpConjLeft, mul_eq, inv_eq, one_eq, act_one_g, inv_one,
      mul_one, one_mul]

section
variable {D : DualLeviData.{v}} {WD : GroupObj.{v}} {π : GrpHom WD D.Gamma}

theorem mc_refl (φ : LParam D WD π) : MhatConjugate φ φ :=
  ⟨1, D.Mhat.one_mem, fun _ => (conj_one D.rho _).symm⟩

theorem mc_symm (φ ψ : LParam D WD π) (h : MhatConjugate φ ψ) : MhatConjugate ψ φ := by
  obtain ⟨m, hm, hx⟩ := h
  refine ⟨m⁻¹, D.Mhat.inv_mem hm, fun x => ?_⟩
  rw [hx, conj_conj, inv_mul_cancel, conj_one]

theorem mc_trans (φ ψ χ : LParam D WD π) (h1 : MhatConjugate φ ψ) (h2 : MhatConjugate ψ χ) :
    MhatConjugate φ χ := by
  obtain ⟨m, hm, hx⟩ := h1
  obtain ⟨m', hm', hx'⟩ := h2
  refine ⟨m' * m, D.Mhat.mul_mem hm' hm, fun x => ?_⟩
  rw [hx', hx, conj_conj]

theorem mc_of_eq (φ ψ : LParam D WD π) (h : ∀ x, ψ.toFun x = φ.toFun x) :
    MhatConjugate φ ψ :=
  ⟨1, D.Mhat.one_mem, fun x => by rw [h, conj_one]⟩

def actL (w : D.Ghat.Carrier) (hw : IsGammaInvWeyl D w) (hM : NormalizesMhat D w)
    (φ : LParam D WD π) : LParam D WD π where
  toFun x := sdpConjLeft D.rho w (φ.toFun x)
  isHom x y := by
    show sdpConjLeft D.rho w (φ.toFun (WD.mul x y)) = _
    rw [φ.isHom, conj_hom]
  proj_eq x := φ.proj_eq x
  mem_Mhat x := by
    show D.Mhat.mem (D.Ghat.mul (D.Ghat.mul w (φ.toFun x).1) (D.rho.act (φ.toFun x).2 (D.Ghat.inv w)))
    have e : D.Ghat.mul (D.Ghat.mul w (φ.toFun x).1) (D.rho.act (φ.toFun x).2 (D.Ghat.inv w)) =
        D.Ghat.mul (D.Ghat.mul (D.Ghat.mul w (φ.toFun x).1) (D.Ghat.inv w))
          (D.Ghat.mul w (D.rho.act (φ.toFun x).2 (D.Ghat.inv w))) := by
      simp only [mul_eq, inv_eq]
      group
    rw [e]
    exact D.Mhat.mul_mem (hM _ (φ.mem_Mhat x)).1 (D.That_sub_Mhat (hw.2 _))

end

theorem part2 : ∀ (D : DualLeviData.{v}) (WD : GroupObj.{v}) (π : GrpHom WD D.Gamma),
      (∀ φ : LParam D WD π, MhatConjugate φ φ) ∧
      (∀ φ ψ : LParam D WD π, MhatConjugate φ ψ → MhatConjugate ψ φ) ∧
      (∀ φ ψ χ : LParam D WD π, MhatConjugate φ ψ → MhatConjugate ψ χ → MhatConjugate φ χ) ∧
      ∃ (act : ∀ (w : D.Ghat.Carrier), IsGammaInvWeyl D w → NormalizesMhat D w →
          LParam D WD π → LParam D WD π),
        (∀ w hw hM φ x, (act w hw hM φ).toFun x = sdpConjLeft D.rho w (φ.toFun x)) ∧
        (∀ w, IsGammaInvWeyl D w →
          (∀ γ, D.That.mem (twistCocycle D.rho w γ)) ∧
          IsOneCocycle D.rho (twistCocycle D.rho w)) ∧
        (∀ w₁ w₂ hw₁ hw₂ hM₁ hM₂, SameWeyl D w₁ w₂ → ∀ φ,
          MhatConjugate (act w₁ hw₁ hM₁ φ) (act w₂ hw₂ hM₂ φ)) ∧
        (∀ w hw hM φ₁ φ₂, MhatConjugate φ₁ φ₂ →
          MhatConjugate (act w hw hM φ₁) (act w hw hM φ₂)) ∧
        (∀ w₁ w₂ hw₁ hw₂ hM₁ hM₂ hw₁₂ hM₁₂ φ,
          MhatConjugate (act (D.Ghat.mul w₁ w₂) hw₁₂ hM₁₂ φ)
            (act w₁ hw₁ hM₁ (act w₂ hw₂ hM₂ φ))) ∧
        (∀ w hw hM, D.Mhat.mem w → ∀ φ, MhatConjugate φ (act w hw hM φ)) ∧
        (∀ w hw hM, (∀ γ, D.rho.act γ w = w) → ∀ φ x,
          (act w hw hM φ).toFun x = naiveConj w (φ.toFun x)) := by
  intro D WD π
  refine ⟨mc_refl, mc_symm, mc_trans, actL, fun _ _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    refine ⟨hw.2, fun γ₁ γ₂ => ?_⟩
    unfold twistCocycle
    simp only [mul_eq, inv_eq, act_mul_g, act_mul_e, act_inv_e]
    group
  · intro w₁ w₂ hw₁ hw₂ hM₁ hM₂ hs φ
    refine ⟨D.Ghat.mul w₂ (D.Ghat.inv w₁), D.That_sub_Mhat hs, fun x => ?_⟩
    show sdpConjLeft D.rho w₂ (φ.toFun x) =
      sdpConjLeft D.rho (w₂ * w₁⁻¹) (sdpConjLeft D.rho w₁ (φ.toFun x))
    rw [conj_conj, inv_mul_cancel_right]
  · intro w hw hM φ₁ φ₂ h
    obtain ⟨m, hm, hx⟩ := h
    refine ⟨D.Ghat.mul (D.Ghat.mul w m) (D.Ghat.inv w), (hM m hm).1, fun x => ?_⟩
    show sdpConjLeft D.rho w (φ₂.toFun x) =
      sdpConjLeft D.rho (w * m * w⁻¹) (sdpConjLeft D.rho w (φ₁.toFun x))
    rw [hx, conj_conj, conj_conj, inv_mul_cancel_right]
  · intro w₁ w₂ hw₁ hw₂ hM₁ hM₂ hw₁₂ hM₁₂ φ
    apply mc_of_eq
    intro x
    show sdpConjLeft D.rho w₁ (sdpConjLeft D.rho w₂ (φ.toFun x)) =
      sdpConjLeft D.rho (w₁ * w₂) (φ.toFun x)
    rw [conj_conj]
  · intro w hw hM hmem φ
    exact ⟨w, hmem, fun x => rfl⟩
  · intro w hw hM hfix φ x
    show sdpConjLeft D.rho w (φ.toFun x) = naiveConj w (φ.toFun x)
    unfold sdpConjLeft naiveConj
    simp only [mul_eq, inv_eq, act_inv_e, hfix]

end OMA.S_mo_453475.Pf
namespace OMA.S_mo_453475.Pf

abbrev addGrpOf (G : Type) [AddGroup G] : GroupObj.{0} where
  Carrier := G
  one := 0
  mul a b := a + b
  inv a := -a
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  inv_mul := neg_add_cancel
  mul_inv := add_neg_cancel

abbrev grpOf (G : Type) [Group G] : GroupObj.{0} where
  Carrier := G
  one := 1
  mul a b := a * b
  inv a := a⁻¹
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul := inv_mul_cancel
  mul_inv := mul_inv_cancel

abbrev allPred (G : GroupObj.{0}) : SubgroupPred G :=
  ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ => trivial⟩

def tau3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def cyc3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

abbrev rhoA : GrpAutAction (addGrpOf (ZMod 2)) (grpOf (Equiv.Perm (Fin 3))) where
  act γ h := if γ = 0 then h else tau3 * h * tau3
  act_one h := if_pos rfl
  act_mul_grp := by decide
  act_mul_elem := by decide

abbrev DA : DualLeviData.{0} where
  Ghat := grpOf (Equiv.Perm (Fin 3))
  That := allPred _
  Mhat := allPred _
  That_sub_Mhat := fun _ => trivial
  Gamma := addGrpOf (ZMod 2)
  rho := rhoA
  rho_pres_That := fun _ _ _ => trivial
  rho_pres_Mhat := fun _ _ _ => trivial

def piA : GrpHom (addGrpOf (ZMod 2)) DA.Gamma := ⟨fun x => x, fun _ _ => rfl⟩

def phiA : LParam DA (addGrpOf (ZMod 2)) piA where
  toFun x := ((if x = 0 then 1 else tau3 : Equiv.Perm (Fin 3)), x)
  isHom := by unfold IsSdpHom; decide
  proj_eq _ := rfl
  mem_Mhat _ := trivial

theorem part3 : ∃ (D : DualLeviData.{0}) (WD : GroupObj.{0}) (π : GrpHom WD D.Gamma)
       (w : D.Ghat.Carrier) (_ : IsGammaInvWeyl D w) (_ : NormalizesMhat D w)
       (φ : LParam D WD π),
      IsSdpHom D (fun x => sdpConjLeft D.rho w (φ.toFun x)) ∧
      ¬ IsSdpHom D (fun x => naiveConj w (φ.toFun x)) := by
  refine ⟨DA, addGrpOf (ZMod 2), piA, (cyc3 : Equiv.Perm (Fin 3)),
    ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ => trivial⟩, fun _ _ => ⟨trivial, trivial⟩, phiA,
    fun x y => ?_, ?_⟩
  · show sdpConjLeft DA.rho _ (phiA.toFun ((addGrpOf (ZMod 2)).mul x y)) = _
    rw [phiA.isHom, conj_hom]
  · intro h
    have := h 1 1
    revert this
    decide

abbrev zeroPred : SubgroupPred (addGrpOf (ZMod 3)) where
  mem x := x = 0
  one_mem := rfl
  mul_mem := by
    intro a b ha hb
    show a + b = 0
    rw [ha, hb, add_zero]
  inv_mem := by
    intro a ha
    show -a = 0
    rw [ha, neg_zero]

abbrev rhoB : GrpAutAction (addGrpOf (ZMod 2)) (addGrpOf (ZMod 3)) where
  act γ h := if γ = 0 then h else -h
  act_one h := if_pos rfl
  act_mul_grp := by decide
  act_mul_elem := by decide

abbrev DB : DualLeviData.{0} where
  Ghat := addGrpOf (ZMod 3)
  That := zeroPred
  Mhat := zeroPred
  That_sub_Mhat := fun h => h
  Gamma := addGrpOf (ZMod 2)
  rho := rhoB
  rho_pres_That := by
    intro γ t ht
    have : t = 0 := ht
    subst this
    show (if γ = 0 then (0 : ZMod 3) else -0) = 0
    split_ifs <;> simp
  rho_pres_Mhat := by
    intro γ t ht
    have : t = 0 := ht
    subst this
    show (if γ = 0 then (0 : ZMod 3) else -0) = 0
    split_ifs <;> simp

theorem part4 : ∃ (D : DualLeviData.{0}) (w : D.Ghat.Carrier),
      InNormT D w ∧ NormalizesMhat D w ∧ ¬ IsGammaInvWeyl D w ∧
      ∃ (m : D.Ghat.Carrier) (γ : D.Gamma.Carrier),
        D.Mhat.mem m ∧ ¬ D.Mhat.mem (sdpConjLeft D.rho w (m, γ)).1 := by
  refine ⟨DB, (1 : ZMod 3), ?_, ?_, ?_, (0 : ZMod 3), (1 : ZMod 2), rfl, ?_⟩
  · intro t ht
    have : t = 0 := ht
    subst this
    exact ⟨by decide, by decide⟩
  · intro t ht
    have : t = 0 := ht
    subst this
    exact ⟨by decide, by decide⟩
  · intro h
    have := h.2 1
    revert this
    decide
  · decide

end OMA.S_mo_453475.Pf
namespace OMA.S_mo_453475.Pf

section
variable (L : LeviNormalizerData.{v})

def elt (a : L.GF.Carrier) (ha : L.MF.mem a) : (leviGroup L).Carrier := ⟨a, ha⟩

theorem rep_congr (σ : RepObj (leviGroup L)) (a b : (leviGroup L).Carrier) (h : a.1 = b.1)
    (x : σ.Space) : σ.act a x = σ.act b x := by
  rw [Subtype.ext h]

theorem rep_mul (σ : RepObj (leviGroup L)) (a b : (leviGroup L).Carrier) (x : σ.Space) :
    σ.act a (σ.act b x) = σ.act (elt L (a.1 * b.1) (L.MF.mul_mem a.2 b.2)) x :=
  (σ.act_mul a b x).symm

theorem rep_inv (σ : RepObj (leviGroup L)) (a : L.GF.Carrier) (ha : L.MF.mem a)
    (hb : L.MF.mem a⁻¹) (x : σ.Space) : σ.act (elt L a⁻¹ hb) (σ.act (elt L a ha) x) = x := by
  rw [rep_mul, rep_congr L σ _ (leviGroup L).one (by show a⁻¹ * a = (1 : L.GF.Carrier); group),
    σ.act_one]

theorem rep_inv' (σ : RepObj (leviGroup L)) (a : L.GF.Carrier) (ha : L.MF.mem a)
    (hb : L.MF.mem a⁻¹) (x : σ.Space) : σ.act (elt L a ha) (σ.act (elt L a⁻¹ hb) x) = x := by
  rw [rep_mul, rep_congr L σ _ (leviGroup L).one (by show a * a⁻¹ = (1 : L.GF.Carrier); group),
    σ.act_one]


theorem twist_act (n : L.GF.Carrier) (hn : L.NF.mem n) (σ : RepObj (leviGroup L))
    (m : (leviGroup L).Carrier) (x : σ.Space) :
    (twistRep L n hn σ).act m x = σ.act (elt L (n⁻¹ * m.1 * n) (L.NF_norm_MF hn m.2).1) x := rfl

theorem iso_i (n₁ n₂ : L.GF.Carrier) (hn₁ : L.NF.mem n₁) (hn₂ : L.NF.mem n₂)
    (hk : L.MF.mem (L.GF.mul n₂ (L.GF.inv n₁))) (σ : RepObj (leviGroup L)) :
    Nonempty (RepIso (twistRep L n₁ hn₁ σ) (twistRep L n₂ hn₂ σ)) := by
  have ha : L.MF.mem (n₂⁻¹ * n₁) := by
    have := (L.NF_norm_MF hn₁ (L.MF.inv_mem hk)).1
    simp only [mul_eq, inv_eq] at this
    have e : n₁⁻¹ * (n₂ * n₁⁻¹)⁻¹ * n₁ = n₂⁻¹ * n₁ := by group
    rw [e] at this
    exact this
  have hb : L.MF.mem (n₂⁻¹ * n₁)⁻¹ := L.MF.inv_mem ha
  exact ⟨{
    toFun := fun x => σ.act (elt L (n₂⁻¹ * n₁) ha) x
    invFun := fun x => σ.act (elt L (n₂⁻¹ * n₁)⁻¹ hb) x
    left_inv := fun x => rep_inv L σ _ ha hb x
    right_inv := fun x => rep_inv' L σ _ ha hb x
    equivar := fun m x => by
      show σ.act (elt L (n₂⁻¹ * n₁) ha)
          (σ.act (elt L (n₁⁻¹ * m.1 * n₁) (L.NF_norm_MF hn₁ m.2).1) x) =
        σ.act (elt L (n₂⁻¹ * m.1 * n₂) (L.NF_norm_MF hn₂ m.2).1)
          (σ.act (elt L (n₂⁻¹ * n₁) ha) x)
      refine (rep_mul L σ _ _ x).trans (Eq.trans ?_ (rep_mul L σ _ _ x).symm)
      apply rep_congr
      show n₂⁻¹ * n₁ * (n₁⁻¹ * m.1 * n₁) = n₂⁻¹ * m.1 * n₂ * (n₂⁻¹ * n₁)
      group }⟩

theorem iso_ii (n : L.GF.Carrier) (hn : L.NF.mem n) (hnM : L.MF.mem n)
    (σ : RepObj (leviGroup L)) : Nonempty (RepIso (twistRep L n hn σ) σ) := by
  have hb : L.MF.mem n⁻¹ := L.MF.inv_mem hnM
  exact ⟨{
    toFun := fun x => σ.act (elt L n hnM) x
    invFun := fun x => σ.act (elt L n⁻¹ hb) x
    left_inv := fun x => rep_inv L σ _ hnM hb x
    right_inv := fun x => rep_inv' L σ _ hnM hb x
    equivar := fun m x => by
      show σ.act (elt L n hnM) (σ.act (elt L (n⁻¹ * m.1 * n) (L.NF_norm_MF hn m.2).1) x) =
        σ.act m (σ.act (elt L n hnM) x)
      refine (rep_mul L σ _ _ x).trans (Eq.trans ?_ (rep_mul L σ _ _ x).symm)
      apply rep_congr
      show n * (n⁻¹ * m.1 * n) = m.1 * n
      group }⟩

theorem iso_iii (n₁ n₂ : L.GF.Carrier) (hn₁ : L.NF.mem n₁) (hn₂ : L.NF.mem n₂)
    (hn₁₂ : L.NF.mem (L.GF.mul n₁ n₂)) (σ : RepObj (leviGroup L)) :
    Nonempty (RepIso (twistRep L (L.GF.mul n₁ n₂) hn₁₂ σ)
          (twistRep L n₁ hn₁ (twistRep L n₂ hn₂ σ))) :=
  ⟨{
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    equivar := fun m x => by
      show σ.act _ x = σ.act _ x
      apply rep_congr
      show (n₁ * n₂)⁻¹ * m.1 * (n₁ * n₂) = n₂⁻¹ * (n₁⁻¹ * m.1 * n₁) * n₂
      group }⟩

end

theorem part5 : ∀ (L : LeviNormalizerData.{v}),
      (∀ n₁ n₂ hn₁ hn₂, L.MF.mem (L.GF.mul n₂ (L.GF.inv n₁)) →
        ∀ σ, Nonempty (RepIso (twistRep L n₁ hn₁ σ) (twistRep L n₂ hn₂ σ))) ∧
      (∀ n hn, L.MF.mem n → ∀ σ, Nonempty (RepIso (twistRep L n hn σ) σ)) ∧
      (∀ n₁ n₂ hn₁ hn₂ hn₁₂ σ,
        Nonempty (RepIso (twistRep L (L.GF.mul n₁ n₂) hn₁₂ σ)
          (twistRep L n₁ hn₁ (twistRep L n₂ hn₂ σ)))) ∧
      (∀ (D : DualLeviData.{v}) (WD : GroupObj.{v}) (π : GrpHom WD D.Gamma)
         (LLC : RepObj (leviGroup L) → LParam D WD π)
         (w₁ w₂ : D.Ghat.Carrier) (n₁ n₂ : L.GF.Carrier)
         (hn₁ : L.NF.mem n₁) (hn₂ : L.NF.mem n₂)
         (σ : RepObj (leviGroup L)) (ψ₁ ψ₂ : LParam D WD π),
        (∀ σ₁ σ₂, Nonempty (RepIso σ₁ σ₂) → MhatConjugate (LLC σ₁) (LLC σ₂)) →
        SameWeyl D w₁ w₂ →
        L.MF.mem (L.GF.mul n₂ (L.GF.inv n₁)) →
        (∀ x, ψ₁.toFun x = sdpConjLeft D.rho w₁ ((LLC σ).toFun x)) →
        (∀ x, ψ₂.toFun x = sdpConjLeft D.rho w₂ ((LLC σ).toFun x)) →
        MhatConjugate (LLC (twistRep L n₁ hn₁ σ)) ψ₁ →
        MhatConjugate (LLC (twistRep L n₂ hn₂ σ)) ψ₂ ∧
        (Nonempty (RepIso (twistRep L n₂ hn₂ σ) σ) → MhatConjugate (LLC σ) ψ₂) ∧
        ((∀ σ₁ σ₂, MhatConjugate (LLC σ₁) (LLC σ₂) → Nonempty (RepIso σ₁ σ₂)) →
          MhatConjugate (LLC σ) ψ₂ → Nonempty (RepIso (twistRep L n₂ hn₂ σ) σ))) := by
  intro L
  refine ⟨fun n₁ n₂ hn₁ hn₂ hk σ => iso_i L n₁ n₂ hn₁ hn₂ hk σ,
    fun n hn hnM σ => iso_ii L n hn hnM σ,
    fun n₁ n₂ hn₁ hn₂ hn₁₂ σ => iso_iii L n₁ n₂ hn₁ hn₂ hn₁₂ σ, ?_⟩
  intro D WD π LLC w₁ w₂ n₁ n₂ hn₁ hn₂ σ ψ₁ ψ₂ hLLC hW hk h1 h2 hc
  have h12 : MhatConjugate ψ₁ ψ₂ := by
    refine ⟨D.Ghat.mul w₂ (D.Ghat.inv w₁), D.That_sub_Mhat hW, fun x => ?_⟩
    rw [h2, h1]
    show sdpConjLeft D.rho w₂ _ = sdpConjLeft D.rho (w₂ * w₁⁻¹) (sdpConjLeft D.rho w₁ _)
    rw [conj_conj, inv_mul_cancel_right]
  have hA : MhatConjugate (LLC (twistRep L n₂ hn₂ σ)) ψ₂ := by
    have e := hLLC _ _ (iso_i L n₁ n₂ hn₁ hn₂ hk σ)
    exact mc_trans _ _ _ (mc_symm _ _ e) (mc_trans _ _ _ hc h12)
  refine ⟨hA, fun hiso => ?_, fun hrefl hσ => ?_⟩
  · exact mc_trans _ _ _ (mc_symm _ _ (hLLC _ _ hiso)) hA
  · exact hrefl _ _ (mc_trans _ _ _ hA (mc_symm _ _ hσ))

end OMA.S_mo_453475.Pf

theorem OMA.solution : type_of% @OMA.S_mo_453475.main :=
  ⟨OMA.S_mo_453475.Pf.part1, OMA.S_mo_453475.Pf.part2, OMA.S_mo_453475.Pf.part3,
    OMA.S_mo_453475.Pf.part4, OMA.S_mo_453475.Pf.part5⟩
