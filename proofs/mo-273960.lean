import OMAStatements.S_mo_273960
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

namespace OMA_mo_273960

open OMA.S_mo_273960

private lemma inCommSubgroup_conj {G : Type} [Group G] {a : G} (g : G) (ha : InCommSubgroup a) :
    InCommSubgroup (g * a * g⁻¹) := by
  induction ha with
  | one =>
    simpa using InCommSubgroup.one (G := G)
  | comm x y =>
    have h : g * (x * y * x⁻¹ * y⁻¹) * g⁻¹ =
        (g * x * g⁻¹) * (g * y * g⁻¹) * (g * x * g⁻¹)⁻¹ * (g * y * g⁻¹)⁻¹ := by
      group
    rw [h]
    exact InCommSubgroup.comm _ _
  | @mul u v _ _ ih1 ih2 =>
    have h : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
    rw [h]
    exact InCommSubgroup.mul ih1 ih2
  | @inv u _ ih =>
    have h : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
    rw [h]
    exact InCommSubgroup.inv ih

private def commSubgroup (G : Type) [Group G] : Subgroup G where
  carrier := { g | InCommSubgroup g }
  one_mem' := InCommSubgroup.one
  mul_mem' ha hb := InCommSubgroup.mul ha hb
  inv_mem' ha := InCommSubgroup.inv ha

private instance commSubgroup_normal (G : Type) [Group G] : (commSubgroup G).Normal where
  conj_mem _ ha g := inCommSubgroup_conj g ha

private lemma part1 (G : Type) [Group G] :
    IsPerfect G ↔
      ∀ (A : Type) [AddCommGroup A] (f : G → A),
        (∀ x y : G, f (x * y) = f x + f y) → ∀ g : G, f g = 0 := by
  constructor
  · intro hperf A _ f hf g
    have hf1 : f 1 = 0 := by
      have h := hf 1 1
      rw [mul_one] at h
      exact add_left_cancel (h.symm.trans (add_zero (f 1)).symm)
    have hfinv : ∀ x : G, f x⁻¹ = -f x := by
      intro x
      have h := hf x x⁻¹
      rw [mul_inv_cancel, hf1] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    have hg := hperf g
    induction hg with
    | one => exact hf1
    | comm x y =>
      rw [hf, hf, hf, hfinv, hfinv]
      abel
    | mul _ _ ih1 ih2 =>
      rw [hf, ih1, ih2, add_zero]
    | inv _ ih =>
      rw [hfinv, ih, neg_zero]
  · intro hall g
    letI : CommGroup (G ⧸ commSubgroup G) :=
      { QuotientGroup.Quotient.group (commSubgroup G) with
        mul_comm := fun a b => by
          induction a using QuotientGroup.induction_on with
          | H x =>
            induction b using QuotientGroup.induction_on with
            | H y =>
              change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
              rw [QuotientGroup.eq]
              have h : (x * y)⁻¹ * (y * x) = y⁻¹ * x⁻¹ * y * x := by group
              rw [h]
              simpa [commSubgroup] using InCommSubgroup.comm y⁻¹ x⁻¹ }
    let f : G → Additive (G ⧸ commSubgroup G) := fun x => Additive.ofMul (QuotientGroup.mk x)
    have hf : ∀ x y : G, f (x * y) = f x + f y := fun _ _ => rfl
    have h0 := hall (Additive (G ⧸ commSubgroup G)) f hf g
    have hmk : (QuotientGroup.mk g : G ⧸ commSubgroup G) = 1 := h0
    exact (QuotientGroup.eq_one_iff g).mp hmk

-- Helper lemmas for CentralExtension
private lemma ext_ι_zero {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) : ext.ι 0 = 1 := by
  have h := ext.ι_add 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one (ext.ι 0)).symm)

private lemma ext_ι_neg {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (a : A) : ext.ι (-a) = (ext.ι a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ext.ι_add, neg_add_cancel, ext_ι_zero]

private lemma ext_π_ι {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (a : A) : ext.π (ext.ι a) = 1 :=
  (ext.exact (ext.ι a)).mpr ⟨a, rfl⟩

private lemma cocycle_one_left {G A : Type} [Group G] [AddCommGroup A]
    (c : cocycle2Subgroup G A) (z : G) : c.val 1 z = c.val 1 1 := by
  have h := c.2 1 1 z
  simp only [one_mul, sub_self, zero_add] at h
  exact sub_eq_zero.mp h

private lemma cocycle_one_right {G A : Type} [Group G] [AddCommGroup A]
    (c : cocycle2Subgroup G A) (x : G) : c.val x 1 = c.val 1 1 := by
  have h := c.2 x 1 1
  simp only [mul_one] at h
  have h' : c.val 1 1 - c.val x 1 = c.val 1 1 - c.val x 1 + c.val x 1 - c.val x 1 := by abel
  rw [h] at h'
  exact (sub_eq_zero.mp h').symm

-- Factor set of a central extension given a set-theoretic section
private noncomputable def extSection {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (g : G) : E :=
  Classical.choose (ext.π_surj g)

private lemma extSection_spec {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (g : G) : ext.π (extSection ext g) = g :=
  Classical.choose_spec (ext.π_surj g)

private noncomputable def factorSet {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (x y : G) : A :=
  Classical.choose ((ext.exact (extSection ext x * extSection ext y * (extSection ext (x * y))⁻¹)).mp (by
    rw [map_mul, map_mul, map_inv, extSection_spec, extSection_spec, extSection_spec, mul_inv_cancel]))

private lemma factorSet_spec {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (x y : G) :
    ext.ι (factorSet ext x y) * extSection ext (x * y) = extSection ext x * extSection ext y := by
  have h : ext.ι (factorSet ext x y) =
      extSection ext x * extSection ext y * (extSection ext (x * y))⁻¹ :=
    Classical.choose_spec ((ext.exact _).mp (by
      rw [map_mul, map_mul, map_inv, extSection_spec, extSection_spec, extSection_spec, mul_inv_cancel]))
  rw [h, inv_mul_cancel_right]

private noncomputable def factorSetCocycle {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) : cocycle2Subgroup G A :=
  ⟨factorSet ext, fun x y z => by
    apply ext.ι_inj
    rw [ext_ι_zero]
    have hL : ext.ι (factorSet ext x y + factorSet ext (x * y) z) * extSection ext (x * y * z) =
        extSection ext x * extSection ext y * extSection ext z := by
      rw [ext.ι_add, mul_assoc, factorSet_spec, ← mul_assoc, factorSet_spec]
    have hR : ext.ι (factorSet ext y z + factorSet ext x (y * z)) * extSection ext (x * (y * z)) =
        extSection ext x * (extSection ext y * extSection ext z) := by
      rw [ext.ι_add, mul_assoc, factorSet_spec, ← mul_assoc,
          ext.central (factorSet ext y z) (extSection ext x), mul_assoc, factorSet_spec]
    rw [mul_assoc x y z, mul_assoc (extSection ext x)] at hL
    have heq : ext.ι (factorSet ext x y + factorSet ext (x * y) z) =
        ext.ι (factorSet ext y z + factorSet ext x (y * z)) :=
      mul_right_cancel (hL.trans hR.symm)
    have ha : factorSet ext x y + factorSet ext (x * y) z =
        factorSet ext y z + factorSet ext x (y * z) := ext.ι_inj heq
    have h0 : factorSet ext y z - factorSet ext (x * y) z +
        factorSet ext x (y * z) - factorSet ext x y = 0 := by
      rw [show factorSet ext y z - factorSet ext (x * y) z +
          factorSet ext x (y * z) - factorSet ext x y =
          (factorSet ext y z + factorSet ext x (y * z)) -
          (factorSet ext x y + factorSet ext (x * y) z) by abel, ha, sub_self]
    rw [h0, ext_ι_zero]⟩

private noncomputable def fiberCoord {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (e : E) : A :=
  Classical.choose ((ext.exact (e * (extSection ext (ext.π e))⁻¹)).mp (by
    rw [map_mul, map_inv, extSection_spec, mul_inv_cancel]))

private lemma fiberCoord_spec {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (e : E) :
    ext.ι (fiberCoord ext e) * extSection ext (ext.π e) = e := by
  have h : ext.ι (fiberCoord ext e) = e * (extSection ext (ext.π e))⁻¹ :=
    Classical.choose_spec ((ext.exact _).mp (by
      rw [map_mul, map_inv, extSection_spec, mul_inv_cancel]))
  rw [h, inv_mul_cancel_right]

private lemma fiberCoord_mul {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (e₁ e₂ : E) :
    fiberCoord ext (e₁ * e₂) =
      fiberCoord ext e₁ + fiberCoord ext e₂ + factorSet ext (ext.π e₁) (ext.π e₂) := by
  apply ext.ι_inj
  apply mul_right_cancel (b := extSection ext (ext.π (e₁ * e₂)))
  rw [fiberCoord_spec, map_mul, ext.ι_add, ext.ι_add, mul_assoc, mul_assoc, factorSet_spec]
  calc e₁ * e₂ = (ext.ι (fiberCoord ext e₁) * extSection ext (ext.π e₁)) *
        (ext.ι (fiberCoord ext e₂) * extSection ext (ext.π e₂)) := by
          rw [fiberCoord_spec, fiberCoord_spec]
    _ = ext.ι (fiberCoord ext e₁) * (ext.ι (fiberCoord ext e₂) *
        (extSection ext (ext.π e₁) * extSection ext (ext.π e₂))) := by
          rw [mul_assoc, ← mul_assoc (extSection ext (ext.π e₁)),
              ← ext.central (fiberCoord ext e₂) (extSection ext (ext.π e₁)), mul_assoc]

private lemma fiberCoord_ι_clean {A E G : Type} [AddCommGroup A] [Group E] [Group G]
    (ext : CentralExtension A E G) (a : A) :
    fiberCoord ext (ext.ι a) - fiberCoord ext 1 = a := by
  apply ext.ι_inj
  apply mul_right_cancel (b := extSection ext 1)
  have ha := fiberCoord_spec ext (ext.ι a)
  rw [ext_π_ι] at ha
  have h1 := fiberCoord_spec ext 1
  rw [map_one] at h1
  calc ext.ι (fiberCoord ext (ext.ι a) - fiberCoord ext 1) * extSection ext 1
      = ext.ι (fiberCoord ext (ext.ι a)) * ((ext.ι (fiberCoord ext 1))⁻¹ * extSection ext 1) := by
          rw [sub_eq_add_neg, ext.ι_add, ext_ι_neg, mul_assoc]
    _ = (ext.ι (fiberCoord ext (ext.ι a)) * extSection ext 1) * (ext.ι (fiberCoord ext 1))⁻¹ := by
          rw [← ext_ι_neg, ext.central (-fiberCoord ext 1), ext_ι_neg, mul_assoc]
    _ = ext.ι a * (ext.ι (fiberCoord ext 1))⁻¹ := by rw [ha]
    _ = ext.ι a * extSection ext 1 := by
          congr 1
          exact inv_eq_of_mul_eq_one_right h1

-- Part 2: Transgression isomorphism H2 E B ≃+ (A →+ B)
private noncomputable def pullbackCocycle {S E B : Type} [Group S] [Group E] [AddCommGroup B]
    (π : S →* E) (c : cocycle2Subgroup E B) : cocycle2Subgroup S B :=
  ⟨fun s t => c.val (π s) (π t), fun x y z => by
    simp only [map_mul]; exact c.2 (π x) (π y) (π z)⟩

private lemma part2 (A S E B : Type) [AddCommGroup A] [Group S] [Group E] [AddCommGroup B]
    (hS : IsSuperperfect S) (ext : CentralExtension A S E) :
    Nonempty (H2 E B ≃+ (A →+ B)) := by
  have hβ_exists : ∀ c : cocycle2Subgroup E B,
      ∃ β : S → B, ∀ s t : S, c.val (ext.π s) (ext.π t) = β s + β t - β (s * t) :=
    fun c => hS.2 B (pullbackCocycle ext.π c)
  have hβ_unique : ∀ (c : cocycle2Subgroup E B) (β₁ β₂ : S → B),
      (∀ s t : S, c.val (ext.π s) (ext.π t) = β₁ s + β₁ t - β₁ (s * t)) →
      (∀ s t : S, c.val (ext.π s) (ext.π t) = β₂ s + β₂ t - β₂ (s * t)) →
      ∀ s : S, β₁ s = β₂ s := by
    intro c β₁ β₂ h1 h2 s
    have hhom : ∀ x y : S, (β₁ (x * y) - β₂ (x * y)) = (β₁ x - β₂ x) + (β₁ y - β₂ y) := by
      intro x y
      have e1 := h1 x y
      have e2 := h2 x y
      have : β₁ x + β₁ y - β₁ (x * y) = β₂ x + β₂ y - β₂ (x * y) := e1.symm.trans e2
      have h' : β₁ (x * y) - β₂ (x * y) - ((β₁ x - β₂ x) + (β₁ y - β₂ y)) =
          (β₂ x + β₂ y - β₂ (x * y)) - (β₁ x + β₁ y - β₁ (x * y)) := by abel
      rw [this, sub_self] at h'
      exact eq_of_sub_eq_zero h'
    exact sub_eq_zero.mp ((part1 S).mp hS.1 B (fun x => β₁ x - β₂ x) hhom s)
  let getβ : cocycle2Subgroup E B → (S → B) := fun c => Classical.choose (hβ_exists c)
  have getβ_spec : ∀ c s t, c.val (ext.π s) (ext.π t) = getβ c s + getβ c t - getβ c (s * t) :=
    fun c => Classical.choose_spec (hβ_exists c)
  have getβ_one : ∀ c : cocycle2Subgroup E B, getβ c 1 = c.val 1 1 := by
    intro c
    have h := getβ_spec c 1 1
    simp only [map_one, mul_one, add_sub_cancel_right] at h
    exact h.symm
  let toHomRaw : cocycle2Subgroup E B →+ (A →+ B) :=
    { toFun := fun c =>
        { toFun := fun a => getβ c (ext.ι a) - getβ c 1
          map_zero' := by rw [ext_ι_zero, sub_self]
          map_add' := fun a b => by
            have h := getβ_spec c (ext.ι a) (ext.ι b)
            rw [ext_π_ι, ext_π_ι, ← ext.ι_add, ← getβ_one c] at h
            have : getβ c (ext.ι (a + b)) = getβ c (ext.ι a) + getβ c (ext.ι b) - getβ c 1 := by
              have h' : getβ c (ext.ι (a + b)) - (getβ c (ext.ι a) + getβ c (ext.ι b) - getβ c 1) =
                  getβ c 1 - (getβ c (ext.ι a) + getβ c (ext.ι b) - getβ c (ext.ι (a + b))) := by abel
              rw [← h, sub_self] at h'
              exact eq_of_sub_eq_zero h'
            rw [this]; abel }
      map_zero' := by
        ext a
        have h0 : ∀ s : S, getβ 0 s = 0 :=
          hβ_unique 0 (getβ 0) (fun _ => 0) (getβ_spec 0) (fun _ _ => by simp)
        simp [h0]
      map_add' := fun c₁ c₂ => by
        ext a
        have hadd : ∀ s : S, getβ (c₁ + c₂) s = getβ c₁ s + getβ c₂ s :=
          hβ_unique (c₁ + c₂) (getβ (c₁ + c₂)) (fun s => getβ c₁ s + getβ c₂ s) (getβ_spec (c₁ + c₂))
            (fun s t => by
              change c₁.val (ext.π s) (ext.π t) + c₂.val (ext.π s) (ext.π t) = _
              rw [getβ_spec c₁ s t, getβ_spec c₂ s t]; abel)
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, hadd]
        abel }
  have hker : coboundary2Subgroup E B ≤ toHomRaw.ker := by
    rintro c ⟨γ, hγ⟩
    rw [AddMonoidHom.mem_ker]
    ext a
    have hβ : ∀ s : S, getβ c s = γ (ext.π s) :=
      hβ_unique c (getβ c) (fun s => γ (ext.π s)) (getβ_spec c) (fun s t => by
        rw [map_mul]; exact hγ (ext.π s) (ext.π t))
    simp only [toHomRaw, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.zero_apply,
      hβ, ext_π_ι, map_one, sub_self]
  let Φ : H2 E B →+ (A →+ B) := QuotientAddGroup.lift (coboundary2Subgroup E B) toHomRaw hker
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using QuotientAddGroup.induction_on with
    | H c =>
      rw [QuotientAddGroup.eq_zero_iff]
      have h0 : ∀ a : A, getβ c (ext.ι a) = getβ c 1 := fun a => by
        have ha : getβ c (ext.ι a) - getβ c 1 = 0 := congrArg (fun f => f a) hq
        exact sub_eq_zero.mp ha
      refine ⟨fun x => getβ c (extSection ext x), fun x y => ?_⟩
      have hsec := factorSet_spec ext x y
      have hspec := getβ_spec c (extSection ext x) (extSection ext y)
      rw [extSection_spec, extSection_spec] at hspec
      rw [hspec, ← hsec]
      have hshift := getβ_spec c (ext.ι (factorSet ext x y)) (extSection ext (x * y))
      rw [ext_π_ι, cocycle_one_left, ← getβ_one c, h0] at hshift
      have heq : getβ c (ext.ι (factorSet ext x y) * extSection ext (x * y)) =
          getβ c (extSection ext (x * y)) := by
        have h' : getβ c (ext.ι (factorSet ext x y) * extSection ext (x * y)) -
            getβ c (extSection ext (x * y)) =
            getβ c 1 - (getβ c 1 + getβ c (extSection ext (x * y)) -
              getβ c (ext.ι (factorSet ext x y) * extSection ext (x * y))) := by abel
        rw [← hshift, sub_self] at h'
        exact eq_of_sub_eq_zero h'
      rw [heq]
  have hΦ_surj : Function.Surjective Φ := by
    intro φ
    let c : cocycle2Subgroup E B :=
      ⟨fun x y => -φ (factorSet ext x y), fun x y z => by
        have h := (factorSetCocycle ext).2 x y z
        have h' := congrArg φ h
        dsimp only [factorSetCocycle] at h'
        simp only [map_add, map_sub, map_zero] at h'
        calc -φ (factorSet ext y z) - -φ (factorSet ext (x * y) z) +
              -φ (factorSet ext x (y * z)) - -φ (factorSet ext x y)
            = -(φ (factorSet ext y z) - φ (factorSet ext (x * y) z) +
                φ (factorSet ext x (y * z)) - φ (factorSet ext x y)) := by abel
          _ = 0 := by rw [h', neg_zero]⟩
    refine ⟨QuotientAddGroup.mk c, ?_⟩
    have hβ : ∀ s : S, getβ c s = φ (fiberCoord ext s) :=
      hβ_unique c (getβ c) (fun s => φ (fiberCoord ext s)) (getβ_spec c) (fun s t => by
        change -φ (factorSet ext (ext.π s) (ext.π t)) =
          φ (fiberCoord ext s) + φ (fiberCoord ext t) - φ (fiberCoord ext (s * t))
        rw [fiberCoord_mul, map_add, map_add]; abel)
    ext a
    change getβ c (ext.ι a) - getβ c 1 = φ a
    rw [hβ, hβ, ← map_sub, fiberCoord_ι_clean]
  exact ⟨AddEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

-- Part 3: Rigidity of superperfect groups under central extensions
private lemma part3 (A SE S : Type) [AddCommGroup A] [Group SE] [Group S]
    (hS : IsSuperperfect S) (ext : CentralExtension A SE S) :
    (∃! s : S →* SE, ∀ x : S, ext.π (s x) = x) ∧
    Nonempty (SE ≃* (Multiplicative A × S)) ∧
    ((∃ a : A, a ≠ 0) → ¬ IsPerfect SE) ∧
    (∀ F : GroupHomologyFunctor,
      letI : AddCommGroup (F.obj SE) := F.instAddCommGroup SE
      letI : AddCommGroup (F.obj S) := F.instAddCommGroup S
      Nonempty (F.obj SE ≃+ (F.obj S × (F.map ext.π).ker)) ∧
      ((∃ v : F.obj S, v ≠ 0) → ∃ w : F.obj SE, w ≠ 0)) := by
  obtain ⟨β, hβ⟩ := hS.2 A (factorSetCocycle ext)
  let s : S →* SE :=
    { toFun := fun x => ext.ι (-β x) * extSection ext x
      map_one' := by
        have h1 : factorSet ext 1 1 = β 1 := by
          have := hβ 1 1
          simp only [mul_one, add_sub_cancel_right] at this
          exact this
        have hsec1 : ext.ι (factorSet ext 1 1) * extSection ext 1 =
            extSection ext 1 * extSection ext 1 := by
          simpa using factorSet_spec ext 1 1
        have hsec_eq : extSection ext 1 = ext.ι (β 1) := by
          rw [← h1]
          exact (mul_right_cancel hsec1).symm
        rw [hsec_eq, ← ext.ι_add, neg_add_cancel, ext_ι_zero]
      map_mul' := fun x y => by
        have hf : factorSet ext x y = β x + β y - β (x * y) := hβ x y
        calc ext.ι (-β (x * y)) * extSection ext (x * y)
            = ext.ι (-(β x + β y) + factorSet ext x y) * extSection ext (x * y) := by
                congr 2; rw [hf]; abel
          _ = ext.ι (-β x) * (ext.ι (-β y) * (ext.ι (factorSet ext x y) * extSection ext (x * y))) := by
                rw [neg_add, ext.ι_add, ext.ι_add, mul_assoc, mul_assoc]
          _ = ext.ι (-β x) * (ext.ι (-β y) * (extSection ext x * extSection ext y)) := by
                rw [factorSet_spec]
          _ = (ext.ι (-β x) * extSection ext x) * (ext.ι (-β y) * extSection ext y) := by
                rw [← mul_assoc (ext.ι (-β y)), ext.central (-β y) (extSection ext x),
                    mul_assoc, mul_assoc] }
  have hs_sec : ∀ x : S, ext.π (s x) = x := fun x => by
    simp only [s, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, ext_π_ι, extSection_spec, one_mul]
  have hs_uniq : ∀ s' : S →* SE, (∀ x : S, ext.π (s' x) = x) → s' = s := by
    intro s' hs'
    have hker : ∀ x : S, ∃ a : A, ext.ι a = s' x * (s x)⁻¹ := fun x =>
      (ext.exact _).mp (by rw [map_mul, map_inv, hs' x, hs_sec x, mul_inv_cancel])
    let f : S → A := fun x => Classical.choose (hker x)
    have hf_spec : ∀ x : S, ext.ι (f x) = s' x * (s x)⁻¹ := fun x => Classical.choose_spec (hker x)
    have hf_hom : ∀ x y : S, f (x * y) = f x + f y := fun x y => by
      apply ext.ι_inj
      rw [ext.ι_add, hf_spec, hf_spec, hf_spec, map_mul, map_mul, mul_inv_rev]
      calc s' x * s' y * ((s y)⁻¹ * (s x)⁻¹)
          = s' x * (s' y * (s y)⁻¹) * (s x)⁻¹ := by group
        _ = s' x * ext.ι (f y) * (s x)⁻¹ := by rw [hf_spec]
        _ = s' x * (s x)⁻¹ * ext.ι (f y) := by rw [mul_assoc, ext.central (f y), ← mul_assoc]
        _ = s' x * (s x)⁻¹ * (s' y * (s y)⁻¹) := by rw [hf_spec]
    ext x
    have h0 : f x = 0 := (part1 S).mp hS.1 A f hf_hom x
    have heq := hf_spec x
    rw [h0, ext_ι_zero] at heq
    exact eq_of_mul_inv_eq_one heq.symm
  -- Splitting SE ≃* (Multiplicative A × S)
  let toProd_a : SE → A := fun e =>
    Classical.choose ((ext.exact (e * (s (ext.π e))⁻¹)).mp (by
      rw [map_mul, map_inv, hs_sec, mul_inv_cancel]))
  have toProd_a_spec : ∀ e : SE, ext.ι (toProd_a e) * s (ext.π e) = e := fun e => by
    have h : ext.ι (toProd_a e) = e * (s (ext.π e))⁻¹ :=
      Classical.choose_spec ((ext.exact _).mp (by
        rw [map_mul, map_inv, hs_sec, mul_inv_cancel]))
    rw [h, inv_mul_cancel_right]
  let mulEquiv : SE ≃* (Multiplicative A × S) :=
    { toFun := fun e => (Multiplicative.ofAdd (toProd_a e), ext.π e)
      invFun := fun p => ext.ι (Multiplicative.toAdd p.1) * s p.2
      left_inv := fun e => toProd_a_spec e
      right_inv := fun ⟨a, x⟩ => by
        apply Prod.ext
        · change Multiplicative.ofAdd (toProd_a (ext.ι (Multiplicative.toAdd a) * s x)) = a
          have h : toProd_a (ext.ι (Multiplicative.toAdd a) * s x) = Multiplicative.toAdd a := by
            apply ext.ι_inj
            apply mul_right_cancel (b := s x)
            have hs1 := toProd_a_spec (ext.ι (Multiplicative.toAdd a) * s x)
            rw [map_mul, ext_π_ι, hs_sec, one_mul] at hs1
            exact hs1
          rw [h]; rfl
        · simp [map_mul, ext_π_ι, hs_sec]
      map_mul' := fun e₁ e₂ => by
        apply Prod.ext
        · change Multiplicative.ofAdd (toProd_a (e₁ * e₂)) =
            Multiplicative.ofAdd (toProd_a e₁ + toProd_a e₂)
          congr 1
          apply ext.ι_inj
          apply mul_right_cancel (b := s (ext.π (e₁ * e₂)))
          rw [toProd_a_spec, map_mul, map_mul, ext.ι_add]
          calc e₁ * e₂ = (ext.ι (toProd_a e₁) * s (ext.π e₁)) *
                (ext.ι (toProd_a e₂) * s (ext.π e₂)) := by
                  rw [toProd_a_spec, toProd_a_spec]
            _ = ext.ι (toProd_a e₁) * ext.ι (toProd_a e₂) * (s (ext.π e₁) * s (ext.π e₂)) := by
                  rw [mul_assoc, ← mul_assoc (s (ext.π e₁)),
                      ← ext.central (toProd_a e₂) (s (ext.π e₁))]
                  group
        · exact map_mul ext.π e₁ e₂ }
  refine ⟨⟨s, hs_sec, hs_uniq⟩, ⟨mulEquiv⟩, ?_, ?_⟩
  · rintro ⟨a, ha⟩ hperf
    let f : SE → A := fun e => Multiplicative.toAdd (mulEquiv e).1
    have hf : ∀ x y : SE, f (x * y) = f x + f y := fun x y => by
      simp [f, map_mul]
    have h0 := (part1 SE).mp hperf A f hf (ext.ι a)
    have hval : f (ext.ι a) = a := by
      have h := mulEquiv.right_inv (Multiplicative.ofAdd a, 1)
      have : ext.ι a = mulEquiv.symm (Multiplicative.ofAdd a, 1) := by
        change ext.ι a = ext.ι a * s 1
        rw [map_one, mul_one]
      rw [this]
      dsimp only [f]
      rw [mulEquiv.apply_symm_apply]
      rfl
    exact ha (hval.symm.trans h0)
  · intro F
    letI : AddCommGroup (F.obj SE) := F.instAddCommGroup SE
    letI : AddCommGroup (F.obj S) := F.instAddCommGroup S
    have hsecF : ∀ v : F.obj S, F.map ext.π (F.map s v) = v := fun v => by
      rw [← F.map_comp]
      have hcomp : ext.π.comp s = MonoidHom.id S := by ext x; exact hs_sec x
      rw [hcomp, F.map_id]
    let eF : F.obj SE ≃+ (F.obj S × (F.map ext.π).ker) :=
      { toFun := fun x =>
          (F.map ext.π x, ⟨x - F.map s (F.map ext.π x), by
            rw [AddMonoidHom.mem_ker, map_sub, hsecF, sub_self]⟩)
        invFun := fun p => F.map s p.1 + p.2.1
        left_inv := fun x => by simp
        right_inv := fun ⟨v, ⟨k, hk⟩⟩ => by
          apply Prod.ext
          · simp [map_add, hsecF, AddMonoidHom.mem_ker.mp hk]
          · apply Subtype.ext
            simp [map_add, hsecF, AddMonoidHom.mem_ker.mp hk]
        map_add' := fun x y => by
          apply Prod.ext
          · simp [map_add]
          · apply Subtype.ext
            simp [map_add]; abel }
    refine ⟨⟨eF⟩, fun ⟨v, hv⟩ => ⟨F.map s v, fun h0 => hv ?_⟩⟩
    have := congrArg (F.map ext.π) h0
    rw [hsecF, map_zero] at this
    exact this

private lemma part4 :
    Function.Surjective parityZMod48 ∧
    ∀ x : ZMod 48, parityZMod48 x = 0 ↔ ∃ y : ZMod 48, mulTwoZMod48 y = x := by
  decide

end OMA_mo_273960

theorem OMA.solution : type_of% @OMA.S_mo_273960.main := by
  exact ⟨OMA_mo_273960.part1, OMA_mo_273960.part2, OMA_mo_273960.part3, OMA_mo_273960.part4⟩
