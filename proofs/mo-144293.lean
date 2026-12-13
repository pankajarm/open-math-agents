import OMAStatements.S_mo_144293
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_144293

section Gen

variable {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}

theorem castZ (X : GrComplex A) (i j : Int) (e : i = j) :
    cast (congrArg (fun j => (X.obj j).carrier) e) (X.obj i).zero = (X.obj j).zero := by
  subst e; rfl

theorem castAct (X : GrComplex A) (i j : Int) (e : i = j) (a : C) (x : (X.obj i).carrier) :
    cast (congrArg (fun j => (X.obj j).carrier) e) ((X.obj i).act a x) =
      (X.obj j).act a (cast (congrArg (fun j => (X.obj j).carrier) e) x) := by
  subst e; rfl

theorem castInj (X : GrComplex A) (i j : Int) (e : i = j) (x y : (X.obj i).carrier)
    (h : cast (congrArg (fun j => (X.obj j).carrier) e) x =
      cast (congrArg (fun j => (X.obj j).carrier) e) y) : x = y := by
  subst e; exact h

def zeroHom (M N : GrMod A) : GrHom M N where
  fn := fun _ => N.zero
  map_zero := rfl
  map_add := fun _ _ => (N.add_zero _).symm
  map_smul := fun c _ => (N.smul_zero_right c).symm
  map_act := fun a _ => (N.act_zero_right a).symm
  map_hom := fun n _ _ => N.isHom_zero n

theorem extBoth (M : GrMod A) (I : GrComplex A) (i : Int)
    (hz : ExtZero M I i) (hn : ExtNonzero M I i) : False := by
  obtain ⟨f, hf, hg⟩ := hn
  obtain ⟨g, hg'⟩ := hz f hf
  obtain ⟨x, hx⟩ := hg g
  exact hx (hg' x)

theorem cohBoth (X : GrComplex A) (i : Int)
    (hn : HasNonzeroCohom X i) (hz : HasZeroCohom X i) : False := by
  obtain ⟨x, hx, hy⟩ := hn
  obtain ⟨y, hy'⟩ := hz x hx
  exact hy y hy'

theorem topInjDim (I : GrComplex A) (d : Int) (hmin : IsMinimalComplex I)
    (htop : HasTopDeg I d) : HasInjDim I d := by
  obtain ⟨hvan, n, x0, hx0, hne⟩ := htop
  refine ⟨?_, ?_⟩
  · intro M i hi f _
    refine ⟨zeroHom M (I.obj (i - 1)), fun x => ?_⟩
    exact (hvan (i - 1 + 1) (by omega) _).trans (hvan (i - 1 + 1) (by omega) _).symm
  · refine ⟨I.obj d, ⟨fun x => x, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ h => h⟩, fun x => hvan (d + 1) (by omega) _, ?_⟩
    intro g
    by_contra hall
    push Not at hall
    have hy : (I.obj (d - 1)).isHom n (g.fn x0) := g.map_hom n x0 hx0
    have hyne : g.fn x0 ≠ (I.obj (d - 1)).zero := by
      intro h0
      have h1 := hall x0
      rw [h0, (I.d (d - 1)).map_zero, ← castZ I d (d - 1 + 1) (Int.sub_add_cancel d 1).symm]
        at h1
      exact hne (castInj I _ _ (Int.sub_add_cancel d 1).symm _ _ h1).symm
    obtain ⟨m, a, _, hane, hker⟩ := hmin (d - 1) n (g.fn x0) hy hyne
    have h2 := hall ((I.obj d).act a x0)
    rw [g.map_act, hker, ← castZ I d (d - 1 + 1) (Int.sub_add_cancel d 1).symm] at h2
    have h3 : (I.obj d).zero = (I.obj d).act a x0 :=
      castInj I _ _ (Int.sub_add_cancel d 1).symm _ _ h2
    apply hane
    rw [← g.map_act, ← h3, g.map_zero]

theorem bottomCoh (I : GrComplex A) (a : Int) (hmin : IsMinimalComplex I)
    (hb : HasBottomDeg I a) :
    HasNonzeroCohom I a ∧ ∀ i, i < a → HasZeroCohom I i := by
  obtain ⟨hvan, n, x0, hx0, hne⟩ := hb
  refine ⟨?_, ?_⟩
  · obtain ⟨m, b, _, hbne, hker⟩ := hmin a n x0 hx0 hne
    refine ⟨(I.obj a).act b x0, hker, fun y h => ?_⟩
    rw [hvan (a - 1) (by omega) y, (I.d (a - 1)).map_zero,
      ← castZ I a (a - 1 + 1) (Int.sub_add_cancel a 1).symm] at h
    exact hbne (castInj I _ _ (Int.sub_add_cancel a 1).symm _ _ h).symm
  · intro i hi x _
    refine ⟨(I.obj (i - 1)).zero, ?_⟩
    exact (hvan (i - 1 + 1) (by omega) _).trans (hvan (i - 1 + 1) (by omega) _).symm

def trivMod (A : ConnGradedAlg k C) : GrMod A where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := fun x => -x
  smul := fun c x => c * x
  act := fun a x => A.aug a * x
  isHom := fun _ _ => True
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_zero_right := mul_zero
  act_zero_right := fun _ => mul_zero _
  act_add_right := fun _ _ _ => mul_add _ _ _
  act_one := fun x => by simp [A.aug_one]
  act_mul := fun a b x => by simp [A.aug_mul, mul_assoc]
  isHom_zero := fun _ => trivial
  isHom_act := fun _ _ _ _ _ _ => trivial

theorem trivTors (A : ConnGradedAlg k C) : IsTorsion A (trivMod A) (1 : k) := by
  refine ⟨1, fun m a hm ha => ?_⟩
  show A.aug a * 1 = 0
  rw [A.aug_pos m a hm ha, zero_mul]

theorem kzeroNeg (L : DerivedLocalCohom A) (M : GrMod A) (j : Int) (hj : j < 0) :
    KZeroCohom (L.complex M) j := by
  intro x _
  refine ⟨(L.complex M).zero (j - 1), ?_⟩
  rw [(L.complex M).d_zero]
  exact (L.concentrated_nonneg M _ (by omega) _).trans
    (L.concentrated_nonneg M _ (by omega) _).symm

theorem injDimZero (I : GrComplex A) (L : DerivedLocalCohom A)
    (hz : ∀ M i, ExtZero M I i ↔ KZeroCohom (L.complex M) (-i))
    (hn : ∀ M i, ExtNonzero M I i ↔ KNonzeroCohom (L.complex M) (-i)) :
    HasInjDim I 0 ∧ ∀ d, HasInjDim I d → d = 0 := by
  have hvan : ∀ M i, i > 0 → ExtZero M I i := fun M i hi =>
    (hz M i).2 (kzeroNeg L M (-i) (by omega))
  have hnz : ExtNonzero (trivMod A) I 0 := by
    refine (hn _ 0).2 ?_
    rw [neg_zero]
    exact L.h0_detects_torsion (trivMod A) (1 : k) (trivTors A) (one_ne_zero (α := k))
  refine ⟨⟨hvan, _, hnz⟩, fun d hd => ?_⟩
  obtain ⟨hd1, M, hM⟩ := hd
  rcases lt_trichotomy d 0 with h | h | h
  · exact (extBoth _ I 0 (hd1 _ 0 h) hnz).elim
  · exact h
  · exact (extBoth M I d (hvan M d h) hM).elim

end Gen

section Ex

variable (k : Type) [Field k]

def algK : ConnGradedAlg k k where
  smul := fun c a => c * a
  one := 1
  mul := fun a b => a * b
  isHom := fun n a => n = 0 ∨ a = 0
  aug := fun a => a
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_add_left := add_mul
  mul_add_right := mul_add
  smul_one := one_mul
  smul_zero := zero_mul
  smul_add := mul_add
  smul_mul_left := mul_assoc
  smul_mul_right := fun c a b => mul_left_comm a c b
  isHom_zero := fun _ => Or.inr rfl
  isHom_one := Or.inl rfl
  isHom_mul := fun m n a b ha hb => by
    rcases ha with ha | ha
    · rcases hb with hb | hb
      · left; omega
      · right; simp [hb]
    · right; simp [ha]
  aug_one := rfl
  aug_add := fun _ _ => rfl
  aug_mul := fun _ _ => rfl
  aug_pos := fun n a hn ha => by
    rcases ha with ha | ha
    · omega
    · exact ha

def cnd (i : Int) (p : k × k) : Prop := (i ≠ -1 → p.1 = 0) ∧ (i ≠ -1 → i ≠ 0 → p.2 = 0)

abbrev VV (i : Int) : Type := {p : k × k // cnd k i p}

def exMod (i : Int) : GrMod (algK k) where
  carrier := VV k i
  zero := ⟨0, fun _ => rfl, fun _ _ => rfl⟩
  add := fun x y => ⟨x.1 + y.1, fun h => by simp [x.2.1 h, y.2.1 h],
    fun h h' => by simp [x.2.2 h h', y.2.2 h h']⟩
  neg := fun x => ⟨-x.1, fun h => by simp [x.2.1 h], fun h h' => by simp [x.2.2 h h']⟩
  smul := fun c x => ⟨c • x.1, fun h => by simp [x.2.1 h], fun h h' => by simp [x.2.2 h h']⟩
  act := fun c x => ⟨c • x.1, fun h => by simp [x.2.1 h], fun h h' => by simp [x.2.2 h h']⟩
  isHom := fun _ x => i ≠ -1 ∨ x.1.2 = 0
  add_assoc := fun x y z => Subtype.ext (add_assoc _ _ _)
  zero_add := fun x => Subtype.ext (zero_add _)
  add_zero := fun x => Subtype.ext (add_zero _)
  neg_add_cancel := fun x => Subtype.ext (neg_add_cancel _)
  add_comm := fun x y => Subtype.ext (add_comm _ _)
  smul_zero_right := fun c => Subtype.ext (smul_zero _)
  act_zero_right := fun c => Subtype.ext (smul_zero _)
  act_add_right := fun c x y => Subtype.ext (smul_add _ _ _)
  act_one := fun x => Subtype.ext (one_smul _ _)
  act_mul := fun a b x => Subtype.ext (mul_smul _ _ _)
  isHom_zero := fun _ => Or.inr rfl
  isHom_act := fun m n a x _ hx => by
    rcases hx with hx | hx
    · exact Or.inl hx
    · right; show a * x.1.2 = 0; rw [hx, mul_zero]

theorem exAddV (i : Int) (x y : VV k i) : ((exMod k i).add x y).1 = x.1 + y.1 := rfl
theorem exSmulV (i : Int) (c : k) (x : VV k i) : ((exMod k i).smul c x).1 = c • x.1 := rfl
theorem exActV (i : Int) (c : k) (x : VV k i) : ((exMod k i).act c x).1 = c • x.1 := rfl
theorem exZeroV (i : Int) : ((exMod k i).zero : VV k i).1 = 0 := rfl

def exD (i : Int) (x : VV k i) : VV k (i + 1) :=
  if h : i = -1 then ⟨(0, x.1.2), fun _ => rfl, fun _ h' => absurd (by omega) h'⟩
  else ⟨0, fun _ => rfl, fun _ _ => rfl⟩

theorem exD_val (i : Int) (x : VV k i) :
    (exD k i x).1 = if i = -1 then ((0 : k), x.1.2) else 0 := by
  by_cases h : i = -1
  · simp [exD, h]
  · simp [exD, h]

def exDH (i : Int) : GrHom (exMod k i) (exMod k (i + 1)) where
  fn := exD k i
  map_zero := Subtype.ext (by erw [exD_val, exZeroV]; split_ifs <;> rfl)
  map_add := fun x y => Subtype.ext (by
    erw [exAddV, exD_val, exD_val, exD_val]; split_ifs <;> ext <;> (try simp) ; rfl)
  map_smul := fun c x => Subtype.ext (by
    erw [exSmulV, exD_val, exD_val]; split_ifs <;> ext <;> (try simp) ; rfl)
  map_act := fun c x => Subtype.ext (by
    erw [exActV, exD_val, exD_val]; split_ifs <;> ext <;> (try simp) ; rfl)
  map_hom := fun n x _ => by
    show (i + 1 ≠ -1) ∨ (exD k i x).1.2 = 0
    by_cases h : i = -1
    · left; omega
    · right; erw [exD_val, if_neg h]; rfl

def exC : GrComplex (algK k) where
  obj := exMod k
  d := exDH k
  d_comp := fun i x => Subtype.ext (by
    show (exD k (i + 1) (exD k i x)).1 = 0
    erw [exD_val]
    split_ifs with h
    · erw [exD_val, if_neg (by omega)]; rfl
    · rfl)

theorem castV (i j : Int) (e : i = j) (x : VV k i) :
    @Subtype.val (k × k) (cnd k j) (cast (congrArg (fun j => ((exC k).obj j).carrier) e) x)
      = x.1 := by
  subst e; rfl

theorem exDhom (i n : Int) (x : VV k i) (hx : (exMod k i).isHom n x) :
    exD k i x = (exMod k (i + 1)).zero := by
  apply Subtype.ext
  erw [exD_val, exZeroV]
  split_ifs with h
  · rcases hx with hx | hx
    · exact absurd h hx
    · rw [hx]; rfl
  · rfl

theorem exMin : IsMinimalComplex (exC k) := by
  intro i n x hx hne
  have e : ((exC k).obj i).act 1 x = x := (exMod k i).act_one x
  refine ⟨0, 1, Or.inl rfl, ?_, ?_⟩
  · rw [e]; exact hne
  · rw [e]; exact exDhom k i n x hx

theorem exVan (i : Int) (h1 : i ≠ -1) (h2 : i ≠ 0) (x : VV k i) : x = (exMod k i).zero := by
  apply Subtype.ext
  rw [exZeroV]
  exact Prod.ext (x.2.1 h1) (x.2.2 h1 h2)

theorem exBot : HasBottomDeg (exC k) (-1) := by
  refine ⟨fun i hi x => exVan k i (by omega) (by omega) x, 0,
    ⟨((1 : k), (0 : k)), fun _ => by omega, fun h _ => absurd rfl h⟩, Or.inr rfl, ?_⟩
  intro h
  have h2 := congrArg (fun z : VV k (-1) => z.1.1) h
  exact one_ne_zero h2

theorem exTop : HasTopDeg (exC k) 0 := by
  refine ⟨fun i hi x => exVan k i (by omega) (by omega) x, 0,
    ⟨((0 : k), (1 : k)), fun _ => rfl, fun _ h => absurd rfl h⟩, Or.inl (by norm_num), ?_⟩
  intro h
  have h2 := congrArg (fun z : VV k 0 => z.1.2) h
  exact one_ne_zero h2

theorem exNz : HasNonzeroCohom (exC k) (-1) := by
  refine ⟨⟨((1 : k), (0 : k)), fun _ => by omega, fun h _ => absurd rfl h⟩, ?_, ?_⟩
  · apply Subtype.ext
    show (exD k (-1) _).1 = 0
    erw [exD_val, if_pos rfl]; rfl
  · intro y h
    have h2 := congrArg (@Subtype.val (k × k) (cnd k (-1 - 1 + 1))) h
    replace h2 := h2.trans (castV k _ _ (Int.sub_add_cancel (-1) 1).symm _)
    change (exD k (-1 - 1) y).1 = _ at h2
    erw [exD_val, if_neg (by norm_num)] at h2
    simp [Prod.ext_iff] at h2

theorem exZ (i : Int) (hi : i ≠ -1) : HasZeroCohom (exC k) i := by
  intro x _
  refine ⟨(⟨((0 : k), x.1.2), fun _ => rfl, fun h1 h2 => x.2.2 hi (by omega)⟩ : VV k (i - 1)), ?_⟩
  apply Subtype.ext
  erw [castV k i _ (Int.sub_add_cancel i 1).symm]
  change (exD k (i - 1) _).1 = _
  erw [exD_val]
  split_ifs with h
  · exact Prod.ext (x.2.1 hi).symm rfl
  · exact Prod.ext (x.2.1 hi).symm (x.2.2 hi (by omega)).symm

end Ex

theorem leftRightZ {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (R : BimodComplex A) (i : Int) :
    HasZeroCohom R.leftComplex i ↔ HasZeroCohom R.rightComplex i := Iff.rfl

theorem bottomEq {k C : Type} [Field k] [AddCommGroup C] {A : ConnGradedAlg k C}
    (R : BimodComplex A) (B : BalancedDualizingComplex A R) (aL aR : Int)
    (hL : HasBottomDeg B.resL aL) (hR : HasBottomDeg B.resR aR) : aL = aR := by
  obtain ⟨nL, zL⟩ := bottomCoh B.resL aL B.minL hL
  obtain ⟨nR, zR⟩ := bottomCoh B.resR aR B.minR hR
  rcases lt_trichotomy aL aR with h | h | h
  · exact (cohBoth _ _ nL ((B.qisL_zero aL).2 ((leftRightZ R aL).2
      ((B.qisR_zero aL).1 (zR aL h))))).elim
  · exact h
  · exact (cohBoth _ _ nR ((B.qisR_zero aR).2 ((leftRightZ R aR).1
      ((B.qisL_zero aR).1 (zL aR h))))).elim

end OMA.S_mo_144293

theorem OMA.solution : type_of% @OMA.S_mo_144293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k C _ _ A R B
    have hL := OMA.S_mo_144293.injDimZero B.resL B.locL B.localDualityL_zero
      B.localDualityL_nonzero
    have hR := OMA.S_mo_144293.injDimZero B.resR B.locR B.localDualityR_zero
      B.localDualityR_nonzero
    refine ⟨hL.1, hR.1, fun dL dR h1 h2 => ?_⟩
    have e1 := hL.2 dL h1
    have e2 := hR.2 dR h2
    omega
  · intro k C _ _ A I d hm ht
    exact OMA.S_mo_144293.topInjDim I d hm ht
  · intro k C _ _ A R B aL dL aR dR hbL htL hbR htR
    have hL := OMA.S_mo_144293.injDimZero B.resL B.locL B.localDualityL_zero
      B.localDualityL_nonzero
    have hR := OMA.S_mo_144293.injDimZero B.resR B.locR B.localDualityR_zero
      B.localDualityR_nonzero
    have e1 := hL.2 dL (OMA.S_mo_144293.topInjDim _ _ B.minL htL)
    have e2 := hR.2 dR (OMA.S_mo_144293.topInjDim _ _ B.minR htR)
    have e3 := OMA.S_mo_144293.bottomEq R B aL aR hbL hbR
    refine ⟨by omega, e1, e3, by omega⟩
  · intro k _
    exact ⟨k, inferInstance, OMA.S_mo_144293.algK k, OMA.S_mo_144293.exC k,
      OMA.S_mo_144293.exMin k, OMA.S_mo_144293.exBot k, OMA.S_mo_144293.exTop k,
      OMA.S_mo_144293.exNz k, OMA.S_mo_144293.exZ k,
      OMA.S_mo_144293.topInjDim _ 0 (OMA.S_mo_144293.exMin k) (OMA.S_mo_144293.exTop k)⟩
