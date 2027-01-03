import OMAStatements.S_mo_235376_c2

/-!
# Proof of `mo-235376-c2`: Cycling subnormal and derived series

Source: https://mathoverflow.net/questions/235376
Credit: @pankajarm, @marcusbuffett, @nijv

Prior edition credits:
- Parent statement `statements/mo-235376.lean` (PR #77583): @marcusbuffett.
- Parent proof `proofs/mo-235376.lean` (PR #99918): @nijv.
- This completing edition `mo-235376-c2` (period-2 cycling derived series via
  iterated `ℤ`-shift wreath/semidirect extensions with commutator width 1,
  alternating torsion-free and 2-torsion abelianizations): @pankajarm.
-/

namespace MO235376Derived

/-- Semidirect product `(ℤ → K) ⋊_shift ℤ` where `n ∈ ℤ` acts by shifting indices by `n`. -/
structure ShiftExt (K : Type) where
  f : ℤ → K
  n : ℤ

namespace ShiftExt

lemma ext {K : Type} {a b : ShiftExt K} (hf : a.f = b.f) (hn : a.n = b.n) : a = b := by
  cases a; cases b; simp only at hf hn; subst hf; subst hn; rfl

variable {K : Type} [Group K]

instance : Group (ShiftExt K) where
  mul a b := ⟨fun m => a.f m * b.f (m + a.n), a.n + b.n⟩
  one := ⟨fun _ => 1, 0⟩
  inv a := ⟨fun m => (a.f (m - a.n))⁻¹, -a.n⟩
  mul_assoc a b c := by
    apply ext
    · funext m
      show a.f m * b.f (m + a.n) * c.f (m + (a.n + b.n)) =
        a.f m * (b.f (m + a.n) * c.f (m + a.n + b.n))
      rw [mul_assoc, add_assoc]
    · exact add_assoc a.n b.n c.n
  one_mul a := by
    apply ext
    · funext m
      show 1 * a.f (m + 0) = a.f m
      simp only [one_mul, add_zero]
    · exact zero_add a.n
  mul_one a := by
    apply ext
    · funext m
      show a.f m * 1 = a.f m
      exact mul_one _
    · exact add_zero a.n
  inv_mul_cancel a := by
    apply ext
    · funext m
      show (a.f (m - a.n))⁻¹ * a.f (m + -a.n) = 1
      rw [sub_eq_add_neg, inv_mul_cancel]
    · exact neg_add_cancel a.n

lemma mul_f (a b : ShiftExt K) (m : ℤ) : (a * b).f m = a.f m * b.f (m + a.n) := rfl
lemma mul_n (a b : ShiftExt K) : (a * b).n = a.n + b.n := rfl
lemma one_f (m : ℤ) : (1 : ShiftExt K).f m = 1 := rfl
lemma one_n : (1 : ShiftExt K).n = 0 := rfl
lemma inv_f (a : ShiftExt K) (m : ℤ) : (a⁻¹).f m = (a.f (m - a.n))⁻¹ := rfl
lemma inv_n (a : ShiftExt K) : (a⁻¹).n = -a.n := rfl

/-- Projection to `Multiplicative ℤ` (an abelian group). -/
def projZ : ShiftExt K →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.n
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Solve `g(m) * (g(m + 1))⁻¹ = h(m)` for all `m : ℤ`. -/
def solveDiffNat (h : ℤ → K) : ℕ → K
  | 0 => 1
  | k + 1 => (h (Int.ofNat k))⁻¹ * solveDiffNat h k

def solveDiffNeg (h : ℤ → K) : ℕ → K
  | 0 => h (-1)
  | k + 1 => h (Int.negSucc (k + 1)) * solveDiffNeg h k

def solveDiff (h : ℤ → K) : ℤ → K
  | Int.ofNat k => solveDiffNat h k
  | Int.negSucc k => solveDiffNeg h k

lemma solveDiff_spec (h : ℤ → K) (m : ℤ) :
    solveDiff h m * (solveDiff h (m + 1))⁻¹ = h m := by
  cases m with
  | ofNat k =>
    change solveDiffNat h k * (solveDiffNat h (k + 1))⁻¹ = h (Int.ofNat k)
    simp only [solveDiffNat, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  | negSucc k =>
    cases k with
    | zero =>
      change solveDiffNeg h 0 * (solveDiffNat h 0)⁻¹ = h (-1)
      simp only [solveDiffNeg, solveDiffNat, inv_one, mul_one]
    | succ k =>
      have hadd : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [hadd]
      change solveDiffNeg h (k + 1) * (solveDiffNeg h k)⁻¹ = h (Int.negSucc (k + 1))
      simp only [solveDiffNeg, mul_assoc, mul_inv_cancel, mul_one]

lemma eq_commutator_of_n_eq_zero (x : ShiftExt K) (hx : x.n = 0) :
    ∃ a b : ShiftExt K, a * b * a⁻¹ * b⁻¹ = x := by
  refine ⟨⟨solveDiff x.f, 0⟩, ⟨fun _ => 1, 1⟩, ?_⟩
  apply ext
  · funext m
    simp only [mul_f, mul_n, inv_f, inv_n, zero_add, sub_zero, inv_one, mul_one]
    exact solveDiff_spec x.f m
  · simp only [mul_n, inv_n]
    omega

lemma mem_commutator_iff (x : ShiftExt K) : x ∈ commutator (ShiftExt K) ↔ x.n = 0 := by
  constructor
  · intro hx
    have hker : commutator (ShiftExt K) ≤ projZ.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    have h0 : projZ x = 1 := hker hx
    exact h0
  · intro hx
    obtain ⟨a, b, hab⟩ := eq_commutator_of_n_eq_zero x hx
    rw [← hab]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

lemma commutator_width_one (x : ShiftExt K) (hx : x ∈ commutator (ShiftExt K)) :
    ∃ a b : ShiftExt K, a * b * a⁻¹ * b⁻¹ = x :=
  eq_commutator_of_n_eq_zero x ((mem_commutator_iff x).mp hx)

def commutatorEquiv : commutator (ShiftExt K) ≃* (ℤ → K) where
  toFun x := x.1.f
  invFun h := ⟨⟨h, 0⟩, (mem_commutator_iff _).mpr rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply ext
    · rfl
    · exact ((mem_commutator_iff x.1).mp x.2).symm
  right_inv _ := rfl
  map_mul' a b := by
    funext m
    change a.1.f m * b.1.f (m + a.1.n) = a.1.f m * b.1.f m
    rw [(mem_commutator_iff a.1).mp a.2, add_zero]

lemma sq_mem_commutator_imp (x : ShiftExt K) (hx : x ^ 2 ∈ commutator (ShiftExt K)) :
    x ∈ commutator (ShiftExt K) := by
  rw [mem_commutator_iff] at hx ⊢
  have h2 : (x ^ 2).n = x.n + x.n := by
    rw [sq]
    rfl
  rw [h2] at hx
  omega

end ShiftExt

/-- `WithTwoTorsion K := ShiftExt K × Multiplicative (ZMod 2)`: same derived subgroup,
commutator width 1, and 2-torsion in its abelianization. -/
abbrev WithTwoTorsion (K : Type) := ShiftExt K × Multiplicative (ZMod 2)

namespace WithTwoTorsion

variable {K : Type} [Group K]

lemma mem_commutator_iff (x : WithTwoTorsion K) :
    x ∈ commutator (WithTwoTorsion K) ↔ x.1.n = 0 ∧ x.2 = 1 := by
  constructor
  · intro hx
    have h1 : x.1 ∈ commutator (ShiftExt K) := by
      have hmap : Subgroup.map (MonoidHom.fst (ShiftExt K) (Multiplicative (ZMod 2)))
          (commutator (WithTwoTorsion K)) ≤ commutator (ShiftExt K) := by
        rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
        rw [map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact hmap ⟨x, hx, rfl⟩
    have h2 : x.2 = 1 := by
      have hker : commutator (WithTwoTorsion K) ≤
          (MonoidHom.snd (ShiftExt K) (Multiplicative (ZMod 2))).ker := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
          commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
      exact hker hx
    exact ⟨(ShiftExt.mem_commutator_iff x.1).mp h1, h2⟩
  · rintro ⟨hn, h2⟩
    obtain ⟨a, b, hab⟩ := ShiftExt.eq_commutator_of_n_eq_zero x.1 hn
    have heq : ((a, 1) : WithTwoTorsion K) * (b, 1) * ((a, 1) : WithTwoTorsion K)⁻¹ * (b, 1)⁻¹ = x := by
      apply Prod.ext
      · exact hab
      · change (1 : Multiplicative (ZMod 2)) * 1 * 1⁻¹ * 1⁻¹ = x.2
        simp [h2]
    rw [← heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma commutator_width_one (x : WithTwoTorsion K) (hx : x ∈ commutator (WithTwoTorsion K)) :
    ∃ a b : WithTwoTorsion K, a * b * a⁻¹ * b⁻¹ = x := by
  obtain ⟨hn, h2⟩ := (mem_commutator_iff x).mp hx
  obtain ⟨a, b, hab⟩ := ShiftExt.eq_commutator_of_n_eq_zero x.1 hn
  refine ⟨(a, 1), (b, 1), Prod.ext hab ?_⟩
  change (1 : Multiplicative (ZMod 2)) * 1 * 1⁻¹ * 1⁻¹ = x.2
  simp [h2]

def commutatorEquiv : commutator (WithTwoTorsion K) ≃* (ℤ → K) where
  toFun x := x.1.1.f
  invFun h := ⟨(⟨h, 0⟩, 1), (mem_commutator_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · apply ShiftExt.ext
      · rfl
      · exact ((mem_commutator_iff x.1).mp x.2).1.symm
    · exact ((mem_commutator_iff x.1).mp x.2).2.symm
  right_inv _ := rfl
  map_mul' a b := by
    funext m
    change a.1.1.f m * b.1.1.f (m + a.1.1.n) = a.1.1.f m * b.1.1.f m
    rw [((mem_commutator_iff a.1).mp a.2).1, add_zero]

lemma exists_two_torsion_outside_commutator :
    ∃ x : WithTwoTorsion K, x ^ 2 ∈ commutator (WithTwoTorsion K) ∧
      x ∉ commutator (WithTwoTorsion K) := by
  refine ⟨(1, Multiplicative.ofAdd (1 : ZMod 2)), ?_, ?_⟩
  · rw [mem_commutator_iff]
    refine ⟨by simp [sq, ShiftExt.one_n], ?_⟩
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
    rfl
  · rw [mem_commutator_iff]
    rintro ⟨_, h2⟩
    have h10 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h2
    exact one_ne_zero h10

end WithTwoTorsion

/-- Alternating tower of groups: `towerEven 0 = PUnit`,
`towerOdd n = WithTwoTorsion (towerEven n)`,
`towerEven (n + 1) = ShiftExt (towerOdd n)`. -/
def towerEven : ℕ → Type
  | 0 => PUnit
  | n + 1 => ShiftExt (WithTwoTorsion (towerEven n))

abbrev towerOdd (n : ℕ) : Type := WithTwoTorsion (towerEven n)

instance towerEvenGroup : ∀ n : ℕ, Group (towerEven n)
  | 0 => inferInstanceAs (Group PUnit)
  | n + 1 =>
      @ShiftExt.instGroup (WithTwoTorsion (towerEven n))
        (@Prod.instGroup (ShiftExt (towerEven n)) (Multiplicative (ZMod 2))
          (@ShiftExt.instGroup (towerEven n) (towerEvenGroup n)) inferInstance)

lemma map_mem_commutator {A B : Type*} [Group A] [Group B] (f : A →* B)
    {x : A} (hx : x ∈ commutator A) : f x ∈ commutator B := by
  have hmap : Subgroup.map f (commutator A) ≤ commutator B := by
    rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact hmap ⟨x, hx, rfl⟩

/-- General commutator of a direct product when every factor has commutator width 1. -/
lemma mem_commutator_pi_iff {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)]
    (hw : ∀ i, ∀ g : F i, g ∈ commutator (F i) → ∃ a b : F i, a * b * a⁻¹ * b⁻¹ = g)
    (x : ∀ i, F i) :
    x ∈ commutator (∀ i, F i) ↔ ∀ i, x i ∈ commutator (F i) := by
  constructor
  · intro hx i
    exact map_mem_commutator (Pi.evalMonoidHom F i) hx
  · intro hx
    choose a b hab using fun i => hw i (x i) (hx i)
    have heq : (a : ∀ i, F i) * b * a⁻¹ * b⁻¹ = x := funext hab
    rw [← heq]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)

def commutatorPiEquiv {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)]
    (hw : ∀ i, ∀ g : F i, g ∈ commutator (F i) → ∃ a b : F i, a * b * a⁻¹ * b⁻¹ = g) :
    commutator (∀ i, F i) ≃* (∀ i, commutator (F i)) where
  toFun x i := ⟨x.1 i, (mem_commutator_pi_iff hw x.1).mp x.2 i⟩
  invFun y := ⟨fun i => (y i).1, (mem_commutator_pi_iff hw _).mpr fun i => (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Isomorphism invariance of commutator subgroups and derived series. -/
def commutatorEquivOfMulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    commutator A ≃* commutator B := by
  have hmap : Subgroup.map e.toMonoidHom (commutator A) = commutator B := by
    apply le_antisymm
    · rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    · rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      refine ⟨e.symm a * e.symm b * (e.symm a)⁻¹ * (e.symm b)⁻¹,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
      simp [commutatorElement_def]
  exact (e.subgroupMap (commutator A)).trans (MulEquiv.subgroupCongr hmap)

noncomputable def derivedSeriesSuccEquiv {G : Type*} [Group G] (i : ℕ) :
    derivedSeries G (i + 1) ≃* commutator (derivedSeries G i) := by
  have hmap : Subgroup.map (derivedSeries G i).subtype (commutator (derivedSeries G i)) =
      derivedSeries G (i + 1) := by
    rw [derivedSeries_succ, commutator_eq_closure, MonoidHom.map_closure]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
      exact Subgroup.commutator_mem_commutator a.2 b.2
    · rw [Subgroup.commutator_le]
      intro a ha b hb
      exact Subgroup.subset_closure ⟨(⟨a, ha⟩ : derivedSeries G i) * ⟨b, hb⟩ *
        (⟨a, ha⟩ : derivedSeries G i)⁻¹ * (⟨b, hb⟩ : derivedSeries G i)⁻¹,
        ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩, rfl⟩
  exact ((MulEquiv.subgroupCongr hmap).symm.trans
    (MulEquiv.ofBijective ((derivedSeries G i).subtype.subgroupMap (commutator (derivedSeries G i)))
      ⟨fun x y h => by
        have hval := congrArg
          (fun z : ↥(Subgroup.map (derivedSeries G i).subtype (commutator (derivedSeries G i))) =>
            z.1) h
        exact Subtype.ext (Subtype.ext hval),
       fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩).symm)

/-- The cycling group `G := ∀ n : ℕ, ℕ → towerEven (n + 1)`. -/
abbrev GEven : Type := ∀ n : ℕ, ℕ → towerEven (n + 1)
abbrev GOdd : Type := ∀ n : ℕ, ℕ → towerOdd n
abbrev GEven0 : Type := ∀ n : ℕ, ℕ → towerEven n

noncomputable def natProdIntEquivNat : ℕ × ℤ ≃ ℕ :=
  (Equiv.prodCongr (Equiv.refl ℕ) Equiv.intEquivNat).trans Nat.pairEquiv

noncomputable def piNatIntEquivPiNat (K : Type) [Group K] : (ℕ → ℤ → K) ≃* (ℕ → K) where
  toFun F m := F (natProdIntEquivNat.symm m).1 (natProdIntEquivNat.symm m).2
  invFun G a b := G (natProdIntEquivNat (a, b))
  left_inv F := by
    funext a b
    simp
  right_inv G := by
    funext m
    simp
  map_mul' _ _ := rfl

noncomputable def gEvenCommEquivGOdd : commutator GEven ≃* GOdd := by
  have hw1 : ∀ (n : ℕ) (g : ℕ → towerEven (n + 1)),
      g ∈ commutator (ℕ → towerEven (n + 1)) →
      ∃ a b : ℕ → towerEven (n + 1), a * b * a⁻¹ * b⁻¹ = g := fun n g hg => by
    have hmem := (mem_commutator_pi_iff (fun _ => ShiftExt.commutator_width_one) g).mp hg
    choose a b hab using fun j => ShiftExt.commutator_width_one (g j) (hmem j)
    exact ⟨a, b, funext hab⟩
  refine (commutatorPiEquiv hw1).trans ?_
  refine MulEquiv.piCongrRight fun n => ?_
  refine (commutatorPiEquiv (fun _ => ShiftExt.commutator_width_one)).trans ?_
  refine (MulEquiv.piCongrRight fun _ => ShiftExt.commutatorEquiv).trans ?_
  exact piNatIntEquivPiNat (towerOdd n)

noncomputable def gOddCommEquivGEven0 : commutator GOdd ≃* GEven0 := by
  have hw1 : ∀ (n : ℕ) (g : ℕ → towerOdd n),
      g ∈ commutator (ℕ → towerOdd n) →
      ∃ a b : ℕ → towerOdd n, a * b * a⁻¹ * b⁻¹ = g := fun n g hg => by
    have hmem := (mem_commutator_pi_iff (fun _ => WithTwoTorsion.commutator_width_one) g).mp hg
    choose a b hab using fun j => WithTwoTorsion.commutator_width_one (g j) (hmem j)
    exact ⟨a, b, funext hab⟩
  refine (commutatorPiEquiv hw1).trans ?_
  refine MulEquiv.piCongrRight fun n => ?_
  refine (commutatorPiEquiv (fun _ => WithTwoTorsion.commutator_width_one)).trans ?_
  refine (MulEquiv.piCongrRight fun _ => WithTwoTorsion.commutatorEquiv).trans ?_
  exact piNatIntEquivPiNat (towerEven n)

def gEven0EquivGEven : GEven0 ≃* GEven where
  toFun F n := F (n + 1)
  invFun F n := match n with
    | 0 => fun _ => PUnit.unit
    | k + 1 => F k
  left_inv F := by
    funext n j
    cases n with
    | zero =>
      change PUnit.unit = (F 0 j : PUnit)
      cases (F 0 j : PUnit)
      rfl
    | succ k => rfl
  right_inv F := by
    funext n j
    rfl
  map_mul' _ _ := rfl

noncomputable def derived_zero_equiv : derivedSeries GEven 0 ≃* GEven :=
  Subgroup.topEquiv

noncomputable def derived_one_equiv : derivedSeries GEven 1 ≃* GOdd :=
  (derivedSeriesSuccEquiv 0).trans
    ((commutatorEquivOfMulEquiv derived_zero_equiv).trans gEvenCommEquivGOdd)

noncomputable def derived_two_equiv : derivedSeries GEven 2 ≃* GEven :=
  (derivedSeriesSuccEquiv 1).trans
    ((commutatorEquivOfMulEquiv derived_one_equiv).trans
      (gOddCommEquivGEven0.trans gEven0EquivGEven))

noncomputable def derived_period_two (i : ℕ) :
    derivedSeries GEven (i + 2) ≃* derivedSeries GEven i := by
  induction i with
  | zero => exact derived_two_equiv.trans derived_zero_equiv.symm
  | succ i ih =>
    exact (derivedSeriesSuccEquiv (i + 2)).trans
      ((commutatorEquivOfMulEquiv ih).trans (derivedSeriesSuccEquiv i).symm)

lemma gEven_no_two_torsion_ab (x : GEven) (hx : x ^ 2 ∈ commutator GEven) :
    x ∈ commutator GEven := by
  have hw1 : ∀ (n : ℕ) (g : ℕ → towerEven (n + 1)),
      g ∈ commutator (ℕ → towerEven (n + 1)) →
      ∃ a b : ℕ → towerEven (n + 1), a * b * a⁻¹ * b⁻¹ = g := fun n g hg => by
    have hmem := (mem_commutator_pi_iff (fun _ => ShiftExt.commutator_width_one) g).mp hg
    choose a b hab using fun j => ShiftExt.commutator_width_one (g j) (hmem j)
    exact ⟨a, b, funext hab⟩
  rw [mem_commutator_pi_iff hw1] at hx ⊢
  intro n
  let y : ℕ → ShiftExt (towerOdd n) := x n
  have hxn : y ^ 2 ∈ commutator (ℕ → ShiftExt (towerOdd n)) := hx n
  have hxn' := (mem_commutator_pi_iff (fun _ => ShiftExt.commutator_width_one) (y ^ 2)).mp hxn
  exact (mem_commutator_pi_iff (fun _ => ShiftExt.commutator_width_one) y).mpr
    (fun j => ShiftExt.sq_mem_commutator_imp (y j) (hxn' j))

lemma gOdd_has_two_torsion_ab :
    ∃ x : GOdd, x ^ 2 ∈ commutator GOdd ∧ x ∉ commutator GOdd := by
  have hw1 : ∀ (n : ℕ) (g : ℕ → towerOdd n),
      g ∈ commutator (ℕ → towerOdd n) →
      ∃ a b : ℕ → towerOdd n, a * b * a⁻¹ * b⁻¹ = g := fun n g hg => by
    have hmem := (mem_commutator_pi_iff (fun _ => WithTwoTorsion.commutator_width_one) g).mp hg
    choose a b hab using fun j => WithTwoTorsion.commutator_width_one (g j) (hmem j)
    exact ⟨a, b, funext hab⟩
  obtain ⟨x0, hx0_sq, hx0_not⟩ :=
    WithTwoTorsion.exists_two_torsion_outside_commutator (K := towerEven 0)
  let x : GOdd := fun n j =>
    match n with
    | 0 => x0
    | _ + 1 => 1
  refine ⟨x, ?_, ?_⟩
  · rw [mem_commutator_pi_iff hw1]
    intro n
    rw [mem_commutator_pi_iff (fun _ => WithTwoTorsion.commutator_width_one)]
    intro j
    cases n with
    | zero => exact hx0_sq
    | succ k =>
      change (1 : towerOdd (k + 1)) ^ 2 ∈ commutator (towerOdd (k + 1))
      rw [one_pow]
      exact Subgroup.one_mem _
  · intro hmem
    have h0 := (mem_commutator_pi_iff (fun _ => WithTwoTorsion.commutator_width_one) (x 0)).mp
      ((mem_commutator_pi_iff hw1 x).mp hmem 0) 0
    exact hx0_not h0

lemma not_iso_gEven_gOdd : IsEmpty (GEven ≃* GOdd) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨y, hy_sq, hy_not⟩ := gOdd_has_two_torsion_ab
  have hsq : (e.symm y) ^ 2 ∈ commutator GEven := by
    have h1 := map_mem_commutator e.symm.toMonoidHom hy_sq
    simpa [map_pow] using h1
  have hmem := gEven_no_two_torsion_ab (e.symm y) hsq
  have hy_mem : y ∈ commutator GOdd := by
    have h2 := map_mem_commutator e.toMonoidHom hmem
    simpa using h2
  exact hy_not hy_mem

noncomputable def derived_even_equiv (m : ℕ) : derivedSeries GEven (2 * m) ≃* GEven := by
  induction m with
  | zero => exact derived_zero_equiv
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    exact (MulEquiv.subgroupCongr (by rw [h2])).trans ((derived_period_two (2 * m)).trans ih)

noncomputable def derived_odd_equiv (m : ℕ) : derivedSeries GEven (2 * m + 1) ≃* GOdd := by
  induction m with
  | zero => exact derived_one_equiv
  | succ m ih =>
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    exact (MulEquiv.subgroupCongr (by rw [h2])).trans ((derived_period_two (2 * m + 1)).trans ih)

lemma derived_consec_not_iso (i : ℕ) :
    IsEmpty (derivedSeries GEven (i + 1) ≃* derivedSeries GEven i) := by
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · exact ⟨fun e => not_iso_gEven_gOdd.false
      ((derived_even_equiv m).symm.trans (e.symm.trans (derived_odd_equiv m)))⟩
  · have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    exact ⟨fun e => not_iso_gEven_gOdd.false
      ((derived_even_equiv (m + 1)).symm.trans
        ((MulEquiv.subgroupCongr (by rw [h2])).symm.trans (e.trans (derived_odd_equiv m))))⟩

lemma derived_strict_anti (i : ℕ) :
    derivedSeries GEven (i + 1) < derivedSeries GEven i := by
  refine lt_of_le_of_ne (derivedSeries_antitone (G := GEven) (Nat.le_succ i)) ?_
  intro heq
  exact (derived_consec_not_iso i).false (MulEquiv.subgroupCongr heq)

end MO235376Derived

theorem OMA.solution : type_of% @OMA.S_mo_235376_c2.main := by
  have hderived :
      ∃ (G : Type) (_ : Group G) (k : ℕ),
        1 < k ∧
        (∀ i, derivedSeries G (i + 1) < derivedSeries G i) ∧
        (∀ i, Nonempty (derivedSeries G (i + k) ≃* derivedSeries G i)) ∧
        (∀ i, IsEmpty (derivedSeries G (i + 1) ≃* derivedSeries G i)) :=
    ⟨MO235376Derived.GEven, inferInstance, 2, by omega,
      MO235376Derived.derived_strict_anti,
      fun i => ⟨MO235376Derived.derived_period_two i⟩,
      MO235376Derived.derived_consec_not_iso⟩
  refine ⟨?_, hderived⟩
  rcases hderived with ⟨G, _, k, hk, hlt, hper, hne⟩
  refine ⟨G, inferInstance, derivedSeries G, k, hk, derivedSeries_zero G, hlt, ?_, hper, hne⟩
  intro i
  exact ⟨fun n hn g => (derivedSeries_normal G (i + 1)).conj_mem n hn g⟩
