import OMAStatements.S_mo_63964

noncomputable section
namespace OMA.S_mo_63964.Sol2
open HahnSeries Finset

def mapRH {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map f
  map_one' := by ext j; simp [coeff_one]
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp

@[simp] lemma mapRH_coeff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : LaurentSeries R) (j : ℤ) : (mapRH f x).coeff j = f (x.coeff j) := rfl

def scaleFun {k : Type} [Field k] (ζ : kˣ) (f : LaurentSeries k) : LaurentSeries k where
  coeff j := ((ζ ^ j : kˣ) : k) * f.coeff j
  isPWO_support' := f.isPWO_support.mono (fun j hj => by
    simp only [Function.mem_support] at hj ⊢; exact right_ne_zero_of_mul hj)

def scale {k : Type} [Field k] (ζ : kˣ) : LaurentSeries k →+* LaurentSeries k where
  toFun := scaleFun ζ
  map_one' := by ext j; simp [scaleFun, coeff_one]; split_ifs <;> simp_all
  map_zero' := by ext j; simp [scaleFun]
  map_add' x y := by ext j; simp [scaleFun, mul_add]
  map_mul' x y := by
    ext a
    simp only [scaleFun, coeff_mul, Finset.mul_sum]
    symm
    refine (Finset.sum_congr rfl (g := fun ij => ((ζ ^ a : kˣ) : k) * (x.coeff ij.1 * y.coeff ij.2))
      ?_).trans ?_
    rotate_left
    · refine (sum_subset (fun gh hgh => ?_) (fun gh hgh hz => ?_))
      · simp_all only [Finset.mem_antidiagonal, mem_support, ne_eq, and_true]
        exact ⟨fun h => hgh.1 (by simp [h]), fun h => hgh.2.1 (by simp [h])⟩
      · simp_all only [Finset.mem_antidiagonal, mem_support, ne_eq, and_true, not_and, not_not]
        by_cases h : x.coeff gh.1 = 0
        · simp [h]
        · have h2 := hz (by simp [h, zpow_ne_zero _ ζ.ne_zero])
          have h3 : y.coeff gh.2 = 0 := by simpa [zpow_ne_zero _ ζ.ne_zero] using h2
          simp [h3]
    · intro ij hij
      rw [Finset.mem_antidiagonal] at hij
      rw [← hij.2.2, zpow_add, Units.val_mul]; ring

@[simp] lemma scale_coeff {k : Type} [Field k] (ζ : kˣ) (x : LaurentSeries k) (j : ℤ) :
    (scale ζ x).coeff j = ((ζ ^ j : kˣ) : k) * x.coeff j := rfl


open OMA.S_mo_63964.BranchCycle
open scoped Pointwise WithZero

lemma v_le_one_iff {k : Type} [Field k] (f : LaurentSeries k) :
    Valued.v f ≤ 1 ↔ ∀ i : ℤ, i < 0 → f.coeff i = 0 := by
  have := LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0) (f := f)
  simpa using this

lemma v_le_exp_neg_one {k : Type} [Field k] (f : LaurentSeries k)
    (h : ∀ i : ℤ, i < 1 → f.coeff i = 0) : Valued.v f ≤ WithZero.exp (-1 : ℤ) :=
  (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 1) (f := f)).2 h

lemma single_zpow' {k : Type} [Field k] (n : ℤ) (m : ℤ) :
    (single n (1 : k) : LaurentSeries k) ^ m = single (n * m) 1 := by
  cases m with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, single_pow, one_pow, nsmul_eq_mul]
    rw [mul_comm]
  | negSucc m =>
    rw [zpow_negSucc, single_pow, one_pow]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [single_mul_single, one_mul]
    have : (n * Int.negSucc m + (m + 1) • n) = 0 := by
      rw [Int.negSucc_eq, nsmul_eq_mul]; push_cast; ring
    rw [this]; rfl

variable {k L : Type} [Field k] [Field L] [Algebra (RatFunc k) L] {a : Option k} {n : ℕ}

lemma mem_point_iff (C : Chart k L a n) (x : L) :
    x ∈ C.point ↔ ∀ i : ℤ, i < 0 → (C.emb x).coeff i = 0 := by
  rw [← v_le_one_iff]; rfl

lemma emb_t_zpow (C : Chart k L a n) (m : ℤ) :
    C.emb (algebraMap (RatFunc k) L (parameter a) ^ m) = single ((n : ℤ) * m) 1 := by
  rw [map_zpow₀, C.localParam, single_zpow']

lemma emb_Ct (C : Chart k L a n) (c : k) (m : ℤ) :
    C.emb (algebraMap (RatFunc k) L (RatFunc.C c * parameter a ^ m)) = single ((n : ℤ) * m) c := by
  rw [map_mul, map_mul, C.constants, map_zpow₀, emb_t_zpow, single_mul_single]
  simp

lemma shift_iff (C : Chart k L a n) (w : L) (m : ℤ) :
    (∀ i : ℤ, i < n * m → (C.emb w).coeff i = 0) ↔
      w * algebraMap (RatFunc k) L (parameter a) ^ (-m) ∈ C.point := by
  rw [mem_point_iff, map_mul, emb_t_zpow]
  constructor
  · intro h i hi
    have := coeff_mul_single_add (r := (1:k)) (x := C.emb w) (a := i + n * m) (b := (n:ℤ) * (-m))
    rw [show i + (n:ℤ) * m + (n:ℤ) * (-m) = i by ring] at this
    rw [this, h _ (by linarith), zero_mul]
  · intro h i hi
    have := coeff_mul_single_add (r := (1:k)) (x := C.emb w) (a := i) (b := (n:ℤ) * (-m))
    rw [mul_one] at this
    rw [← this]
    apply h
    nlinarith

lemma decomp_mem (C : Chart k L a n) {σ : L ≃ₐ[RatFunc k] L}
    (hσ : σ ∈ C.point.decompositionSubgroup (RatFunc k)) {x : L} (hx : x ∈ C.point) :
    σ x ∈ C.point := by
  have h1 := ValuationSubring.smul_mem_pointwise_smul σ x C.point hx
  rw [MulAction.mem_stabilizer_iff.mp hσ] at h1
  exact h1

lemma not_unit_of (C : Chart k L a n) (y : C.point)
    (hy : ∀ i : ℤ, i < 1 → (C.emb y).coeff i = 0) : ¬ IsUnit y := by
  rintro ⟨u, rfl⟩
  have h1 : ((u⁻¹ : C.pointˣ) : C.point) * (u : C.point) = 1 := u.inv_mul
  have h1' : (((u⁻¹ : C.pointˣ) : C.point) : L) * ((u : C.point) : L) = 1 := by
    exact_mod_cast congrArg Subtype.val h1
  have h2 : C.emb (((u⁻¹ : C.pointˣ) : C.point) : L) * C.emb ((u : C.point) : L) = 1 := by
    rw [← map_mul, h1', map_one]
  have h3 : Valued.v (C.emb (((u⁻¹ : C.pointˣ) : C.point) : L)) ≤ 1 := by
    rw [v_le_one_iff, ← mem_point_iff]; exact (((u⁻¹ : C.pointˣ) : C.point)).2
  have h4 := v_le_exp_neg_one _ hy
  have h5 := congrArg (Valued.v : LaurentSeries k → ℤᵐ⁰) h2
  rw [map_mul, map_one] at h5
  have h6 : Valued.v (C.emb (((u⁻¹ : C.pointˣ) : C.point) : L)) *
      Valued.v (C.emb ((u : C.point) : L)) ≤ 1 * WithZero.exp (-1 : ℤ) :=
    mul_le_mul' h3 h4
  rw [h5, one_mul] at h6
  have : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  exact absurd h6 (not_le.mpr this)


lemma fixed_support (C : Chart k L a n) {ζ : kˣ} (hζ : IsPrimitiveRoot ζ n)
    {τ : L ≃ₐ[RatFunc k] L}
    (hτ : ∀ x j, (C.emb (τ x)).coeff j = (↑(ζ ^ j) : k) * (C.emb x).coeff j) {y : L}
    (hy : τ y = y) (i : ℤ) (hi : ¬ (n:ℤ) ∣ i) : (C.emb y).coeff i = 0 := by
  have h := hτ y i
  rw [hy] at h
  by_contra hne
  apply hi
  rw [← hζ.zpow_eq_one_iff_dvd]
  have : ((ζ ^ i : kˣ) : k) = 1 := (mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm))
  exact Units.val_eq_one.mp this

lemma approx (C : Chart k L a n) (hn : 0 < n) (y : L)
    (hy : ∀ i : ℤ, ¬ (n:ℤ) ∣ i → (C.emb y).coeff i = 0) :
    ∀ m : ℤ, -((C.emb y).order.natAbs : ℤ) ≤ m → ∃ z : RatFunc k,
      (∀ i : ℤ, i < n * m → (C.emb (y - algebraMap (RatFunc k) L z)).coeff i = 0) ∧
      (∀ i : ℤ, ¬ (n:ℤ) ∣ i → (C.emb (y - algebraMap (RatFunc k) L z)).coeff i = 0) := by
  intro m hm
  induction m, hm using Int.le_induction with
  | base =>
    refine ⟨0, fun i hi => ?_, fun i hi => ?_⟩
    · simp only [map_zero, sub_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      have h1 : (1:ℤ) ≤ n := by exact_mod_cast hn
      have h2 : -((C.emb y).order.natAbs : ℤ) ≤ (C.emb y).order := by
        have := Int.natAbs_abs (C.emb y).order
        have h3 := neg_abs_le (C.emb y).order
        rw [Int.abs_eq_natAbs] at h3
        exact h3
      have h4 : (0:ℤ) ≤ ((C.emb y).order.natAbs : ℤ) := by positivity
      nlinarith
    · simpa using hy i hi
  | succ m hm ih =>
    obtain ⟨z, h1, h2⟩ := ih
    set c := (C.emb (y - algebraMap (RatFunc k) L z)).coeff (n * m) with hc
    have e : C.emb (y - algebraMap (RatFunc k) L (z + RatFunc.C c * parameter a ^ m)) =
        C.emb (y - algebraMap (RatFunc k) L z) - single ((n:ℤ) * m) c := by
      rw [map_add, sub_add_eq_sub_sub, map_sub (C.emb) _ (algebraMap _ _ (RatFunc.C c * _)),
        emb_Ct]
    refine ⟨z + RatFunc.C c * parameter a ^ m, fun i hi => ?_, fun i hi => ?_⟩
    · rw [e]
      rcases lt_trichotomy i (n * m) with h | h | h
      · rw [coeff_sub, h1 i h, coeff_single, if_neg h.ne, sub_zero]
      · subst h; simp [coeff_single, hc]
      · have hnd : ¬ (n:ℤ) ∣ i := by
          rintro ⟨q, rfl⟩
          have hn' : (0:ℤ) < n := by exact_mod_cast hn
          have a1 : m < q := lt_of_mul_lt_mul_left h hn'.le
          have a2 : q < m + 1 := lt_of_mul_lt_mul_left hi hn'.le
          omega
        rw [coeff_sub, h2 i hnd, coeff_single, if_neg h.ne', sub_zero]
    · rw [e]
      have : i ≠ (n:ℤ) * m := by rintro rfl; exact hi (dvd_mul_right _ _)
      rw [coeff_sub, h2 i hi, coeff_single, if_neg this, sub_zero]

lemma fixes (C : Chart k L a n) (hn : 0 < n) {σ : L ≃ₐ[RatFunc k] L}
    (hσ : σ ∈ C.point.decompositionSubgroup (RatFunc k)) (y : L)
    (hy : ∀ i : ℤ, ¬ (n:ℤ) ∣ i → (C.emb y).coeff i = 0) : σ y = y := by
  apply C.emb.injective
  ext j
  set m := max (-((C.emb y).order.natAbs : ℤ)) (|j| + 1) with hm
  obtain ⟨z, h1, -⟩ := approx C hn y hy m (le_max_left _ _)
  have hjm : j < n * m := by
    have a1 : |j| + 1 ≤ m := le_max_right _ _
    have a2 : (1:ℤ) ≤ n := by exact_mod_cast hn
    have a3 := le_abs_self j
    have a4 := abs_nonneg j
    nlinarith
  have hw := (shift_iff C _ m).1 h1
  have hw2 := decomp_mem C hσ hw
  have e : σ ((y - algebraMap (RatFunc k) L z) * algebraMap (RatFunc k) L (parameter a) ^ (-m))
      = (σ y - algebraMap (RatFunc k) L z) * algebraMap (RatFunc k) L (parameter a) ^ (-m) := by
    simp [map_mul, map_sub, map_zpow₀, AlgEquiv.commutes]
  rw [e] at hw2
  have h3 := (shift_iff C _ m).2 hw2
  have e1 : C.emb (σ y) = C.emb (σ y - algebraMap (RatFunc k) L z) +
      C.emb (algebraMap (RatFunc k) L z) := by rw [← map_add, sub_add_cancel]
  have e2 : C.emb y = C.emb (y - algebraMap (RatFunc k) L z) +
      C.emb (algebraMap (RatFunc k) L z) := by rw [← map_add, sub_add_cancel]
  rw [e1, e2, coeff_add, coeff_add, h3 j hjm, h1 j hjm]

theorem decomp_eq [FiniteDimensional (RatFunc k) L] [IsGalois (RatFunc k) L]
    (C : Chart k L a n) (hn : 0 < n) {ζ : kˣ} (hζ : IsPrimitiveRoot ζ n)
    {τ : L ≃ₐ[RatFunc k] L}
    (hτ : ∀ x j, (C.emb (τ x)).coeff j = (↑(ζ ^ j) : k) * (C.emb x).coeff j) :
    C.point.decompositionSubgroup (RatFunc k) = Subgroup.zpowers τ := by
  apply le_antisymm
  · intro σ hσ
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers τ)]
    intro y
    have hy : (y : L) ∈ IntermediateField.fixedField (Subgroup.zpowers τ) := y.2
    rw [IntermediateField.mem_fixedField_iff] at hy
    rw [AlgEquiv.smul_def]
    exact fixes C hn hσ y (fixed_support C hζ hτ (hy τ (Subgroup.mem_zpowers τ)))
  · rw [Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, mem_point_iff, mem_point_iff]
    have key : ∀ j, (C.emb x).coeff j = ((ζ ^ j : kˣ) : k) * (C.emb (τ⁻¹ • x)).coeff j := by
      intro j; rw [← hτ]; congr 2; simp [AlgEquiv.smul_def, AlgEquiv.aut_inv]
    constructor
    · intro h i hi; rw [key i, h i hi, mul_zero]
    · intro h i hi
      have := key i
      rw [h i hi] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (Units.ne_zero _)

theorem inertia_top (C : Chart k L a n) : C.point.inertiaSubgroup (RatFunc k) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
  ext r
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  show g • IsLocalRing.residue C.point x = IsLocalRing.residue C.point x
  rw [← IsLocalRing.ResidueField.residue_smul]
  show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.eq]
  set c := (C.emb x).coeff 0 with hc
  have hy0m : algebraMap (RatFunc k) L (RatFunc.C c) ∈ C.point := by
    rw [mem_point_iff, C.constants]; intro i hi; simp [coeff_single, hi.ne]
  set y0 : C.point := ⟨_, hy0m⟩
  have hy0 : g • y0 = y0 := Subtype.ext (by
    show (g : L ≃ₐ[RatFunc k] L) • (algebraMap (RatFunc k) L (RatFunc.C c)) = _
    rw [AlgEquiv.smul_def, AlgEquiv.commutes])
  have hmy : x - y0 ∈ IsLocalRing.maximalIdeal C.point := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    apply not_unit_of
    intro i hi
    have hx := (mem_point_iff C x).1 x.2
    show (C.emb ((x : L) - algebraMap (RatFunc k) L (RatFunc.C c))).coeff i = 0
    rw [map_sub, C.constants, coeff_sub]
    rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h | h
    · simp [hx i h, coeff_single, h.ne]
    · subst h; simp [coeff_single, hc]
  have hgm : g • (x - y0) ∈ IsLocalRing.maximalIdeal C.point := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmy ⊢
    intro hu
    apply hmy
    have := hu.map (MulSemiringAction.toRingHom _ C.point g⁻¹)
    simpa using this
  have key : g • x - x = g • (x - y0) - (x - y0) := by rw [smul_sub, hy0]; abel
  rw [key]
  exact Ideal.sub_mem _ hgm hmy


lemma prim_map {R : Type} [CommRing R] [IsDomain R] (red : R →+* k) {ω : R}
    (hn : 0 < n) (hω : IsPrimitiveRoot ω n) (hnk : (n : k) ≠ 0) :
    IsPrimitiveRoot (red ω) n := by
  haveI : NeZero (n : k) := ⟨hnk⟩
  rw [← Polynomial.isRoot_cyclotomic_iff]
  have := (hω.isRoot_cyclotomic hn).map (f := red)
  rwa [Polynomial.map_cyclotomic] at this

def twist (C : Chart k L a n) (h : L ≃ₐ[RatFunc k] L) : Chart k L a n where
  emb := C.emb.comp (h : L →+* L)
  constants c := by simp [C.constants]
  localParam := by simp [C.localParam]

@[simp] lemma twist_emb (C : Chart k L a n) (h : L ≃ₐ[RatFunc k] L) (x : L) :
    (twist C h).emb x = C.emb (h x) := rfl

lemma mapRH_single {R : Type} [CommRing R] (red : R →+* k) (j : ℤ) (r : R) :
    mapRH red (single j r) = single j (red r) := by
  ext i; simp only [mapRH_coeff, coeff_single]; split_ifs <;> simp

section
variable {PiG : Type} [Group PiG] {μ : PiG →* (L ≃ₐ[RatFunc k] L)}
  (D : Comparison k L PiG μ a n)

def phiA : D.A →+* LaurentSeries k := (mapRH D.red).comp (D.expand (D.path.symm 1))

lemma phiA_zero_iff (f : D.A) : phiA D f = 0 ↔ D.reduce f = 0 := by
  rw [D.vertical f]
  constructor
  · intro h j
    have := congrArg (fun F : LaurentSeries k => F.coeff j) h
    simpa [phiA] using this
  · intro h; ext j; simpa [phiA] using h j

lemma ker_le : RingHom.ker D.reduce ≤ RingHom.ker (phiA D) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  exact (phiA_zero_iff D f).2 hf

def phiB : D.B →+* LaurentSeries k :=
  (RingHom.liftOfRightInverse D.reduce (Function.surjInv D.onto)
    (Function.rightInverse_surjInv D.onto)) ⟨phiA D, ker_le D⟩

lemma phiB_reduce (f : D.A) : phiB D (D.reduce f) = phiA D f :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ f

lemma phiB_inj : Function.Injective (phiB D) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨f, rfl⟩ := D.onto b
  rw [phiB_reduce, phiA_zero_iff] at hb
  exact hb

def chart0 : Chart k L a n where
  emb := IsFractionRing.lift (phiB_inj D)
  constants c := by
    obtain ⟨r, f, h1, h2, h3⟩ := D.constant c
    rw [← h2, IsFractionRing.lift_algebraMap, phiB_reduce, phiA, RingHom.comp_apply, h3,
      mapRH_single, h1]
  localParam := by
    obtain ⟨f, h2, h3⟩ := D.uniformizer
    rw [← h2, IsFractionRing.lift_algebraMap, phiB_reduce, phiA, RingHom.comp_apply, h3,
      mapRH_single, map_one]

lemma chart0_alg (b : D.B) : (chart0 D).emb (algebraMap D.B L b) = phiB D b :=
  IsFractionRing.lift_algebraMap (phiB_inj D) b

lemma chart0_formula (d : D.Δ) (x : L) (j : ℤ) :
    ((chart0 D).emb (D.generic (D.incl d) x)).coeff j =
      ((Units.map D.red.toMonoidHom (D.χ d : D.Rˣ) ^ j : kˣ) : k) * ((chart0 D).emb x).coeff j := by
  set g := D.generic (D.incl d)
  set ζ : kˣ := Units.map D.red.toMonoidHom (D.χ d : D.Rˣ)
  have hext : (chart0 D).emb.comp (g : L →+* L) = (scale ζ).comp (chart0 D).emb := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors D.B)
    ext b i
    obtain ⟨f, rfl⟩ := D.onto b
    have hg : ∀ y, (g : L →+* L) y = g y := fun _ => rfl
    simp only [RingHom.comp_apply, hg]
    rw [← D.deck_reduce, chart0_alg, chart0_alg, phiB_reduce, phiB_reduce]
    have hs : D.path.symm g = D.act d (D.path.symm 1) := by
      rw [Equiv.symm_apply_eq, D.transport, Equiv.apply_symm_apply, mul_one]
    have hb : D.act d (D.path.symm 1) = D.branch (D.path.symm 1) (D.χ d) := by
      conv_lhs => rw [← D.initial (D.path.symm 1)]
      rw [D.natural, mul_one]
    have e1 : D.expand (D.path.symm 1) (D.deck g f) = D.expand (D.path.symm g) f := by
      rw [D.deck_expand (D.path.symm g) f, Equiv.apply_symm_apply]
    simp only [phiA, RingHom.comp_apply, mapRH_coeff, scale_coeff]
    rw [e1, hs, hb, D.substitute, map_mul]
    congr 1
    rw [show D.red (((D.χ d : D.Rˣ) ^ i : D.Rˣ) : D.R) =
      ((Units.map D.red.toMonoidHom ((D.χ d : D.Rˣ) ^ i) : kˣ) : k) from rfl, map_zpow]
  have := congrArg (fun F => (F x).coeff j) hext
  simpa using this

end

end OMA.S_mo_63964.Sol2

open OMA.S_mo_63964.Sol2 in
theorem OMA.solution : type_of% @OMA.S_mo_63964.main := by
  intro p hp k _ _ _ L _ _ _ _ hdeg PiG _ μ hμ a n hn hnp D α hα
  obtain ⟨b, d, hprim, rfl⟩ := hα
  set g := D.generic (D.incl d) with hgdef
  set h := D.generic b with hhdef
  set ζ : kˣ := Units.map D.red.toMonoidHom (D.χ d : D.Rˣ) with hζdef
  have hnk : (n : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p n]
    exact (Nat.Prime.coprime_iff_not_dvd hp.out).mp hnp.symm
  have hζ : IsPrimitiveRoot ζ n := by
    rw [← IsPrimitiveRoot.coe_units_iff]
    exact prim_map D.red hn (IsPrimitiveRoot.coe_units_iff.mpr hprim) hnk
  have hμα : μ (D.sp (b * D.incl d * b⁻¹)) = h * g * h⁻¹ := by
    rw [D.specialize]; simp [map_mul, map_inv, hgdef, hhdef]
  let C := twist (chart0 D) h.symm
  have hform : ∀ x j, (C.emb (μ (D.sp (b * D.incl d * b⁻¹)) x)).coeff j =
      (↑(ζ ^ j) : k) * (C.emb x).coeff j := by
    intro x j
    rw [hμα]
    simp only [C, twist_emb, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    exact chart0_formula D d (h.symm x) j
  exact ⟨C, ζ, hζ, hform, decomp_eq C hn hζ hform, inertia_top C⟩
