import OMAStatements.S_mo_471689
import Mathlib
-- Credit: @pankajarm
open NumberField FractionalIdeal
open scoped nonZeroDivisors

namespace OMA.H471689
open OMA.S_mo_471689

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]

lemma unit_descent (m : ℕ) (u : L) (a : K) (hu : u ≠ 0) (h1 : IsIntegral ℤ u)
    (h2 : IsIntegral ℤ u⁻¹) (h : u ^ m = algebraMap K L a) : ∃ e : (𝓞 K)ˣ, (e.val : K) = a := by
  have inj := (algebraMap K L).injective
  have ha : IsIntegral ℤ a := by
    rw [← isIntegral_algebraMap_iff (A := K) (B := L) inj, ← h]; exact h1.pow m
  have ha' : IsIntegral ℤ a⁻¹ := by
    rw [← isIntegral_algebraMap_iff (A := K) (B := L) inj, map_inv₀, ← h, ← inv_pow]
    exact h2.pow m
  have a0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact pow_ne_zero m hu h
  refine ⟨⟨⟨a, ha⟩, ⟨a⁻¹, ha'⟩, ?_, ?_⟩, rfl⟩
  · apply RingOfIntegers.coe_injective; exact mul_inv_cancel₀ a0
  · apply RingOfIntegers.coe_injective; exact inv_mul_cancel₀ a0

lemma pow_inj {m : ℕ} (hm : m ≠ 0) {I J : FI K} (hI : I ≠ 0) (hJ : J ≠ 0) (h : I ^ m = J ^ m) :
    I = J := by
  have hc : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), count K v I = count K v J := by
    intro v
    have := congrArg (count K v) h
    rw [count_pow, count_pow] at this
    exact mul_left_cancel₀ (by exact_mod_cast hm) this
  rw [← finprod_heightOneSpectrum_factorization' (K := K) hI,
    ← finprod_heightOneSpectrum_factorization' (K := K) hJ]
  simp only [hc]


lemma ur_iff (m : ℕ) {x y : L} {a b c : K} (hx : x ^ m = algebraMap K L a)
    (hy : y ^ m = algebraMap K L b) (hb : b ≠ 0) (hc : c ≠ 0) :
    UnitRoot K m (x / y / algebraMap K L c) ↔ ∃ u : (𝓞 K)ˣ, a = ((u : 𝓞 K) : K) * (b * c ^ m) := by
  unfold UnitRoot
  have e : (x / y / algebraMap K L c) ^ m = algebraMap K L (a / (b * c ^ m)) := by
    rw [div_pow, div_pow, hx, hy, ← map_pow, ← map_div₀, ← map_div₀, div_div]
  simp only [e, (algebraMap K L).injective.eq_iff]
  have : b * c ^ m ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hc)
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u, by rw [← hu, div_mul_cancel₀ _ this]⟩
  · rintro ⟨u, hu⟩; exact ⟨u, by rw [hu, mul_div_cancel_right₀ _ this]⟩

lemma span_eq_iff {x y : K} :
    spanSingleton (𝓞 K)⁰ x = spanSingleton (𝓞 K)⁰ y ↔ ∃ u : (𝓞 K)ˣ, y = ((u : 𝓞 K) : K) * x := by
  rw [spanSingleton_eq_spanSingleton]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z, by rw [← hz, Units.smul_def, Algebra.smul_def]⟩
  · rintro ⟨z, hz⟩; exact ⟨z, by rw [hz, Units.smul_def, Algebra.smul_def]⟩

lemma key {m : ℕ} (hm : m ≠ 0) (I J : (FI K)ˣ) {a b c : K}
    (ha : spanSingleton (𝓞 K)⁰ a = I.val ^ m) (hb : spanSingleton (𝓞 K)⁰ b = J.val ^ m)
    (hc : c ≠ 0) :
    I.val = J.val * spanSingleton (𝓞 K)⁰ c ↔ ∃ u : (𝓞 K)ˣ, a = ((u : 𝓞 K) : K) * (b * c ^ m) := by
  constructor
  · intro h
    have : spanSingleton (𝓞 K)⁰ (b * c ^ m) = spanSingleton (𝓞 K)⁰ a := by
      rw [ha, h, mul_pow, ← hb, spanSingleton_pow, spanSingleton_mul_spanSingleton]
    exact span_eq_iff.mp this
  · intro h
    have h' := span_eq_iff.mpr h
    apply pow_inj hm I.ne_zero
    · exact mul_ne_zero J.ne_zero (by rw [ne_eq, spanSingleton_eq_zero_iff]; exact hc)
    · rw [← ha, mul_pow, ← hb, spanSingleton_pow, spanSingleton_mul_spanSingleton, h']

lemma mk_iff (I J : (FI K)ˣ) :
    ClassGroup.mk K I = ClassGroup.mk K J ↔
      ∃ c : K, c ≠ 0 ∧ I.val = J.val * spanSingleton (𝓞 K)⁰ c := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ClassGroup.mk_eq_one_iff, isPrincipal_iff]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [spanSingleton_zero] at hc
      exact mul_ne_zero I.ne_zero (inv_ne_zero J.ne_zero) hc
    refine ⟨c, hc0, ?_⟩
    rw [mul_inv_eq_iff_eq_mul₀ J.ne_zero] at hc
    rw [hc, mul_comm]
  · rintro ⟨c, -, hc⟩
    refine ⟨c, ?_⟩
    rw [mul_inv_eq_iff_eq_mul₀ J.ne_zero, hc, mul_comm]

lemma span_ne {m : ℕ} {a : K} {I : (FI K)ˣ} (h2 : spanSingleton (𝓞 K)⁰ a = I.val ^ m) :
    a ≠ 0 := by
  rintro rfl
  rw [spanSingleton_zero] at h2
  exact pow_ne_zero m I.ne_zero h2.symm

lemma rep_ne {m : ℕ} {x : L} {I : (FI K)ˣ} (h : Represents m x I) :
    ∃ a : K, x ^ m = algebraMap K L a ∧ spanSingleton (𝓞 K)⁰ a = I.val ^ m ∧ a ≠ 0 := by
  obtain ⟨a, h1, h2⟩ := h
  refine ⟨a, h1, h2, ?_⟩
  rintro rfl
  rw [spanSingleton_zero] at h2
  exact pow_ne_zero m I.ne_zero h2.symm

lemma c2 {m : ℕ} (hm : m ≠ 0) (x y : L) (I J : (FI K)ˣ) (hx : Represents m x I)
    (hy : Represents m y J) :
    (I = J ↔ UnitRoot K m (x / y)) ∧
      (ClassGroup.mk K I = ClassGroup.mk K J ↔
        ∃ c : K, c ≠ 0 ∧ UnitRoot K m (x / y / algebraMap K L c)) := by
  obtain ⟨a, hx1, hx2, ha⟩ := rep_ne hx
  obtain ⟨b, hy1, hy2, hb⟩ := rep_ne hy
  constructor
  · have := (key hm I J hx2 hy2 one_ne_zero).trans (ur_iff m hx1 hy1 hb one_ne_zero).symm
    rw [spanSingleton_one, mul_one, map_one, _root_.div_one] at this
    rw [Units.ext_iff, this]
  · rw [mk_iff]
    constructor
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, (ur_iff m hx1 hy1 hb hc).mpr ((key hm I J hx2 hy2 hc).mp h)⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨c, hc, (key hm I J hx2 hy2 hc).mpr ((ur_iff m hx1 hy1 hb hc).mp h)⟩


variable [IsAlgClosed L]

lemma exists_root {m : ℕ} (hm : m ≠ 0) (z : L) : ∃ x : L, x ^ m = z :=
  IsAlgClosed.exists_pow_nat_eq z (Nat.pos_of_ne_zero hm)

lemma exists_rep {p m : ℕ} (hm : m ≠ 0) (I : Index K p m) : ∃ x : L, Represents m x I.val := by
  obtain ⟨a, ha⟩ := I.2.2.2
  obtain ⟨x, hx⟩ := exists_root (L := L) hm (algebraMap K L a)
  exact ⟨x, a, hx, ha⟩

omit [IsAlgClosed L] in
lemma ur_self {m : ℕ} (hm : m ≠ 0) {x : L} {I : (FI K)ˣ} (h : Represents m x I) :
    UnitRoot K m (x / x) := by
  obtain ⟨a, h1, -, ha⟩ := rep_ne h
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hm, eq_comm, map_eq_zero] at h1
    exact ha h1
  refine ⟨1, ?_⟩
  rw [div_self hx]; simp

lemma cls_iff {p m : ℕ} (I J : Index K p m) :
    cls I = cls J ↔ ClassGroup.mk K I.val = ClassGroup.mk K J.val := Subtype.ext_iff

lemma dom_ok {p m : ℕ} (hm : m ≠ 0) : Domain K L p m := by
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨I, a, hx, ha⟩
    exact ⟨a, I.val, span_ne ha, I.2.1, I.2.2.1, ha, hx⟩
  · rintro ⟨a, I, -, h1, h2, h3, h4⟩
    exact ⟨⟨I, h1, h2, a, h3⟩, a, h4, h3⟩
  · let q : ↥(radicals K L p m) → Index K p m := fun x => Classical.choose x.2
    have hq : ∀ x, Represents m x.val (q x).val := fun x => Classical.choose_spec x.2
    refine ⟨q, ?_, hq, ?_, ?_⟩
    · intro I
      obtain ⟨x, hx⟩ := exists_rep (L := L) hm I
      refine ⟨⟨x, I, hx⟩, ?_⟩
      exact Subtype.ext ((c2 hm x x _ _ (hq ⟨x, I, hx⟩) hx).1.mpr (ur_self hm hx))
    · intro x y
      exact Subtype.ext_iff.trans (c2 hm x.val y.val _ _ (hq x) (hq y)).1
    · intro x y
      exact (cls_iff _ _).trans (c2 hm x.val y.val _ _ (hq x) (hq y)).2

lemma coverage {p m : ℕ} (hm : m ≠ 0) (C : Classes K p m) :
    ∃ (I : Index K p m) (x : L), cls I = C ∧ Represents m x I.val := by
  obtain ⟨I, hI⟩ := C.2
  obtain ⟨x, hx⟩ := exists_rep (L := L) hm I
  exact ⟨I, x, Subtype.ext hI, hx⟩

omit [IsAlgClosed L] in
lemma cls_pow {p m : ℕ} (I : Index K p m) : (cls I).val ^ m = 1 := by
  show (ClassGroup.mk K I.val) ^ m = 1
  rw [← map_pow, ClassGroup.mk_eq_one_iff, isPrincipal_iff]
  obtain ⟨a, ha⟩ := I.2.2.2
  exact ⟨a, by rw [Units.val_pow_eq_pow_val, ← ha]⟩


section ext
variable {T : Type} [Field T] [NumberField T] [Algebra K T]

omit [IsAlgClosed L] in
lemma map_eq (x : K) :
    IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 T)) x = algebraMap K T x := by
  have : (IsFractionRing.map (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 T)) : K →+* T) =
      algebraMap K T := by
    apply IsLocalization.ringHom_ext (𝓞 K)⁰
    ext a
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [IsFractionRing.map, IsLocalization.map_eq]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [this]

omit [IsAlgClosed L] in
lemma ext_span (a : K) : extendedHom T (𝓞 T) (spanSingleton (𝓞 K)⁰ a) =
    spanSingleton (𝓞 T)⁰ (algebraMap K T a) := by
  rw [extendedHom_spanSingleton, map_eq]

omit [IsAlgClosed L] in
lemma ext_mem (I : FI K) (d : ℕ) (h : (d : K) ∈ I) : (d : T) ∈ extendedHom T (𝓞 T) I := by
  show (d : T) ∈ extended T _ I
  rw [mem_extended_iff]
  refine Submodule.subset_span ⟨(d : K), h, ?_⟩
  simp

omit [IsAlgClosed L] in
lemma ext_pow (p n : ℕ) (I : (FI K)ˣ) (a : K)
    (ha : spanSingleton (𝓞 K)⁰ a = I.val ^ (p ^ n)) :
    spanSingleton (𝓞 T)⁰ ((algebraMap K T a) ^ p) =
      (extendedHom T (𝓞 T) I.val) ^ (p ^ (n + 1)) := by
  rw [pow_succ, pow_mul, ← map_pow (extendedHom T (𝓞 T)) I.val (p ^ n), ← ha, ext_span,
    spanSingleton_pow]

variable [Algebra T L] [IsScalarTower K T L]

omit [IsAlgClosed L] in
lemma ext_index (p n : ℕ) (I : Index K p (p ^ n)) :
    ∃ J : Index T p (p ^ (n + 1)), J.val.val = extendedHom T (𝓞 T) I.val.val ∧
      ∀ x : L, Represents (p ^ n) x I.val → Represents (p ^ (n + 1)) x J.val := by
  let φ := (extendedHom T (𝓞 T) : FI K →+* FI T)
  let J0 : (FI T)ˣ := Units.map φ.toMonoidHom I.val
  have hJ0 : J0.val = φ I.val.val := rfl
  obtain ⟨d1, hd1, hm1⟩ := I.2.1
  obtain ⟨d2, hd2, hm2⟩ := I.2.2.1
  obtain ⟨a, ha⟩ := I.2.2.2
  have g : Good p (p ^ (n + 1)) J0 := by
    refine ⟨⟨d1, hd1, ?_⟩, ⟨d2, hd2, ?_⟩, ⟨(algebraMap K T a) ^ p, ?_⟩⟩
    · rw [hJ0]; exact ext_mem _ d1 hm1
    · rw [hJ0, ← map_inv₀]; exact ext_mem _ d2 hm2
    · rw [hJ0]; exact ext_pow p n I.val a ha
  refine ⟨⟨J0, g⟩, rfl, ?_⟩
  rintro x ⟨b, hx, hb⟩
  refine ⟨(algebraMap K T b) ^ p, ?_, ext_pow p n I.val b hb⟩
  rw [pow_succ, pow_mul, hx, map_pow, ← IsScalarTower.algebraMap_apply]

end ext

section gal
variable {F : Type} [Field F] [Algebra F L]

lemma fix_el (E : IntermediateField F L) (σ : E ≃ₐ[F] E) (w : L) (hw : w ∈ E) (b : F)
    (h : algebraMap F L b = w) : (σ ⟨w, hw⟩ : L) = w := by
  have : (⟨w, hw⟩ : E) = algebraMap F E b := Subtype.ext h.symm
  rw [this, σ.commutes]; exact h

lemma wd (E : IntermediateField F L) (σ : E ≃ₐ[F] E) (x y : L) (hx : x ∈ E) (hy : y ∈ E)
    (b : F) (hw : algebraMap F L b = x / y) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    (σ ⟨x, hx⟩ : L) / x = (σ ⟨y, hy⟩ : L) / y := by
  have hm : x / y ∈ E := hw ▸ E.algebraMap_mem b
  have e : (⟨x, hx⟩ : E) = ⟨x / y, hm⟩ * ⟨y, hy⟩ := Subtype.ext (by
    show x = x / y * y; rw [div_mul_cancel₀ _ hy0])
  rw [e, map_mul]
  show (σ ⟨x / y, hm⟩ : L) * (σ ⟨y, hy⟩ : L) / x = _
  rw [fix_el E σ _ hm b hw]
  field_simp

lemma mu_el (E : IntermediateField F L) (σ : E ≃ₐ[F] E) (m : ℕ) (x : L) (hx : x ∈ E)
    (z : L) (hz : x ^ m = z) (b : F) (hb : algebraMap F L b = z) (hz0 : z ≠ 0) :
    ((σ ⟨x, hx⟩ : L) / x) ^ m = 1 := by
  have hzE : z ∈ E := hb ▸ E.algebraMap_mem b
  have e : (⟨x, hx⟩ : E) ^ m = ⟨z, hzE⟩ := Subtype.ext (by simpa using hz)
  have h1 : ((σ ⟨x, hx⟩ : E) : L) ^ m = z := by
    rw [← IntermediateField.coe_pow, ← map_pow, e, fix_el E σ z hzE b hb]
  rw [div_pow, h1, hz, div_self hz0]

variable [Normal F L]

lemma normal_layer {k : Type} [Field k] [NumberField k] [Algebra k L] (p m : ℕ)
    (hk : ∀ a : k, ∃ b : F, algebraMap F L b = algebraMap k L a) :
    Normal F (layer k F L p m) := by
  rw [IntermediateField.normal_iff_forall_map_le]
  intro σ
  rw [layer, IntermediateField.adjoin_map]
  apply IntermediateField.adjoin.mono
  rintro _ ⟨x, ⟨I, a, hx, ha⟩, rfl⟩
  obtain ⟨b, hb⟩ := hk a
  refine ⟨I, a, ?_, ha⟩
  rw [← map_pow, hx, ← hb, σ.commutes]

lemma restr (D U : IntermediateField F L) (i : D ≤ U) [Normal F D] [Normal F U] :
    ∃ r : (U ≃ₐ[F] U) →* (D ≃ₐ[F] D), Function.Surjective r ∧
      (∀ g x, IntermediateField.inclusion i (r g x) = g (IntermediateField.inclusion i x)) := by
  let r0 : (U ≃ₐ[F] U) → (D ≃ₐ[F] D) := fun g => (g.liftNormal L).restrictNormal D
  have key : ∀ g x, ((r0 g x : D) : L) = (g (IntermediateField.inclusion i x) : L) := by
    intro g x
    have h1 := AlgEquiv.restrictNormal_commutes (g.liftNormal L) D x
    have h2 := AlgEquiv.liftNormal_commutes g L (IntermediateField.inclusion i x)
    exact h1.trans h2
  let r : (U ≃ₐ[F] U) →* (D ≃ₐ[F] D) :=
    { toFun := r0
      map_one' := by
        ext x; rw [key]; rfl
      map_mul' := by
        intro g h; ext x
        rw [key, AlgEquiv.mul_apply, AlgEquiv.mul_apply, key]
        congr 2
        exact Subtype.ext (key h x).symm }
  refine ⟨r, ?_, ?_⟩
  · intro h
    refine ⟨(h.liftNormal L).restrictNormal U, ?_⟩
    ext x
    show ((r0 _ x : D) : L) = _
    rw [key]
    have h1 := AlgEquiv.restrictNormal_commutes (h.liftNormal L) U (IntermediateField.inclusion i x)
    have h2 := AlgEquiv.liftNormal_commutes h L x
    exact h1.trans h2
  · intro g x
    exact Subtype.ext (key g x)

omit [Normal F L] in
lemma rep_nz {m : ℕ} (hm : m ≠ 0) {x : L} {I : (FI K)ˣ} (h : Represents m x I) : x ≠ 0 := by
  obtain ⟨a, h1, -, ha⟩ := rep_ne h
  rintro rfl
  rw [zero_pow hm, eq_comm, map_eq_zero] at h1
  exact ha h1

variable {T : Type} [Field T] [NumberField T] [Algebra K T] [Algebra T L] [IsScalarTower K T L]
  [Algebra T F] [IsScalarTower T F L]

lemma pairs (p n : ℕ) (hp : p.Prime)
    (units : ∀ z : L, UnitRoot K (p ^ n) z → ∃ b : F, algebraMap F L b = z) :
    Pairs K p (p ^ n) (layer T F L p (p ^ (n + 1))) := by
  have hm : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  have hKF : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a := fun a =>
    ⟨algebraMap T F (algebraMap K T a), by
      rw [← IsScalarTower.algebraMap_apply T F L, ← IsScalarTower.algebraMap_apply K T L]⟩
  have hTF : ∀ a : T, ∃ b : F, algebraMap F L b = algebraMap T L a := fun a =>
    ⟨algebraMap T F a, (IsScalarTower.algebraMap_apply T F L a).symm⟩
  haveI : Normal F (layer K F L p (p ^ n)) := normal_layer p _ hKF
  haveI : Normal F (layer T F L p (p ^ (n + 1))) := normal_layer p _ hTF
  have radsub : radicals K L p (p ^ n) ⊆ radicals T L p (p ^ (n + 1)) := by
    rintro x ⟨I, hx⟩
    obtain ⟨J, -, hJ⟩ := ext_index (T := T) (L := L) p n I
    exact ⟨J, hJ x hx⟩
  have i : layer K F L p (p ^ n) ≤ layer T F L p (p ^ (n + 1)) :=
    IntermediateField.adjoin.mono F _ _ radsub
  have mem : ∀ x, x ∈ radicals K L p (p ^ n) → x ∈ layer K F L p (p ^ n) :=
    fun x hx => IntermediateField.subset_adjoin F _ hx
  have hF : ∀ (x y : L) (I J : (FI K)ˣ), Represents (p ^ n) x I → Represents (p ^ n) y J →
      ClassGroup.mk K I = ClassGroup.mk K J → ∃ b : F, algebraMap F L b = x / y := by
    intro x y I J hx hy hIJ
    obtain ⟨c, hc, hu⟩ := ((c2 hm x y I J hx hy).2).mp hIJ
    obtain ⟨b1, hb1⟩ := units _ hu
    obtain ⟨b2, hb2⟩ := hKF c
    refine ⟨b1 * b2, ?_⟩
    rw [map_mul, hb1, hb2, div_mul_cancel₀]
    rw [ne_eq, map_eq_zero]; exact hc
  have hmu : ∀ (E : IntermediateField F L) (σ : E ≃ₐ[F] E) (x : L) (hx : x ∈ E) (I : (FI K)ˣ),
      Represents (p ^ n) x I → ((σ ⟨x, hx⟩ : L) / x) ^ (p ^ n) = 1 := by
    intro E σ x hx I hr
    obtain ⟨a, h1, -, ha⟩ := rep_ne hr
    obtain ⟨b, hb⟩ := hKF a
    exact mu_el E σ _ x hx _ h1 b hb (by rw [ne_eq, map_eq_zero]; exact ha)
  obtain ⟨r, hrs, hr⟩ := restr _ _ i
  refine ⟨i, r, hrs, hr, ?_⟩
  choose rep hrep using fun I : Index K p (p ^ n) => exists_rep (L := L) hm I
  choose IC hIC using fun C : Classes K p (p ^ n) => C.2
  have hrm : ∀ I, rep I ∈ layer K F L p (p ^ n) := fun I => mem _ ⟨I, hrep I⟩
  let P : (layer T F L p (p ^ (n + 1)) ≃ₐ[F] layer T F L p (p ^ (n + 1))) →
      Index K p (p ^ n) → Mu L (p ^ n) := fun g I =>
    ⟨(g ⟨rep I, i (hrm I)⟩ : L) / rep I, hmu _ g _ _ I.val (hrep I)⟩
  let Q : (layer K F L p (p ^ n) ≃ₐ[F] layer K F L p (p ^ n)) →
      Classes K p (p ^ n) → Mu L (p ^ n) := fun h C =>
    ⟨(h ⟨rep (IC C), hrm (IC C)⟩ : L) / rep (IC C), hmu _ h _ _ _ (hrep (IC C))⟩
  have hb : ∀ (I : Index K p (p ^ n)) (x : L), Represents (p ^ n) x I.val →
      ∃ hx : x ∈ layer K F L p (p ^ n),
        (∀ g, (P g I).val = (g (⟨x, i hx⟩ : layer T F L p (p ^ (n + 1))) : L) / x) ∧
        (∀ h, (Q h (cls I)).val = (h (⟨x, hx⟩ : layer K F L p (p ^ n)) : L) / x) := by
    intro I x hxr
    refine ⟨mem x ⟨I, hxr⟩, fun g => ?_, fun h => ?_⟩
    · obtain ⟨b, hb⟩ := hF (rep I) x I.val I.val (hrep I) hxr rfl
      exact wd _ g _ _ _ _ b hb (rep_nz hm (hrep I)) (rep_nz hm hxr)
    · obtain ⟨b, hb⟩ := hF (rep (IC (cls I))) x _ I.val (hrep _) hxr (hIC (cls I))
      exact wd _ h _ _ _ _ b hb (rep_nz hm (hrep _)) (rep_nz hm hxr)
  refine ⟨P, Q, ?_, hb, ?_, ?_⟩
  · intro g I
    obtain ⟨hx, h1, h2⟩ := hb I (rep I) (hrep I)
    have e := congrArg Subtype.val (hr g ⟨rep I, hx⟩)
    have e2 : IntermediateField.inclusion i ⟨rep I, hx⟩ = ⟨rep I, i hx⟩ :=
      Subtype.ext (IntermediateField.coe_inclusion i _)
    rw [e2, IntermediateField.coe_inclusion] at e
    apply Subtype.ext
    rw [h1 g, h2 (r g), e]
  · intro g h C
    have hy := hrm (IC C)
    have hy0 := rep_nz hm (hrep (IC C))
    have mu := hmu _ h _ hy _ (hrep (IC C))
    set y := rep (IC C)
    set w := h ⟨y, hy⟩
    obtain ⟨b, hb⟩ := units ((w : L) / y) ⟨1, by rw [mu]; simp⟩
    have hw0 : (w : L) ≠ 0 := by
      intro h0; rw [h0, zero_div, zero_pow hm] at mu; exact zero_ne_one mu
    have W := wd _ g (w : L) y w.2 hy b hb hw0 hy0
    show ((g * h) ⟨y, hy⟩ : L) / y = (g ⟨y, hy⟩ : L) / y * ((w : L) / y)
    rw [AlgEquiv.mul_apply, ← W]
    field_simp
    rfl
  · intro I J
    obtain ⟨d1, hd1, hm1⟩ := I.2.1
    obtain ⟨d2, hd2, hm2⟩ := J.2.1
    obtain ⟨e1, he1, hn1⟩ := I.2.2.1
    obtain ⟨e2, he2, hn2⟩ := J.2.2.1
    obtain ⟨a1, ha1⟩ := I.2.2.2
    obtain ⟨a2, ha2⟩ := J.2.2.2
    have good : Good p (p ^ n) (I.val * J.val) := by
      refine ⟨⟨d1 * d2, Nat.Coprime.mul_left hd1 hd2, ?_⟩, ⟨e1 * e2, Nat.Coprime.mul_left he1 he2, ?_⟩,
        ⟨a1 * a2, ?_⟩⟩
      · rw [Nat.cast_mul, Units.val_mul]; exact mul_mem_mul hm1 hm2
      · rw [Nat.cast_mul, Units.val_mul, mul_inv]; exact mul_mem_mul hn1 hn2
      · rw [← spanSingleton_mul_spanSingleton, ha1, ha2, Units.val_mul, mul_pow]
    obtain ⟨b1, hb1, hc1⟩ := hrep I
    obtain ⟨b2, hb2, hc2⟩ := hrep J
    have hrIJ : Represents (p ^ n) (rep I * rep J) (I.val * J.val) :=
      ⟨b1 * b2, by rw [mul_pow, hb1, hb2, map_mul],
        by rw [← spanSingleton_mul_spanSingleton, hc1, hc2, Units.val_mul, mul_pow]⟩
    refine ⟨⟨I.val * J.val, good⟩, rfl, ?_, fun h => ?_⟩
    · show ClassGroup.mk K (I.val * J.val) = ClassGroup.mk K I.val * ClassGroup.mk K J.val
      exact map_mul _ _ _
    · obtain ⟨hx, -, hQ⟩ := hb ⟨I.val * J.val, good⟩ _ hrIJ
      obtain ⟨hxI, -, hQI⟩ := hb I _ (hrep I)
      obtain ⟨hxJ, -, hQJ⟩ := hb J _ (hrep J)
      rw [hQ h, hQI h, hQJ h]
      have e : (⟨rep I * rep J, hx⟩ : layer K F L p (p ^ n)) = ⟨rep I, hxI⟩ * ⟨rep J, hxJ⟩ :=
        Subtype.ext rfl
      rw [e, map_mul, MulMemClass.coe_mul, div_mul_div_comm]

end gal

theorem sol : type_of% @OMA.S_mo_471689.main := by
  intro K L _ _ _ _ F T _ _ _ _ _ _ _ _ _ _ _ p n hp units
  have hm : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
  have hm1 : p ^ (n + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  refine ⟨fun u a hu h1 h2 h => unit_descent _ u a hu h1 h2 h,
    fun x y I J hx hy => c2 hm x y I J hx hy, fun I a ha => ?_, dom_ok hm, dom_ok hm1,
    coverage hm, fun I => ⟨cls_pow I, ext_index (T := T) (L := L) p n I⟩, ?_, pairs p n hp units⟩
  · obtain ⟨x, hx⟩ := exists_root (L := L) hm (algebraMap K L a)
    exact ⟨x, hx, a, hx, ha⟩
  · rintro x ⟨I, hx⟩
    obtain ⟨J, -, hJ⟩ := ext_index (T := T) (L := L) p n I
    exact ⟨J, hJ x hx⟩

end OMA.H471689

theorem OMA.solution : type_of% @OMA.S_mo_471689.main := OMA.H471689.sol
