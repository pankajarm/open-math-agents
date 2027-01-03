import OMAStatements.S_mo_507155_c2

/-!
# Proof of `OMA.S_mo_507155_c2.main`

Credit: @pankajarm (corrected edition and shorter proof on upstream main);
parent statement `mo-507155` (PR #231538) and first proof (PR #232451)
by @evnsnclr.
-/

open OMA.S_mo_507155_c2
open scoped BigOperators Pointwise Polynomial
open ValuativeRel

namespace OMA.S_mo_507155_c2_Proof

universe u v

/-!
## Part 1. Parent theorem `mo-507155` preserved verbatim
Adapted from `@evnsnclr` (PR #232451) and `@pankajarm`'s shorter proof on upstream main.
-/

private lemma part1_parent :
    ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] (L : Type v) [Field L] [Algebra K L]
      (F : ℕ → IntermediateField K L) [∀ n, FiniteDimensional K (F n)]
      [∀ n, IsAbelianGalois K (F n)],
      Monotone F → (∀ x : L, ∃ n, x ∈ F n) → ¬ FiniteDimensional K L →
      FiniteHasseArf.{u, v} K →
      ∀ r : ℝ, -1 ≤ r → IsUpperJump (towerUpperGroup F) r → ∃ k : ℤ, r = (k : ℝ) := by
  intro K _ _ _ _ L _ _ F _ _ _ _ _ hHA r hr ⟨σ, hσr, hnot⟩
  by_contra hnotint
  push Not at hnotint
  set k : ℤ := ⌊r⌋
  have hk_ge : (-1 : ℤ) ≤ k := Int.le_floor.mpr (by exact_mod_cast hr)
  have hkr : (k : ℝ) < r := lt_of_le_of_ne (Int.floor_le r) (fun h => hnotint k h.symm)
  have hrk1 : r < (k : ℝ) + 1 := Int.lt_floor_add_one r
  have hr_mem : r ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := ⟨hkr, hrk1.le⟩
  have hk1_mem : (k : ℝ) + 1 ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith, le_rfl⟩
  have hσk1 : σ ∈ towerUpperGroup F ((k : ℝ) + 1) := by
    intro n
    have heq := hHA (F n) k r ((k : ℝ) + 1) hk_ge hr_mem hk1_mem
    rw [← heq]
    exact hσr n
  exact hnot ((k : ℝ) + 1) hrk1 hσk1

/-!
## Section 2. Local-field DVR structure of `Integers K E`
-/

section LocalFieldDVR

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (E : Type v) [Field E] [Algebra K E] [FiniteDimensional K E]

private lemma integers_isLocalRing : IsLocalRing (Integers K E) := by
  let : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  have : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup (G := K)
  let : (Valued.v (R := K)).RankOne :=
    { hom' := IsRankLeOne.nonempty.some.emb (R := K).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let : NontriviallyNormedField K := Valued.toNontriviallyNormedField K (ValueGroupWithZero K)
  have : IsUltrametricDist K := inferInstance
  have : CompleteSpace K := inferInstance
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have hmem_int : ∀ x : E, x ∈ Integers K E ↔ spectralNorm K E x ≤ 1 := by
    intro x
    have hint_alg : IsIntegral K x := Algebra.IsIntegral.isIntegral x
    constructor
    · intro hx
      have hx' : IsIntegral (valuation K).integer x := hx
      have hmp := minpoly.isIntegrallyClosed_eq_field_fractions' (R := (valuation K).integer) K hx'
      rw [spectralNorm, spectralValue_le_one_iff (minpoly.monic hint_alg)]
      intro n
      rw [hmp, Polynomial.coeff_map]
      have hc : ((minpoly (valuation K).integer x).coeff n : K) ∈ (valuation K).integer :=
        ((minpoly (valuation K).integer x).coeff n).2
      exact Valued.toNormedField.norm_le_one_iff.mpr hc
    · intro hle
      rw [spectralNorm, spectralValue_le_one_iff (minpoly.monic hint_alg)] at hle
      let P : (valuation K).integer[X] :=
        ∑ n ∈ (minpoly K x).support,
          Polynomial.monomial n ⟨(minpoly K x).coeff n,
            Valued.toNormedField.norm_le_one_iff.mp (hle n)⟩
      have hPmap : P.map (algebraMap (valuation K).integer K) = minpoly K x := by
        ext n
        simp only [P, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial]
        by_cases hn : n ∈ (minpoly K x).support
        · rw [Finset.sum_eq_single n]
          · simp; rfl
          · intro b _ hbn; simp [hbn]
          · intro h; exact False.elim (h hn)
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.notMem_support_iff.mp hn).symm
          · intro b hb
            have hbn : b ≠ n := fun h => hn (h ▸ hb)
            simp [hbn]
      have hPmonic : P.Monic := by
        have hm := minpoly.monic hint_alg
        rw [← hPmap] at hm
        exact Polynomial.monic_of_injective Subtype.val_injective hm
      refine ⟨P, hPmonic, ?_⟩
      have hev := minpoly.aeval K x
      rw [← hPmap, Polynomial.aeval_map_algebraMap] at hev
      simpa [Polynomial.aeval_def] using hev
  have hnonunit : ∀ x : Integers K E, ¬ IsUnit x ↔ spectralNorm K E x < 1 := by
    intro x
    constructor
    · intro hnu
      have hle : spectralNorm K E x ≤ 1 := (hmem_int x).mp x.2
      refine lt_of_le_of_ne hle ?_
      intro heq1
      apply hnu
      have hx0 : (x : E) ≠ 0 := by
        intro h0
        rw [h0, spectralNorm_zero] at heq1
        norm_num at heq1
      let : NormedField E := spectralNorm.normedField K E
      have hinv_norm : spectralNorm K E (x : E)⁻¹ = 1 := by
        change ‖(x : E)⁻¹‖ = 1
        rw [norm_inv]
        change (spectralNorm K E (x : E))⁻¹ = 1
        rw [heq1, inv_one]
      have hinv_mem : (x : E)⁻¹ ∈ Integers K E := (hmem_int _).mpr hinv_norm.le
      exact isUnit_iff_exists_inv.mpr ⟨⟨(x : E)⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
    · intro hlt hu
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
      have hy_le : spectralNorm K E y ≤ 1 := (hmem_int y).mp y.2
      let : NormedField E := spectralNorm.normedField K E
      have hmul : spectralNorm K E ((x : E) * (y : E)) =
          spectralNorm K E (x : E) * spectralNorm K E (y : E) :=
        norm_mul (x : E) (y : E)
      have hxy1 : (x : E) * (y : E) = 1 := congrArg Subtype.val hy
      rw [hxy1, spectralNorm_one] at hmul
      have hprod_lt : spectralNorm K E (x : E) * spectralNorm K E (y : E) < 1 := by
        have hx0 : 0 ≤ spectralNorm K E (x : E) := spectralNorm_nonneg _
        have hy0 : 0 ≤ spectralNorm K E (y : E) := spectralNorm_nonneg _
        nlinarith
      linarith
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  change ¬ IsUnit a at ha
  change ¬ IsUnit b at hb
  change ¬ IsUnit (a + b)
  rw [hnonunit] at ha hb ⊢
  have hna := isNonarchimedean_spectralNorm (K := K) (L := E) (a : E) (b : E)
  exact lt_of_le_of_lt hna (max_lt ha hb)

omit [FiniteDimensional K E] in
private lemma integers_not_isField : ¬ IsField (Integers K E) := by
  intro hf
  obtain ⟨π, hπ0, hπlt⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K)
  have hπ_mem : π ∈ (valuation K).integer := hπlt.le
  let x : Integers K E := algebraMap (valuation K).integer (Integers K E) ⟨π, hπ_mem⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have hval : algebraMap K E π = 0 := congrArg Subtype.val h0
    exact hπ0 ((algebraMap K E).injective (by simpa using hval))
  obtain ⟨y, hy⟩ := hf.mul_inv_cancel hx0
  have hy_int : IsIntegral (valuation K).integer (y : E) := y.2
  have hprod : (algebraMap K E π) * (y : E) = 1 := congrArg Subtype.val hy
  have hy_eq : (y : E) = algebraMap K E π⁻¹ := by
    have : algebraMap K E π * algebraMap K E π⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hπ0, map_one]
    exact mul_left_cancel₀ (by simpa using (map_ne_zero (algebraMap K E)).mpr hπ0)
      (hprod.trans this.symm)
  rw [hy_eq] at hy_int
  have hπinv_int : IsIntegral (valuation K).integer π⁻¹ := by
    rwa [← isIntegral_algebraMap_iff (algebraMap K E).injective]
  have hπinv_mem : π⁻¹ ∈ (valuation K).integer := by
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hπinv_int
    exact hw ▸ w.2
  have h1 : valuation K π⁻¹ ≤ 1 := hπinv_mem
  have h2 : (1 : ValueGroupWithZero K) < valuation K π⁻¹ := by
    rw [map_inv₀]
    exact one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hπ0)) |>.mpr hπlt
  exact not_lt_of_ge h1 h2

private lemma integers_isDVR [Algebra.IsSeparable K E] :
    IsDiscreteValuationRing (Integers K E) := by
  have : IsLocalRing (Integers K E) := integers_isLocalRing K E
  have hded : IsDedekindDomain (Integers K E) :=
    IsIntegralClosure.isDedekindDomain (valuation K).integer K E (Integers K E)
  exact ((IsDiscreteValuationRing.TFAE (Integers K E) (integers_not_isField K E)).out 0 2).mpr hded

private lemma integers_module_finite [Algebra.IsSeparable K E] :
    Module.Finite (valuation K).integer (Integers K E) :=
  IsIntegralClosure.finite (valuation K).integer K E (Integers K E)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K E] in
private lemma integers_isLocalHom :
    IsLocalHom (algebraMap (valuation K).integer (Integers K E)) := by
  constructor
  intro a ha
  by_contra hna
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp ha
  have hprod : (algebraMap K E (a : K)) * (b : E) = 1 := congrArg Subtype.val hb
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hprod
    exact zero_ne_one hprod
  have hval : valuation K (a : K) < 1 := by
    refine lt_of_le_of_ne a.2 ?_
    intro heq1
    apply hna
    have hinv_le : valuation K (a : K)⁻¹ ≤ 1 := by rw [map_inv₀, heq1, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hinv_le⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  have hb_eq : (b : E) = algebraMap K E (a : K)⁻¹ := by
    have : algebraMap K E (a : K) * algebraMap K E (a : K)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
    exact mul_left_cancel₀ (by simpa using (map_ne_zero (algebraMap K E)).mpr ha0)
      (hprod.trans this.symm)
  have hb_int : IsIntegral (valuation K).integer (a : K)⁻¹ := by
    have := b.2
    rw [hb_eq] at this
    exact (isIntegral_algebraMap_iff (algebraMap K E).injective).mp this
  have hinv_mem : (a : K)⁻¹ ∈ (valuation K).integer := by
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hb_int
    exact hw ▸ w.2
  have h2 : (1 : ValueGroupWithZero K) < valuation K (a : K)⁻¹ := by
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0))).mpr hval
  exact not_lt_of_ge hinv_mem h2

private lemma integers_residueField_finite [Algebra.IsSeparable K E] :
    let : IsLocalRing (Integers K E) := integers_isLocalRing K E
    Finite (IsLocalRing.ResidueField (Integers K E)) := by
  have : IsLocalRing (Integers K E) := integers_isLocalRing K E
  have : Module.Finite (valuation K).integer (Integers K E) := integers_module_finite K E
  have hlocal : IsLocalHom (algebraMap (valuation K).integer (Integers K E)) :=
    integers_isLocalHom K E
  let : Algebra (IsLocalRing.ResidueField (valuation K).integer)
      (IsLocalRing.ResidueField (Integers K E)) :=
    (IsLocalRing.ResidueField.map (algebraMap (valuation K).integer (Integers K E))).toAlgebra
  have : IsScalarTower (valuation K).integer (IsLocalRing.ResidueField (valuation K).integer)
      (IsLocalRing.ResidueField (Integers K E)) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      change IsLocalRing.residue (Integers K E) (algebraMap _ _ x) =
        IsLocalRing.ResidueField.map (algebraMap (valuation K).integer (Integers K E))
          (IsLocalRing.residue (valuation K).integer x)
      rw [IsLocalRing.ResidueField.map_residue])
  have : Module.Finite (valuation K).integer (IsLocalRing.ResidueField (Integers K E)) :=
    Module.Finite.of_surjective
      (IsScalarTower.toAlgHom (valuation K).integer (Integers K E)
        (IsLocalRing.ResidueField (Integers K E))).toLinearMap
      IsLocalRing.residue_surjective
  have : Module.Finite (IsLocalRing.ResidueField (valuation K).integer)
      (IsLocalRing.ResidueField (Integers K E)) :=
    Module.Finite.of_restrictScalars_finite (valuation K).integer _ _
  have : Finite (IsLocalRing.ResidueField (valuation K).integer) :=
    inferInstanceAs (Finite 𝓀[K])
  exact Module.finite_of_finite (IsLocalRing.ResidueField (valuation K).integer)

end LocalFieldDVR

/-!
## Section 3. Monogenicity of finite DVR extensions with finite residue fields
-/

section Monogenicity

private lemma polynomial_taylor_mod_sq {R : Type*} [CommRing R] (P : R[X]) (a h : R) :
    ∃ r : R, P.eval (a + h) = P.eval a + h * P.derivative.eval a + h ^ 2 * r := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
      obtain ⟨rp, hrp⟩ := ihp
      obtain ⟨rq, hrq⟩ := ihq
      refine ⟨rp + rq, ?_⟩
      simp only [Polynomial.eval_add, Polynomial.derivative_add, hrp, hrq]
      ring
  | monomial n c =>
      induction n with
      | zero =>
          exact ⟨0, by simp⟩
      | succ m ih =>
          obtain ⟨r, hr⟩ := ih
          cases m with
          | zero =>
              refine ⟨0, ?_⟩
              simp [Polynomial.eval_monomial]
              ring
          | succ m' =>
              refine ⟨a * r + c * ((m' : R) + 1) * a ^ m' + h * r, ?_⟩
              have h1 : Polynomial.eval (a + h) (Polynomial.monomial (m' + 2) c) =
                  (a + h) * Polynomial.eval (a + h) (Polynomial.monomial (m' + 1) c) := by
                simp only [Polynomial.eval_monomial, pow_succ]
                ring
              rw [h1, hr]
              simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial,
                Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
              ring

private lemma addVal_add_eq_min_of_ne {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x y : R}
    (hne : IsDiscreteValuationRing.addVal R x ≠ IsDiscreteValuationRing.addVal R y) :
    IsDiscreteValuationRing.addVal R (x + y) =
      min (IsDiscreteValuationRing.addVal R x) (IsDiscreteValuationRing.addVal R y) := by
  refine le_antisymm ?_ (IsDiscreteValuationRing.addVal_add)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le]
    by_contra hnot
    have hgt' : IsDiscreteValuationRing.addVal R x < IsDiscreteValuationRing.addVal R (x + y) :=
      lt_of_not_ge hnot
    have hx : x = (x + y) + (-y) := by ring
    have hle := IsDiscreteValuationRing.addVal_add (R := R) (a := x + y) (b := -y)
    rw [← hx, AddValuation.map_neg] at hle
    exact not_lt_of_ge hle (lt_min hgt' hlt)
  · rw [min_eq_right hgt.le]
    by_contra hnot
    have hgt' : IsDiscreteValuationRing.addVal R y < IsDiscreteValuationRing.addVal R (x + y) :=
      lt_of_not_ge hnot
    have hy : y = (x + y) + (-x) := by ring
    have hle := IsDiscreteValuationRing.addVal_add (R := R) (a := x + y) (b := -x)
    rw [← hy, AddValuation.map_neg] at hle
    exact not_lt_of_ge hle (lt_min hgt' hgt)

private lemma exists_adjoin_eq_top_of_dvr
    {A : Type u} {B : Type v} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
    [IsLocalHom (algebraMap A B)]
    [Finite (IsLocalRing.ResidueField A)] [Finite (IsLocalRing.ResidueField B)] :
    ∃ z : B, Algebra.adjoin A ({z} : Set B) = ⊤ := by
  let kA := IsLocalRing.ResidueField A
  let kB := IsLocalRing.ResidueField B
  let : Algebra kA kB := (IsLocalRing.ResidueField.map (algebraMap A B)).toAlgebra
  have : IsScalarTower A kA kB := IsScalarTower.of_algebraMap_eq (fun x => by
    change IsLocalRing.residue B (algebraMap A B x) =
      IsLocalRing.ResidueField.map (algebraMap A B) (IsLocalRing.residue A x)
    rw [IsLocalRing.ResidueField.map_residue])
  obtain ⟨u, hu_gen⟩ := IsCyclic.exists_generator (α := kBˣ)
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (R := B) (u : kB)
  have : PerfectField kA := inferInstance
  have hsep : (minpoly kA (u : kB)).Separable :=
    Algebra.IsSeparable.isSeparable kA (u : kB)
  have hder_ne : Polynomial.aeval (u : kB) (minpoly kA (u : kB)).derivative ≠ 0 := by
    intro h0
    have hcop : IsCoprime (minpoly kA (u : kB)) (minpoly kA (u : kB)).derivative := hsep
    obtain ⟨p, q, hpq⟩ := hcop
    have hev := congrArg (Polynomial.aeval (u : kB)) hpq
    simp only [map_add, map_mul, map_one, minpoly.aeval, h0, mul_zero, add_zero] at hev
    exact zero_ne_one hev
  obtain ⟨P, hP⟩ := Polynomial.map_surjective (IsLocalRing.residue A)
    IsLocalRing.residue_surjective (minpoly kA (u : kB))
  have hres_aeval : ∀ (Q : A[X]) (b : B),
      IsLocalRing.residue B (Polynomial.aeval b Q) =
        Polynomial.eval₂ (algebraMap kA kB) (IsLocalRing.residue B b)
          (Q.map (IsLocalRing.residue A)) := by
    intro Q b
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => simp [ihp, ihq]
    | monomial n c =>
        simp only [Polynomial.aeval_monomial, map_mul, map_pow, Polynomial.map_monomial,
          Polynomial.eval₂_monomial]
        congr 1
  have hPa_res : IsLocalRing.residue B (Polynomial.aeval a P) = 0 := by
    rw [hres_aeval, hP, ha]
    exact minpoly.aeval kA (u : kB)
  have hPda_res : IsLocalRing.residue B (Polynomial.aeval a P.derivative) ≠ 0 := by
    rw [hres_aeval, ← Polynomial.derivative_map, hP, ha]
    exact hder_ne
  have hPda_unit : IsUnit (Polynomial.aeval a P.derivative) := by
    by_contra hnu
    have hmem : Polynomial.aeval a P.derivative ∈ IsLocalRing.maximalIdeal B := hnu
    exact hPda_res ((IsLocalRing.residue_eq_zero_iff _).mpr hmem)
  have hPa_mem : Polynomial.aeval a P ∈ IsLocalRing.maximalIdeal B :=
    (IsLocalRing.residue_eq_zero_iff _).mp hPa_res
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  have hPa_ge1 : (1 : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (Polynomial.aeval a P) := by
    have hdvd : ϖ ∣ Polynomial.aeval a P := by
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hPa_mem
      exact hPa_mem
    have hle := (IsDiscreteValuationRing.addVal_le_iff_dvd (R := B)).mpr hdvd
    rwa [IsDiscreteValuationRing.addVal_uniformizer hϖ] at hle
  have hz_ex : ∃ z : B, IsLocalRing.residue B z = (u : kB) ∧
      IsDiscreteValuationRing.addVal B (Polynomial.aeval z P) = 1 := by
    by_cases h1 : IsDiscreteValuationRing.addVal B (Polynomial.aeval a P) = 1
    · exact ⟨a, ha, h1⟩
    · refine ⟨a + ϖ, ?_, ?_⟩
      · rw [map_add, ha, (IsLocalRing.residue_eq_zero_iff _).mpr
          (hϖ.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self ϖ), add_zero]
      · have hPa_ge2 : (2 : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (Polynomial.aeval a P) := by
          cases hv : IsDiscreteValuationRing.addVal B (Polynomial.aeval a P) with
          | top => exact le_top
          | coe n =>
              rw [hv] at hPa_ge1 h1
              have hn1 : 1 ≤ n := by exact_mod_cast hPa_ge1
              have hne1 : n ≠ 1 := fun h => h1 (by simp [h])
              have hn2 : 2 ≤ n := by omega
              exact_mod_cast hn2
        obtain ⟨r, hr⟩ := polynomial_taylor_mod_sq (P.map (algebraMap A B)) a ϖ
        have haeval : ∀ b : B, Polynomial.aeval b P = (P.map (algebraMap A B)).eval b :=
          fun b => by rw [Polynomial.aeval_def, Polynomial.eval_map]
        have hder_eq : (P.map (algebraMap A B)).derivative.eval a =
            Polynomial.aeval a P.derivative := by
          rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def]
        rw [haeval (a + ϖ), hr, ← haeval a, hder_eq]
        have hv_mid : IsDiscreteValuationRing.addVal B (ϖ * Polynomial.aeval a P.derivative) = 1 := by
          rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_uniformizer hϖ,
            IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hPda_unit, add_zero]
        have hv_rem : (2 : ℕ∞) ≤ IsDiscreteValuationRing.addVal B (ϖ ^ 2 * r) := by
          rw [IsDiscreteValuationRing.addVal_mul, hϖ.addVal_pow 2]
          exact le_self_add
        have hv_sum : (2 : ℕ∞) ≤
            IsDiscreteValuationRing.addVal B (Polynomial.aeval a P + ϖ ^ 2 * r) :=
          le_trans (le_min hPa_ge2 hv_rem) IsDiscreteValuationRing.addVal_add
        have hne : IsDiscreteValuationRing.addVal B (ϖ * Polynomial.aeval a P.derivative) ≠
            IsDiscreteValuationRing.addVal B (Polynomial.aeval a P + ϖ ^ 2 * r) := by
          rw [hv_mid]
          intro heq
          rw [← heq] at hv_sum
          exact not_le_of_gt (by decide : (1 : ℕ∞) < 2) hv_sum
        have hrearr : Polynomial.aeval a P + ϖ * Polynomial.aeval a P.derivative + ϖ ^ 2 * r =
            (ϖ * Polynomial.aeval a P.derivative) + (Polynomial.aeval a P + ϖ ^ 2 * r) := by ring
        rw [hrearr, addVal_add_eq_min_of_ne hne, hv_mid]
        exact min_eq_left (le_trans (by decide : (1 : ℕ∞) ≤ 2) hv_sum)
  obtain ⟨z, hz_res, hz_val⟩ := hz_ex
  refine ⟨z, ?_⟩
  set π : B := Polynomial.aeval z P
  have hπ_irred : Irreducible π := by
    have hπ0 : π ≠ 0 := by
      intro h0
      rw [h0, IsDiscreteValuationRing.addVal_zero] at hz_val
      exact ENat.top_ne_natCast 1 hz_val
    obtain ⟨n, uB, huB⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ0 hϖ
    have hn : n = 1 := by
      have h1 := hz_val
      rw [huB, IsDiscreteValuationRing.addVal_def' uB hϖ n] at h1
      exact ENat.natCast_inj.mp h1
    subst hn
    rw [huB, pow_one]
    exact Associated.irreducible ⟨uB, mul_comm ϖ (uB : B)⟩ hϖ
  let S : Subalgebra A B := Algebra.adjoin A ({z} : Set B)
  have haeval_mem : ∀ Q : A[X], Polynomial.aeval z Q ∈ S := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add]; exact S.add_mem ihp ihq
    | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact S.mul_mem (S.algebraMap_mem c) (S.pow_mem (Algebra.subset_adjoin rfl) n)
  have hπ_mem : π ∈ S := haeval_mem P
  let R : Submodule A B := S.toSubmodule
  have hpow_approx : ∀ m : ℕ, ∀ y : B, ∃ x ∈ S, y - x ∈ IsLocalRing.maximalIdeal B ^ m := by
    intro m
    induction m with
    | zero =>
        intro y
        exact ⟨0, S.zero_mem, by simp⟩
    | succ m ih =>
        intro y
        obtain ⟨x, hxS, hdiff⟩ := ih y
        rw [hπ_irred.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdiff
        obtain ⟨w, hw⟩ := hdiff
        have hres_w : ∃ c ∈ S, IsLocalRing.residue B (w - c) = 0 := by
          by_cases hw0 : IsLocalRing.residue B w = 0
          · exact ⟨0, S.zero_mem, by simpa using hw0⟩
          · let wu : kBˣ := Units.mk0 (IsLocalRing.residue B w) hw0
            obtain ⟨k, hk⟩ := hu_gen wu
            have hfin_ord : 0 < orderOf u := orderOf_pos u
            let q : ℕ := (k % (orderOf u : ℤ)).toNat
            have huq : u ^ q = wu := by
              dsimp only at hk
              rw [← hk]
              have hmod : (q : ℤ) = k % (orderOf u : ℤ) :=
                Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity))
              have hdiv : k = (orderOf u : ℤ) * (k / (orderOf u : ℤ)) + (q : ℤ) := by
                rw [hmod]
                exact (Int.mul_ediv_add_emod k (orderOf u : ℤ)).symm
              rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
                one_mul, zpow_natCast]
            refine ⟨z ^ q, S.pow_mem (Algebra.subset_adjoin rfl) q, ?_⟩
            rw [map_sub, map_pow, hz_res]
            have hval : (u : kB) ^ q = IsLocalRing.residue B w := by
              simpa [wu] using congrArg Units.val huq
            rw [hval, sub_self]
        obtain ⟨c, hcS, hc_res⟩ := hres_w
        have hwc_mem : w - c ∈ IsLocalRing.maximalIdeal B :=
          (IsLocalRing.residue_eq_zero_iff _).mp hc_res
        rw [hπ_irred.maximalIdeal_eq, Ideal.mem_span_singleton] at hwc_mem
        obtain ⟨t, ht⟩ := hwc_mem
        refine ⟨x + π ^ m * c, S.add_mem hxS (S.mul_mem (S.pow_mem hπ_mem m) hcS), ?_⟩
        rw [hπ_irred.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        refine ⟨t, ?_⟩
        have hcalc : y - (x + π ^ m * c) = π ^ m * (w - c) := by
          calc y - (x + π ^ m * c) = (y - x) - π ^ m * c := by ring
            _ = π ^ m * w - π ^ m * c := by rw [hw]
            _ = π ^ m * (w - c) := by ring
        rw [hcalc, ht, pow_succ]
        ring
  obtain ⟨ϖA, hϖA⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hϖA_ne : algebraMap A B ϖA ≠ 0 := by
    intro h0
    exact hϖA.ne_zero (FaithfulSMul.algebraMap_injective A B (by simpa using h0))
  obtain ⟨e, uB, huB⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hϖA_ne hπ_irred
  have htop_eq : (⊤ : Submodule A B) ≤ R ⊔ (IsLocalRing.maximalIdeal A • (⊤ : Submodule A B)) := by
    intro y _
    obtain ⟨x, hxS, hdiff⟩ := hpow_approx e y
    have hyx : y = x + (y - x) := by ring
    rw [hyx]
    refine Submodule.add_mem_sup hxS ?_
    rw [hπ_irred.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdiff
    obtain ⟨t, ht⟩ := hdiff
    have hmem_mA : ϖA ∈ IsLocalRing.maximalIdeal A :=
      hϖA.maximalIdeal_eq.symm ▸ Ideal.mem_span_singleton_self ϖA
    have hsmul : y - x = ϖA • ((uB⁻¹ : Bˣ) * t) := by
      rw [Algebra.smul_def, huB, ht]
      calc π ^ e * t = (uB : B) * (uB⁻¹ : Bˣ) * (π ^ e * t) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        _ = (uB : B) * π ^ e * ((uB⁻¹ : Bˣ) * t) := by ring
    rw [hsmul]
    exact Submodule.smul_mem_smul hmem_mA Submodule.mem_top
  have hquot_bot : (⊤ : Submodule A (B ⧸ R)) = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal A)
      (⊤ : Submodule A (B ⧸ R)) Module.Finite.fg_top ?_
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    intro q _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective R q
    have hy := htop_eq (Submodule.mem_top : y ∈ (⊤ : Submodule A B))
    rw [Submodule.mem_sup] at hy
    obtain ⟨x, hxR, w, hw, rfl⟩ := hy
    have hmkx : Submodule.Quotient.mk (p := R) x = 0 := (Submodule.Quotient.mk_eq_zero R).mpr hxR
    rw [Submodule.Quotient.mk_add, hmkx, zero_add]
    have hmap : Submodule.map R.mkQ (IsLocalRing.maximalIdeal A • (⊤ : Submodule A B)) ≤
        IsLocalRing.maximalIdeal A • (⊤ : Submodule A (B ⧸ R)) := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    exact hmap ⟨w, hw, rfl⟩
  ext b
  constructor
  · intro _; trivial
  · intro _
    have h0 : Submodule.Quotient.mk (p := R) b = 0 := by
      have : Submodule.Quotient.mk (p := R) b ∈ (⊥ : Submodule A (B ⧸ R)) :=
        hquot_bot ▸ Submodule.mem_top
      exact this
    exact (Submodule.Quotient.mk_eq_zero R).mp h0

end Monogenicity

/-!
## Section 4. Ramification index `ramIdx`, `e(E/M) = |H_0|`, and Serre Prop. 3
-/

section RamificationIdx

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (E : Type v) [Field E] [Algebra K E]

private def galIntEquiv (σ : E ≃ₐ[K] E) : Integers K E ≃ₐ[(valuation K).integer] Integers K E :=
  { toFun := fun x => ⟨σ (x : E), IsIntegral.map σ.toAlgHom x.2⟩
    invFun := fun x => ⟨σ.symm (x : E), IsIntegral.map σ.symm.toAlgHom x.2⟩
    left_inv := fun x => Subtype.ext (σ.symm_apply_apply (x : E))
    right_inv := fun x => Subtype.ext (σ.apply_symm_apply (x : E))
    map_mul' := fun x y => Subtype.ext (map_mul σ (x : E) (y : E))
    map_add' := fun x y => Subtype.ext (map_add σ (x : E) (y : E))
    commutes' := fun a => Subtype.ext (σ.commutes (a : K)) }

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma galIntEquiv_one (x : Integers K E) : galIntEquiv K E 1 x = x :=
  Subtype.ext rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma galIntEquiv_mul (σ τ : E ≃ₐ[K] E) (x : Integers K E) :
    galIntEquiv K E (σ * τ) x = galIntEquiv K E σ (galIntEquiv K E τ x) :=
  Subtype.ext rfl

private lemma sub_dvd_aeval_sub {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : R[X]) (a b : S) : b - a ∣ Polynomial.aeval b P - Polynomial.aeval a P := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [map_add]
      have h : Polynomial.aeval b p + Polynomial.aeval b q -
          (Polynomial.aeval a p + Polynomial.aeval a q) =
          (Polynomial.aeval b p - Polynomial.aeval a p) +
          (Polynomial.aeval b q - Polynomial.aeval a q) := by ring
      rw [h]
      exact dvd_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.aeval_monomial]
      have h : algebraMap R S c * b ^ n - algebraMap R S c * a ^ n =
          algebraMap R S c * (b ^ n - a ^ n) := by ring
      rw [h]
      exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow b a n) _

variable [FiniteDimensional K E] [Algebra.IsSeparable K E]

private noncomputable def ramIdx (σ : E ≃ₐ[K] E) : ℕ∞ :=
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  ⨅ x : Integers K E, IsDiscreteValuationRing.addVal (Integers K E) (galIntEquiv K E σ x - x)

private lemma addVal_galIntEquiv (σ : E ≃ₐ[K] E) (x : Integers K E) :
    let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
    IsDiscreteValuationRing.addVal (Integers K E) (galIntEquiv K E σ x) =
      IsDiscreteValuationRing.addVal (Integers K E) x := by
  dsimp only
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  by_cases hx : x = 0
  · subst hx; simp [map_zero]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Integers K E)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    have hσϖ : Irreducible (galIntEquiv K E σ ϖ) :=
      (MulEquiv.irreducible_iff (galIntEquiv K E σ).toMulEquiv).mpr hϖ
    have hσu : IsUnit (galIntEquiv K E σ (u : Integers K E)) :=
      u.isUnit.map (galIntEquiv K E σ).toRingHom
    rw [hu, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hσu, zero_add,
      hσϖ.addVal_pow n, IsDiscreteValuationRing.addVal_def' u hϖ n]

private lemma mem_lowerGroup_iff_ramIdx (i : ℤ) (σ : E ≃ₐ[K] E) :
    σ ∈ lowerGroup K E i ↔ ((i + 1).toNat : ℕ∞) ≤ ramIdx K E σ := by
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  have hjac : ((⊥ : Ideal (Integers K E)).jacobson) = IsLocalRing.maximalIdeal (Integers K E) :=
    IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Integers K E)
  constructor
  · intro hσ
    refine le_iInf fun x => ?_
    obtain ⟨y, hy_mem, hy_eq⟩ := hσ x
    have hyx : y = galIntEquiv K E σ x - x := Subtype.ext hy_eq
    rw [← hyx]
    rw [hjac, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hy_mem
    have hle := (IsDiscreteValuationRing.addVal_le_iff_dvd (R := Integers K E)).mpr hy_mem
    rwa [hϖ.addVal_pow] at hle
  · intro hle x
    refine ⟨galIntEquiv K E σ x - x, ?_, rfl⟩
    rw [hjac, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    have hx : ((i + 1).toNat : ℕ∞) ≤
        IsDiscreteValuationRing.addVal (Integers K E) (galIntEquiv K E σ x - x) :=
      le_trans hle (iInf_le _ x)
    rw [← hϖ.addVal_pow] at hx
    exact (IsDiscreteValuationRing.addVal_le_iff_dvd (R := Integers K E)).mp hx

private lemma exists_integers_adjoin_eq_top :
    ∃ z : Integers K E, Algebra.adjoin (valuation K).integer ({z} : Set (Integers K E)) = ⊤ := by
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  have : Module.Finite (valuation K).integer (Integers K E) := integers_module_finite K E
  have : FaithfulSMul (valuation K).integer (Integers K E) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun a b h =>
      Subtype.ext ((algebraMap K E).injective (congrArg Subtype.val h))
  have : IsLocalHom (algebraMap (valuation K).integer (Integers K E)) := integers_isLocalHom K E
  have : Finite (IsLocalRing.ResidueField (Integers K E)) := integers_residueField_finite K E
  have : Finite (IsLocalRing.ResidueField (valuation K).integer) := inferInstanceAs (Finite 𝓀[K])
  exact exists_adjoin_eq_top_of_dvr

private lemma ramIdx_eq_addVal_of_adjoin_eq_top {z : Integers K E}
    (hz : Algebra.adjoin (valuation K).integer ({z} : Set (Integers K E)) = ⊤) (σ : E ≃ₐ[K] E) :
    let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
    ramIdx K E σ = IsDiscreteValuationRing.addVal (Integers K E) (galIntEquiv K E σ z - z) := by
  dsimp only
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  refine le_antisymm (iInf_le _ z) (le_iInf fun x => ?_)
  have hx_mem : x ∈ Algebra.adjoin (valuation K).integer ({z} : Set (Integers K E)) := by
    rw [hz]; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
  obtain ⟨P, rfl⟩ := hx_mem
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hcomm : galIntEquiv K E σ (Polynomial.aeval z P) =
      Polynomial.aeval (galIntEquiv K E σ z) P := by
    rw [Polynomial.aeval_algHom_apply]
  rw [hcomm]
  exact (IsDiscreteValuationRing.addVal_le_iff_dvd (R := Integers K E)).mpr
    (sub_dvd_aeval_sub P z (galIntEquiv K E σ z))

private lemma ramIdx_eq_top_iff (σ : E ≃ₐ[K] E) : ramIdx K E σ = ⊤ ↔ σ = 1 := by
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  have : IsFractionRing (Integers K E) E :=
    IsIntegralClosure.isFractionRing_of_finite_extension (valuation K).integer K E (Integers K E)
  constructor
  · intro htop
    ext y
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Integers K E)) y
    have hfix : ∀ x : Integers K E, σ (x : E) = (x : E) := by
      intro x
      have hx : IsDiscreteValuationRing.addVal (Integers K E) (galIntEquiv K E σ x - x) = ⊤ :=
        top_le_iff.mp (htop ▸ iInf_le _ x)
      have h0 : galIntEquiv K E σ x - x = 0 :=
        (IsDiscreteValuationRing.addVal_eq_top_iff (R := Integers K E)).mp hx
      have heq : galIntEquiv K E σ x = x := sub_eq_zero.mp h0
      exact congrArg Subtype.val heq
    have hb0 : (b : E) ≠ 0 := by
      have : (b : Integers K E) ≠ 0 := nonZeroDivisors.ne_zero hb
      exact fun h => this (Subtype.ext h)
    have hmul : (b : E) * y = (a : E) := by
      rw [← hy]
      exact IsLocalization.mk'_spec' E a ⟨b, hb⟩
    have hσmul : (b : E) * σ y = (a : E) := by
      have := congrArg σ hmul
      rw [map_mul, hfix b, hfix a] at this
      exact this
    exact mul_left_cancel₀ hb0 (hσmul.trans hmul.symm)
  · rintro rfl
    refine top_le_iff.mp (le_iInf fun x => ?_)
    rw [galIntEquiv_one, sub_self, IsDiscreteValuationRing.addVal_zero]

private lemma ramIdx_inv (σ : E ≃ₐ[K] E) : ramIdx K E σ⁻¹ = ramIdx K E σ := by
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  obtain ⟨z, hz⟩ := exists_integers_adjoin_eq_top K E
  rw [ramIdx_eq_addVal_of_adjoin_eq_top K E hz σ⁻¹, ramIdx_eq_addVal_of_adjoin_eq_top K E hz σ]
  rw [← addVal_galIntEquiv K E σ (galIntEquiv K E σ⁻¹ z - z), map_sub, ← galIntEquiv_mul,
    mul_inv_cancel, galIntEquiv_one]
  have hneg : z - galIntEquiv K E σ z = -(galIntEquiv K E σ z - z) := by ring
  rw [hneg, AddValuation.map_neg]

private lemma ramIdx_mul_ge (σ τ : E ≃ₐ[K] E) :
    min (ramIdx K E σ) (ramIdx K E τ) ≤ ramIdx K E (σ * τ) := by
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  obtain ⟨z, hz⟩ := exists_integers_adjoin_eq_top K E
  rw [ramIdx_eq_addVal_of_adjoin_eq_top K E hz (σ * τ),
    ramIdx_eq_addVal_of_adjoin_eq_top K E hz σ,
    ramIdx_eq_addVal_of_adjoin_eq_top K E hz τ]
  have hsplit : galIntEquiv K E (σ * τ) z - z =
      galIntEquiv K E σ (galIntEquiv K E τ z - z) + (galIntEquiv K E σ z - z) := by
    rw [galIntEquiv_mul, map_sub]
    ring
  rw [hsplit]
  have h1 := IsDiscreteValuationRing.addVal_add (R := Integers K E)
    (a := galIntEquiv K E σ (galIntEquiv K E τ z - z)) (b := galIntEquiv K E σ z - z)
  rw [addVal_galIntEquiv K E σ] at h1
  rwa [min_comm]

private lemma ramIdx_mul_eq_min_of_ne {σ τ : E ≃ₐ[K] E} (hne : ramIdx K E σ ≠ ramIdx K E τ) :
    ramIdx K E (σ * τ) = min (ramIdx K E σ) (ramIdx K E τ) := by
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  obtain ⟨z, hz⟩ := exists_integers_adjoin_eq_top K E
  rw [ramIdx_eq_addVal_of_adjoin_eq_top K E hz (σ * τ)]
  rw [ramIdx_eq_addVal_of_adjoin_eq_top K E hz σ,
    ramIdx_eq_addVal_of_adjoin_eq_top K E hz τ] at hne ⊢
  have hsplit : galIntEquiv K E (σ * τ) z - z =
      (galIntEquiv K E σ z - z) + galIntEquiv K E σ (galIntEquiv K E τ z - z) := by
    rw [galIntEquiv_mul, map_sub]
    ring
  rw [hsplit]
  have hne' : IsDiscreteValuationRing.addVal (Integers K E) (galIntEquiv K E σ z - z) ≠
      IsDiscreteValuationRing.addVal (Integers K E) (galIntEquiv K E σ (galIntEquiv K E τ z - z)) := by
    rwa [addVal_galIntEquiv K E σ]
  rw [addVal_add_eq_min_of_ne hne', addVal_galIntEquiv K E σ]

private lemma lowerGroup_one (i : ℤ) : (1 : E ≃ₐ[K] E) ∈ lowerGroup K E i := by
  rw [mem_lowerGroup_iff_ramIdx, (ramIdx_eq_top_iff K E 1).mpr rfl]
  exact le_top

private lemma lowerGroup_mul {i : ℤ} {σ τ : E ≃ₐ[K] E}
    (hσ : σ ∈ lowerGroup K E i) (hτ : τ ∈ lowerGroup K E i) :
    σ * τ ∈ lowerGroup K E i := by
  rw [mem_lowerGroup_iff_ramIdx] at hσ hτ ⊢
  exact le_trans (le_min hσ hτ) (ramIdx_mul_ge K E σ τ)

private lemma lowerGroup_inv {i : ℤ} {σ : E ≃ₐ[K] E} (hσ : σ ∈ lowerGroup K E i) :
    σ⁻¹ ∈ lowerGroup K E i := by
  rw [mem_lowerGroup_iff_ramIdx] at hσ ⊢
  rwa [ramIdx_inv]

private lemma lowerGroup_antitone {i j : ℤ} (hij : i ≤ j) :
    lowerGroup K E j ⊆ lowerGroup K E i := by
  intro σ hσ
  rw [mem_lowerGroup_iff_ramIdx] at hσ ⊢
  have hle : (i + 1).toNat ≤ (j + 1).toNat := Int.toNat_le_toNat (by omega)
  exact le_trans (Nat.cast_le.mpr hle) hσ

private lemma lowerGroup_card_pos (i : ℤ) : 0 < Nat.card (lowerGroup K E i) := by
  have : Nonempty (lowerGroup K E i) := ⟨⟨1, lowerGroup_one K E i⟩⟩
  exact Nat.card_pos

private def lowerSubgroup (i : ℤ) : Subgroup (E ≃ₐ[K] E) where
  carrier := lowerGroup K E i
  mul_mem' := fun hσ hτ => lowerGroup_mul K E hσ hτ
  one_mem' := lowerGroup_one K E i
  inv_mem' := fun hσ => lowerGroup_inv K E hσ

end RamificationIdx

section RamificationRel

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (E : Type v) [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (M : IntermediateField K E) [Normal K M]

private def integersMap : Integers K M →+* Integers K E where
  toFun x := ⟨(x.1 : E), IsIntegral.map M.val x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K E] [IsGalois K E]
  [Normal K M] in
private lemma integersMap_injective : Function.Injective (integersMap K E M) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : Integers K E => (z : E)) h))

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K E] [IsGalois K E]
  [Normal K M] in
private lemma integersMap_isLocalHom : IsLocalHom (integersMap K E M) := by
  constructor
  intro x hx
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have hprod : ((x.1 : E)) * (y : E) = 1 := congrArg Subtype.val hy
  have hx0 : (x.1 : M) ≠ 0 := by
    intro h0
    have : (x.1 : E) = 0 := by simp [h0]
    rw [this, zero_mul] at hprod
    exact zero_ne_one hprod
  have hy_eq : (y : E) = ((x.1⁻¹ : M) : E) := by
    have hxE0 : (x.1 : E) ≠ 0 := by simpa using hx0
    have h1 : (x.1 : E) * ((x.1⁻¹ : M) : E) = 1 := by
      change M.val x.1 * M.val x.1⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    exact mul_left_cancel₀ hxE0 (hprod.trans h1.symm)
  have hxinv_int : IsIntegral (valuation K).integer (x.1⁻¹ : M) := by
    have hy_int : IsIntegral (valuation K).integer (y : E) := y.2
    rw [hy_eq] at hy_int
    exact (isIntegral_algebraMap_iff M.val.injective).mp hy_int
  exact isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, hxinv_int⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K E] [IsGalois K E]
  [Normal K M] in
private lemma integers_isIntegralClosure_rel_aux
    [Algebra (Integers K M) E]
    (hCE : ∀ x : Integers K M, algebraMap (Integers K M) E x = (x.1 : E)) :
    IsIntegralClosure (Integers K E) (Integers K M) E := by
  refine ⟨Subtype.val_injective, fun {x} => ?_⟩
  constructor
  · intro hx
    obtain ⟨P, hPmonic, hPeval⟩ := hx
    have hP_int : IsIntegral (Integers K E) x := by
      refine ⟨P.map (integersMap K E M), hPmonic.map (integersMap K E M), ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap (Integers K E) E).comp (integersMap K E M) =
          algebraMap (Integers K M) E := RingHom.ext fun c => (hCE c).symm
      rw [hcomp]
      exact hPeval
    have : Algebra.IsIntegral (valuation K).integer (Integers K E) :=
      ⟨fun y => (isIntegral_algebraMap_iff (Subtype.val_injective (p := fun z : E =>
        IsIntegral (valuation K).integer z))).mp y.2⟩
    have hxA : IsIntegral (valuation K).integer x :=
      isIntegral_trans (R := (valuation K).integer) (A := Integers K E) (B := E) (x := x) hP_int
    exact ⟨⟨x, hxA⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨P, hPmonic, hPeval⟩ := y.2
    refine ⟨P.map (algebraMap (valuation K).integer (Integers K M)),
      hPmonic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (Integers K M) E).comp (algebraMap (valuation K).integer (Integers K M)) =
        algebraMap (valuation K).integer E := RingHom.ext fun c => by rw [RingHom.comp_apply, hCE]; rfl
    rw [hcomp]
    exact hPeval

private noncomputable def ramIdxRel : ℕ :=
  let : IsDiscreteValuationRing (Integers K M) := integers_isDVR K M
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  let ϖC := (IsDiscreteValuationRing.exists_irreducible (Integers K M)).choose
  (IsDiscreteValuationRing.addVal (Integers K E) (integersMap K E M ϖC)).toNat

omit [Normal K M] in
private lemma addVal_integersMap_uniformizer {ϖC : Integers K M} (hϖC : Irreducible ϖC) :
    let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
    IsDiscreteValuationRing.addVal (Integers K E) (integersMap K E M ϖC) = (ramIdxRel K E M : ℕ∞) := by
  dsimp only
  let : IsDiscreteValuationRing (Integers K M) := integers_isDVR K M
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  let ϖ₀ := (IsDiscreteValuationRing.exists_irreducible (Integers K M)).choose
  have hϖ₀ : Irreducible ϖ₀ := (IsDiscreteValuationRing.exists_irreducible (Integers K M)).choose_spec
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible (Integers K M) hϖ₀ hϖC
  have hne0 : integersMap K E M ϖ₀ ≠ 0 := fun h =>
    hϖ₀.ne_zero (integersMap_injective K E M (h.trans (map_zero _).symm))
  have hfin : IsDiscreteValuationRing.addVal (Integers K E) (integersMap K E M ϖ₀) ≠ ⊤ :=
    fun h => hne0 ((IsDiscreteValuationRing.addVal_eq_top_iff (R := Integers K E)).mp h)
  have hu_unit : IsUnit (integersMap K E M (u : Integers K M)) :=
    u.isUnit.map (integersMap K E M)
  have hval_eq : IsDiscreteValuationRing.addVal (Integers K E) (integersMap K E M ϖC) =
      IsDiscreteValuationRing.addVal (Integers K E) (integersMap K E M ϖ₀) := by
    rw [← hu, map_mul, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu_unit, add_zero]
  rw [hval_eq]
  exact (ENat.natCast_toNat hfin).symm

omit [Normal K M] in
private lemma ramIdxRel_pos : 0 < ramIdxRel K E M := by
  let : IsDiscreteValuationRing (Integers K M) := integers_isDVR K M
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  obtain ⟨ϖC, hϖC⟩ := IsDiscreteValuationRing.exists_irreducible (Integers K M)
  have hnu : ¬ IsUnit (integersMap K E M ϖC) := fun hu =>
    hϖC.not_isUnit ((integersMap_isLocalHom K E M).map_nonunit ϖC hu)
  have hval_ne0 : IsDiscreteValuationRing.addVal (Integers K E) (integersMap K E M ϖC) ≠ 0 :=
    fun h0 => hnu (IsDiscreteValuationRing.addVal_eq_zero_iff.mp h0)
  rw [addVal_integersMap_uniformizer K E M hϖC] at hval_ne0
  exact Nat.pos_of_ne_zero (fun h => hval_ne0 (by simp [h]))

omit [Normal K M] in
private lemma addVal_integersMap (c : Integers K M) :
    let : IsDiscreteValuationRing (Integers K M) := integers_isDVR K M
    let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
    IsDiscreteValuationRing.addVal (Integers K E) (integersMap K E M c) =
      (ramIdxRel K E M : ℕ∞) * IsDiscreteValuationRing.addVal (Integers K M) c := by
  dsimp only
  let : IsDiscreteValuationRing (Integers K M) := integers_isDVR K M
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, IsDiscreteValuationRing.addVal_zero, IsDiscreteValuationRing.addVal_zero]
    have hpos : (ramIdxRel K E M : ℕ∞) ≠ 0 := by
      exact_mod_cast (ramIdxRel_pos K E M).ne'
    exact (ENat.mul_top hpos).symm
  · obtain ⟨ϖC, hϖC⟩ := IsDiscreteValuationRing.exists_irreducible (Integers K M)
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖC
    have hu_unit : IsUnit (integersMap K E M (u : Integers K M)) :=
      u.isUnit.map (integersMap K E M)
    rw [hu, map_mul, map_pow, IsDiscreteValuationRing.addVal_mul,
      IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu_unit, zero_add,
      IsDiscreteValuationRing.addVal_pow, addVal_integersMap_uniformizer K E M hϖC,
      IsDiscreteValuationRing.addVal_def' u hϖC n, mul_comm, nsmul_eq_mul]

private lemma card_inertia_eq_ramIdx_of_dvr
    {C B M_f E_f : Type v}
    [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Finite (IsLocalRing.ResidueField C)]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field M_f] [Field E_f] [Algebra M_f E_f] [FiniteDimensional M_f E_f] [IsGalois M_f E_f]
    [Algebra C M_f] [IsFractionRing C M_f]
    [Algebra B E_f] [IsFractionRing B E_f]
    [Algebra C B] [Algebra C E_f]
    [IsScalarTower C B E_f] [IsScalarTower C M_f E_f]
    [IsIntegralClosure B C E_f]
    [IsLocalHom (algebraMap C B)]
    (hinj : Function.Injective (algebraMap C B))
    {e : ℕ}
    (he : ∀ ϖC : C, Irreducible ϖC →
      IsDiscreteValuationRing.addVal B (algebraMap C B ϖC) = (e : ℕ∞)) :
    Nat.card { g : E_f ≃ₐ[M_f] E_f //
      ∀ x : B, ∃ y : B, y ∈ IsLocalRing.maximalIdeal B ∧
        algebraMap B E_f y = g (algebraMap B E_f x) - algebraMap B E_f x } = e := by
  have : Module.Finite C B := IsIntegralClosure.finite C M_f E_f B
  have : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Module.IsTorsionFree C B :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r x} h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hr => hinj (hr.trans (map_zero _).symm)) id
  have : Module.Free C B := Module.free_of_finite_type_torsion_free'
  have : Module.Flat C B := inferInstance
  let : MulSemiringAction (E_f ≃ₐ[M_f] E_f) B := IsIntegralClosure.MulSemiringAction C M_f E_f B
  have : IsGaloisGroup (E_f ≃ₐ[M_f] E_f) C B :=
    IsGaloisGroup.of_isFractionRing (E_f ≃ₐ[M_f] E_f) C B M_f E_f
  let p : Ideal C := IsLocalRing.maximalIdeal C
  let P : Ideal B := IsLocalRing.maximalIdeal B
  have hLies : P.LiesOver p := by
    constructor
    ext x
    change x ∈ p ↔ algebraMap C B x ∈ P
    simp only [p, P, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun hx hu => hx ((inferInstance : IsLocalHom (algebraMap C B)).map_nonunit x hu),
      fun hx hu => hx (hu.map (algebraMap C B))⟩
  have : Finite p.ResidueField :=
    Finite.of_equiv (IsLocalRing.ResidueField C)
      (Equiv.ofBijective _ p.bijective_algebraMap_quotient_residueField)
  have : PerfectField p.ResidueField := inferInstance
  have hcard_inertia : Nat.card (P.inertia (E_f ≃ₐ[M_f] E_f)) = Ideal.ramificationIdxIn p B :=
    Ideal.card_inertia_eq_ramificationIdxIn (G := E_f ≃ₐ[M_f] E_f) p P
  have hram_eq : Ideal.ramificationIdxIn p B = e := by
    have h1 : Ideal.ramificationIdxIn p B = P.ramificationIdx C :=
      Ideal.ramificationIdxIn_eq_ramificationIdx p P (E_f ≃ₐ[M_f] E_f)
    have hp_ne : p ≠ ⊥ := IsDiscreteValuationRing.not_a_field C
    have h2 : p.ramificationIdx' P = P.ramificationIdx C :=
      Ideal.ramificationIdx'_eq_ramificationIdx p P hp_ne
    rw [h1, ← h2]
    obtain ⟨ϖC, hϖC⟩ := IsDiscreteValuationRing.exists_irreducible C
    obtain ⟨ϖB, hϖB⟩ := IsDiscreteValuationRing.exists_irreducible B
    have hset : { n : ℕ | Ideal.map (algebraMap C B) p ≤ P ^ n } = Set.Iic e := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, p, P, hϖC.maximalIdeal_eq, hϖB.maximalIdeal_eq,
        Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow,
        Ideal.span_singleton_le_span_singleton]
      rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hϖB.addVal_pow, he ϖC hϖC, Nat.cast_le]
    change sSup { n : ℕ | Ideal.map (algebraMap C B) p ≤ P ^ n } = e
    rw [hset]
    exact csSup_Iic
  have hcard_eq : Nat.card { g : E_f ≃ₐ[M_f] E_f //
      ∀ x : B, ∃ y : B, y ∈ P ∧
        algebraMap B E_f y = g (algebraMap B E_f x) - algebraMap B E_f x } =
      Nat.card (P.inertia (E_f ≃ₐ[M_f] E_f)) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨g, hg⟩ => ⟨g, fun x => ?_⟩
        invFun := fun ⟨g, hg⟩ => ⟨g, fun x => ⟨g • x - x, hg x, by
          rw [map_sub]
          exact congrArg (· - algebraMap B E_f x) (algebraMap_galRestrict_apply C g x)⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    obtain ⟨y, hyP, hyeq⟩ := hg x
    have hy : y = g • x - x := (IsIntegralClosure.algebraMap_injective B C E_f) (by
      rw [hyeq, map_sub]
      exact congrArg (· - algebraMap B E_f x) (algebraMap_galRestrict_apply C g x).symm)
    rwa [← hy]
  exact hcard_eq.trans (hcard_inertia.trans hram_eq)

omit [Normal K M] in
private lemma card_inertia_rel_eq_ramIdxRel :
    Nat.card { h : M.fixingSubgroup // (h : E ≃ₐ[K] E) ∈ lowerGroup K E 0 } = ramIdxRel K E M := by
  let : IsDiscreteValuationRing (Integers K M) := integers_isDVR K M
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  have : Finite (IsLocalRing.ResidueField (Integers K M)) := integers_residueField_finite K M
  have : IsFractionRing (Integers K M) M :=
    IsIntegralClosure.isFractionRing_of_finite_extension (valuation K).integer K M (Integers K M)
  have : IsFractionRing (Integers K E) E :=
    IsIntegralClosure.isFractionRing_of_finite_extension (valuation K).integer K E (Integers K E)
  have : FiniteDimensional M E := Module.Finite.of_restrictScalars_finite K M E
  have : IsGalois M E := IsGalois.tower_top_of_isGalois K M E
  let instCB : Algebra (Integers K M) (Integers K E) := (integersMap K E M).toAlgebra
  let instCE : Algebra (Integers K M) E := (M.val.toRingHom.comp (algebraMap (Integers K M) M)).toAlgebra
  have instT1 : @IsScalarTower (Integers K M) (Integers K E) E instCB.toSMul _ instCE.toSMul :=
    @IsScalarTower.of_algebraMap_eq (Integers K M) (Integers K E) E _ _ _ instCB _ instCE
      (fun _ => rfl)
  have instT2 : @IsScalarTower (Integers K M) M E _ _ instCE.toSMul :=
    @IsScalarTower.of_algebraMap_eq (Integers K M) M E _ _ _ _ _ instCE
      (fun _ => rfl)
  have instIC : @IsIntegralClosure (Integers K E) (Integers K M) E _ _ _ instCE _ :=
    @integers_isIntegralClosure_rel_aux K _ _ E _ _ M instCE (fun _ => rfl)
  have hmain := @card_inertia_eq_ramIdx_of_dvr (Integers K M) (Integers K E) M E
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ instCB instCE instT1 instT2 instIC
    (integersMap_isLocalHom K E M) (integersMap_injective K E M) (ramIdxRel K E M)
    (fun ϖC hϖC => addVal_integersMap_uniformizer K E M hϖC)
  have hjac : ((⊥ : Ideal (Integers K E)).jacobson) = IsLocalRing.maximalIdeal (Integers K E) :=
    IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
  have hcard_equiv : Nat.card { h : M.fixingSubgroup // (h : E ≃ₐ[K] E) ∈ lowerGroup K E 0 } =
      Nat.card { g : E ≃ₐ[M] E //
        ∀ x : Integers K E, ∃ y : Integers K E, y ∈ IsLocalRing.maximalIdeal (Integers K E) ∧
          algebraMap (Integers K E) E y = g (algebraMap (Integers K E) E x) - algebraMap (Integers K E) E x } := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨h, hh⟩ => ⟨M.fixingSubgroupEquiv h, fun x => ?_⟩
        invFun := fun ⟨g, hg⟩ => ⟨M.fixingSubgroupEquiv.symm g, fun x => ?_⟩
        left_inv := fun ⟨h, _⟩ => Subtype.ext (M.fixingSubgroupEquiv.symm_apply_apply h)
        right_inv := fun ⟨g, _⟩ => Subtype.ext (M.fixingSubgroupEquiv.apply_symm_apply g) }
    · obtain ⟨y, hy_mem, hy_eq⟩ := hh x
      rw [hjac] at hy_mem
      exact ⟨y, by simpa using hy_mem, hy_eq⟩
    · obtain ⟨y, hy_mem, hy_eq⟩ := hg x
      refine ⟨y, ?_, hy_eq⟩
      rw [hjac]
      simpa using hy_mem
  exact hcard_equiv.trans hmain

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K E] [IsGalois K E] in
private lemma galIntEquiv_integersMap (σ : E ≃ₐ[K] E) (c : Integers K M) :
    galIntEquiv K E σ (integersMap K E M c) =
      integersMap K E M (galIntEquiv K M (σ.restrictNormal M) c) := by
  apply Subtype.ext
  exact (AlgEquiv.restrictNormal_commutes σ M c.1).symm

private lemma addVal_prod {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (s : Finset ι) (f : ι → R) :
    IsDiscreteValuationRing.addVal R (∏ i ∈ s, f i) =
      ∑ i ∈ s, IsDiscreteValuationRing.addVal R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, IsDiscreteValuationRing.addVal_mul, ih]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [IsGalois K E] [Normal K M] in
private lemma intermediateField_adjoin_eq_top_of_integers {z : Integers K E}
    (hz : Algebra.adjoin (valuation K).integer ({z} : Set (Integers K E)) = ⊤) :
    IntermediateField.adjoin M ({(z : E)} : Set E) = ⊤ := by
  have : IsFractionRing (Integers K E) E :=
    IsIntegralClosure.isFractionRing_of_finite_extension (valuation K).integer K E (Integers K E)
  have hmem_int : ∀ w : Integers K E, (w : E) ∈ IntermediateField.adjoin M ({(z : E)} : Set E) := by
    intro w
    have hw_mem : w ∈ Algebra.adjoin (valuation K).integer ({z} : Set (Integers K E)) := by
      rw [hz]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw_mem
    obtain ⟨P, rfl⟩ := hw_mem
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
        rw [map_add, Subalgebra.coe_add]
        exact add_mem ihp ihq
    | monomial n c =>
        rw [Polynomial.aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow]
        refine mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin M ({(z : E)} : Set E)
          (Set.mem_singleton (z : E))) n)
        have hc_eq : ((algebraMap (valuation K).integer (Integers K E) c : Integers K E) : E) =
            algebraMap M E (algebraMap K M (c : K)) := rfl
        rw [hc_eq]
        exact IntermediateField.algebraMap_mem _ (algebraMap K M (c : K))
  ext x
  constructor
  · intro _; trivial
  · intro _
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := Integers K E) x
    exact div_mem (hmem_int u) (hmem_int v)

private lemma serre_prop3 (τ : M ≃ₐ[K] M) (σ : E ≃ₐ[K] E)
    (hσ : σ.restrictNormal M = τ) :
    let : Fintype M.fixingSubgroup := Fintype.ofFinite _
    (ramIdxRel K E M : ℕ∞) * ramIdx K M τ =
      ∑ h : M.fixingSubgroup, ramIdx K E (σ * (h : E ≃ₐ[K] E)) := by
  dsimp only
  let : Fintype M.fixingSubgroup := Fintype.ofFinite _
  let : IsDiscreteValuationRing (Integers K M) := integers_isDVR K M
  let : IsDiscreteValuationRing (Integers K E) := integers_isDVR K E
  obtain ⟨z, hz⟩ := exists_integers_adjoin_eq_top K E
  obtain ⟨y, hy⟩ := exists_integers_adjoin_eq_top K M
  let a : Integers K E := integersMap K E M (galIntEquiv K M τ y - y)
  let b : Integers K E := ∏ h : M.fixingSubgroup, (galIntEquiv K E (σ * (h : E ≃ₐ[K] E)) z - z)
  have hva : IsDiscreteValuationRing.addVal (Integers K E) a =
      (ramIdxRel K E M : ℕ∞) * ramIdx K M τ := by
    rw [addVal_integersMap K E M, ramIdx_eq_addVal_of_adjoin_eq_top K M hy τ]
  have hvb : IsDiscreteValuationRing.addVal (Integers K E) b =
      ∑ h : M.fixingSubgroup, ramIdx K E (σ * (h : E ≃ₐ[K] E)) := by
    dsimp only [b]
    rw [addVal_prod]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact (ramIdx_eq_addVal_of_adjoin_eq_top K E hz (σ * (h : E ≃ₐ[K] E))).symm
  rw [← hva, ← hvb]
  let fB : (Integers K E)[X] :=
    ∏ h : M.fixingSubgroup, (Polynomial.X - Polynomial.C (galIntEquiv K E h.1 z))
  have hfB_monic : fB.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)
  have hfB_fixed : ∀ k : M.fixingSubgroup, fB.map (galIntEquiv K E k.1).toRingHom = fB := by
    intro k
    dsimp only [fB]
    rw [Polynomial.map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft k) _ _ fun h => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hfB_coeff_mem : ∀ n : ℕ, ∃ c : Integers K M, integersMap K E M c = fB.coeff n := by
    intro n
    have hmemM : ((fB.coeff n : Integers K E) : E) ∈ M := by
      have hfixM : IntermediateField.fixedField M.fixingSubgroup = M :=
        IsGalois.fixedField_fixingSubgroup M
      rw [← hfixM, IntermediateField.mem_fixedField_iff]
      intro k hk
      have h1 := congrArg (fun p : (Integers K E)[X] => p.coeff n) (hfB_fixed ⟨k, hk⟩)
      rw [Polynomial.coeff_map] at h1
      exact congrArg Subtype.val h1
    have hintM : IsIntegral (valuation K).integer (⟨((fB.coeff n : Integers K E) : E), hmemM⟩ : M) :=
      (isIntegral_algebraMap_iff M.val.injective).mp (fB.coeff n).2
    exact ⟨⟨⟨((fB.coeff n : Integers K E) : E), hmemM⟩, hintM⟩, Subtype.ext rfl⟩
  let f : (Integers K M)[X] :=
    ∑ n ∈ fB.support, Polynomial.monomial n (hfB_coeff_mem n).choose
  have hf_map : f.map (integersMap K E M) = fB := by
    ext n
    simp only [f, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases hn : n ∈ fB.support
    · rw [Finset.sum_eq_single n]
      · simp [(hfB_coeff_mem n).choose_spec]
      · intro m _ hmn; simp [hmn]
      · intro h; exact False.elim (h hn)
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hn]
      · intro m hm
        have hmn : m ≠ n := fun h => hn (h ▸ hm)
        simp [hmn]
  have hf_monic : f.Monic := by
    have hm := hfB_monic
    rw [← hf_map] at hm
    exact Polynomial.monic_of_injective (integersMap_injective K E M) hm
  have hf_natDeg : f.natDegree = Fintype.card M.fixingSubgroup := by
    have hdeg1 : f.natDegree = fB.natDegree := by
      rw [← hf_map]
      exact (Polynomial.natDegree_map_eq_of_injective (integersMap_injective K E M) f).symm
    rw [hdeg1]
    dsimp only [fB]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  have hfB_eval_z : fB.eval z = 0 := by
    dsimp only [fB]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : M.fixingSubgroup)) ?_
    simp [galIntEquiv_one]
  have hf_σ_eval : ((f.map (galIntEquiv K M τ).toRingHom).map (integersMap K E M)).eval z =
      (-1 : Integers K E) ^ Fintype.card M.fixingSubgroup * b := by
    have hmap_eq : (f.map (galIntEquiv K M τ).toRingHom).map (integersMap K E M) =
        fB.map (galIntEquiv K E σ).toRingHom := by
      rw [← hf_map, Polynomial.map_map, Polynomial.map_map]
      congr 1
      refine RingHom.ext fun c => ?_
      change integersMap K E M (galIntEquiv K M τ c) =
        galIntEquiv K E σ (integersMap K E M c)
      rw [galIntEquiv_integersMap K E M σ c, hσ]
    rw [hmap_eq]
    dsimp only [fB, b]
    rw [Polynomial.map_prod, Polynomial.eval_prod]
    have hprod_neg : ∏ h : M.fixingSubgroup,
        (z - galIntEquiv K E (σ * h.1) z) =
        ∏ h : M.fixingSubgroup, ((-1 : Integers K E) * (galIntEquiv K E (σ * h.1) z - z)) := by
      refine Finset.prod_congr rfl fun h _ => by ring
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hprod_neg
    convert hprod_neg using 1
    refine Finset.prod_congr rfl fun h _ => ?_
    simp [galIntEquiv_mul]
  have ha_dvd_b : a ∣ b := by
    have hdiff_eval :
        (((f.map (galIntEquiv K M τ).toRingHom - f).map (integersMap K E M))).eval z =
        (-1 : Integers K E) ^ Fintype.card M.fixingSubgroup * b := by
      rw [Polynomial.map_sub, Polynomial.eval_sub, hf_σ_eval, hf_map, hfB_eval_z, sub_zero]
    have hcoeff_dvd : ∀ n : ℕ,
        a ∣ ((f.map (galIntEquiv K M τ).toRingHom - f).map (integersMap K E M)).coeff n := by
      intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_map]
      have hc_mem : f.coeff n ∈ Algebra.adjoin (valuation K).integer ({y} : Set (Integers K M)) := by
        rw [hy]; trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc_mem
      obtain ⟨Q, hQ⟩ := hc_mem
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hQ
      have hcomm : galIntEquiv K M τ (f.coeff n) = Polynomial.aeval (galIntEquiv K M τ y) Q := by
        rw [← hQ, Polynomial.aeval_algHom_apply]
      have hdvdC : galIntEquiv K M τ y - y ∣ galIntEquiv K M τ (f.coeff n) - f.coeff n := by
        rw [hcomm, ← hQ]
        exact sub_dvd_aeval_sub Q y (galIntEquiv K M τ y)
      exact map_dvd (integersMap K E M) hdvdC
    have hdvd_eval : a ∣
        (((f.map (galIntEquiv K M τ).toRingHom - f).map (integersMap K E M))).eval z := by
      rw [Polynomial.eval_eq_sum_range]
      refine Finset.dvd_sum fun n _ => dvd_mul_of_dvd_left (hcoeff_dvd n) _
    rw [hdiff_eval] at hdvd_eval
    obtain ⟨q, hq⟩ := hdvd_eval
    refine ⟨(-1 : Integers K E) ^ Fintype.card M.fixingSubgroup * q, ?_⟩
    have hsq : ((-1 : Integers K E) ^ Fintype.card M.fixingSubgroup) *
        ((-1 : Integers K E) ^ Fintype.card M.fixingSubgroup) = 1 := by
      rw [← mul_pow]; norm_num
    calc b = 1 * b := (one_mul b).symm
      _ = ((-1 : Integers K E) ^ Fintype.card M.fixingSubgroup *
            (-1 : Integers K E) ^ Fintype.card M.fixingSubgroup) * b := by rw [hsq]
      _ = (-1 : Integers K E) ^ Fintype.card M.fixingSubgroup *
            ((-1 : Integers K E) ^ Fintype.card M.fixingSubgroup * b) := by ring
      _ = (-1 : Integers K E) ^ Fintype.card M.fixingSubgroup * (a * q) := by rw [hq]
      _ = a * ((-1 : Integers K E) ^ Fintype.card M.fixingSubgroup * q) := by ring
  have hb_dvd_a : b ∣ a := by
    have hy_mem : integersMap K E M y ∈ Algebra.adjoin (valuation K).integer ({z} : Set (Integers K E)) := by
      rw [hz]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_mem
    obtain ⟨g, hg⟩ := hy_mem
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hg
    let hpoly : (Integers K M)[X] := g.map (algebraMap (valuation K).integer (Integers K M)) - Polynomial.C y
    let q : (Integers K M)[X] := hpoly /ₘ f
    let r : (Integers K M)[X] := hpoly %ₘ f
    have hdiv : r + f * q = hpoly := Polynomial.modByMonic_add_div hpoly f
    have hhpoly_eval : (hpoly.map (integersMap K E M)).eval z = 0 := by
      dsimp only [hpoly]
      rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C, Polynomial.eval_sub,
        Polynomial.eval_C]
      have hcomp : (integersMap K E M).comp (algebraMap (valuation K).integer (Integers K M)) =
          algebraMap (valuation K).integer (Integers K E) := by
        ext c; rfl
      rw [hcomp, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, hg, sub_self]
    have hr_eval : (r.map (integersMap K E M)).eval z = 0 := by
      have h := congrArg (fun p : (Integers K M)[X] => (p.map (integersMap K E M)).eval z) hdiv
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
        hf_map, hfB_eval_z, zero_mul, add_zero, hhpoly_eval] at h
      exact h
    have hr_zero : r = 0 := by
      by_contra hr0
      have hf_ne_one : f ≠ 1 := by
        intro h1
        have hpos : 0 < Fintype.card M.fixingSubgroup := Fintype.card_pos
        rw [h1, Polynomial.natDegree_one] at hf_natDeg
        omega
      have hr_deg : r.natDegree < f.natDegree :=
        Polynomial.natDegree_modByMonic_lt hpoly hf_monic hf_ne_one
      have : FiniteDimensional M E := Module.Finite.of_restrictScalars_finite K M E
      have : IsGalois M E := IsGalois.tower_top_of_isGalois K M E
      have hmin_dvd : minpoly M (z : E) ∣ r.map (algebraMap (Integers K M) M) := by
        refine minpoly.dvd M (z : E) ?_
        have h1 : Polynomial.aeval (z : E) (r.map (algebraMap (Integers K M) M)) =
            ((Polynomial.eval z (r.map (integersMap K E M)) : Integers K E) : E) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval_map]
          have hcomp : (algebraMap M E).comp (algebraMap (Integers K M) M) =
              (algebraMap (Integers K E) E).comp (integersMap K E M) := by ext c; rfl
          rw [hcomp]
          exact (Polynomial.hom_eval₂ r (integersMap K E M) (algebraMap (Integers K E) E) z).symm
        rw [h1, hr_eval, Subalgebra.coe_zero]
      have hrmap_ne : r.map (algebraMap (Integers K M) M) ≠ 0 := by
        intro h0
        apply hr0
        ext n
        have := congrArg (fun p : M[X] => p.coeff n) h0
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
        simpa using this
      have hdeg_le : (minpoly M (z : E)).natDegree ≤ (r.map (algebraMap (Integers K M) M)).natDegree :=
        Polynomial.natDegree_le_of_dvd hmin_dvd hrmap_ne
      have hdeg_r : (r.map (algebraMap (Integers K M) M)).natDegree = r.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Subtype.val_injective r
      have hadj_top : IntermediateField.adjoin M ({(z : E)} : Set E) = ⊤ :=
        intermediateField_adjoin_eq_top_of_integers K E M hz
      have hmin_deg : (minpoly M (z : E)).natDegree = Fintype.card M.fixingSubgroup := by
        have h1 : (minpoly M (z : E)).natDegree = Module.finrank M (IntermediateField.adjoin M ({(z : E)} : Set E)) :=
          (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (z : E))).symm
        rw [h1, hadj_top, LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv,
          ← IsGalois.card_aut_eq_finrank M E]
        exact (Nat.card_congr M.fixingSubgroupEquiv.toEquiv).symm.trans (Nat.card_eq_fintype_card)
      omega
    rw [hr_zero, zero_add] at hdiv
    have hτ_div := congrArg (Polynomial.map (galIntEquiv K M τ).toRingHom) hdiv
    rw [Polynomial.map_mul] at hτ_div
    have hτ_hpoly : hpoly.map (galIntEquiv K M τ).toRingHom =
        g.map (algebraMap (valuation K).integer (Integers K M)) -
          Polynomial.C (galIntEquiv K M τ y) := by
      dsimp only [hpoly]
      rw [Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]
      congr 2
      exact RingHom.ext fun c => (galIntEquiv K M τ).commutes c
    rw [hτ_hpoly] at hτ_div
    have hev := congrArg (fun p : (Integers K M)[X] => (p.map (integersMap K E M)).eval z) hτ_div
    rw [Polynomial.map_mul, Polynomial.eval_mul, hf_σ_eval, Polynomial.map_sub, Polynomial.map_map,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C] at hev
    have hcomp : (integersMap K E M).comp (algebraMap (valuation K).integer (Integers K M)) =
        algebraMap (valuation K).integer (Integers K E) := by ext c; rfl
    have hg_eval : Polynomial.eval z (Polynomial.map (algebraMap (valuation K).integer (Integers K E)) g) =
        integersMap K E M y := by
      rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, hg]
    rw [Polynomial.map_map, hcomp, hg_eval] at hev
    have hneg_a : integersMap K E M y - integersMap K E M (galIntEquiv K M τ y) = -a := by
      dsimp only [a]
      rw [map_sub]
      ring
    rw [hneg_a] at hev
    refine ⟨-((-1 : Integers K E) ^ Fintype.card M.fixingSubgroup *
        (q.map ((integersMap K E M).comp (galIntEquiv K M τ).toRingHom)).eval z), ?_⟩
    have := congrArg Neg.neg hev
    rw [neg_neg] at this
    calc a = -(((-1 : Integers K E) ^ Fintype.card M.fixingSubgroup * b) *
          (q.map ((integersMap K E M).comp (galIntEquiv K M τ).toRingHom)).eval z) := this.symm
      _ = b * -((-1 : Integers K E) ^ Fintype.card M.fixingSubgroup *
          (q.map ((integersMap K E M).comp (galIntEquiv K M τ).toRingHom)).eval z) := by ring
  exact le_antisymm
    ((IsDiscreteValuationRing.addVal_le_iff_dvd (R := Integers K E)).mpr ha_dvd_b)
    ((IsDiscreteValuationRing.addVal_le_iff_dvd (R := Integers K E)).mpr hb_dvd_a)

end RamificationRel

/-!
## Section 5. Piecewise-linear Herbrand function and Herbrand's theorem (Part 2)
-/

section HerbrandTheorem

private noncomputable def plHerbrand (c : ℤ → ℕ) (t : ℝ) : ℝ :=
  if t ≤ 0 then t else
    let m := ⌊t⌋₊
    ((∑ j ∈ Finset.range m, (c (j + 1 : ℤ) : ℝ)) +
      (t - m) * (c (m + 1 : ℤ) : ℝ)) / (c 0 : ℝ)

private lemma plHerbrand_of_nonpos (c : ℤ → ℕ) {t : ℝ} (ht : t ≤ 0) :
    plHerbrand c t = t := by
  simp [plHerbrand, ht]

private lemma plHerbrand_natCast (c : ℤ → ℕ) (m : ℕ) :
    plHerbrand c (m : ℝ) =
      (∑ j ∈ Finset.range m, (c (j + 1 : ℤ) : ℝ)) / (c 0 : ℝ) := by
  cases m with
  | zero =>
      simp [plHerbrand]
  | succ m =>
      have hpos : ¬ ((m + 1 : ℕ) : ℝ) ≤ 0 := not_le.mpr (by positivity)
      rw [plHerbrand, if_neg hpos, Nat.floor_natCast]
      simp

private lemma plHerbrand_on_Icc (c : ℤ → ℕ) (m : ℕ) {t : ℝ}
    (ht1 : (m : ℝ) ≤ t) (ht2 : t ≤ (m : ℝ) + 1) :
    plHerbrand c t =
      plHerbrand c (m : ℝ) + (t - (m : ℝ)) * ((c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ)) := by
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  · have htpos : ¬ t ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rcases eq_or_lt_of_le ht2 with rfl | ht2'
    · have hm1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hm1, plHerbrand_natCast, plHerbrand_natCast, Finset.sum_range_succ]
      have hdiff : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [hdiff, one_mul, add_div]
    · have hfl : ⌊t⌋₊ = m := by
        rw [Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) m])]
        exact ⟨ht1'.le, ht2'⟩
      rw [plHerbrand, if_neg htpos, hfl, plHerbrand_natCast]
      ring

private lemma plHerbrand_sub_of_Icc (c : ℤ → ℕ) (m : ℕ) {t₁ t₂ : ℝ}
    (ht1 : (m : ℝ) ≤ t₁) (h12 : t₁ ≤ t₂) (ht2 : t₂ ≤ (m : ℝ) + 1) :
    plHerbrand c t₂ - plHerbrand c t₁ =
      (t₂ - t₁) * ((c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ)) := by
  rw [plHerbrand_on_Icc c m (le_trans ht1 h12) ht2,
    plHerbrand_on_Icc c m ht1 (le_trans h12 ht2)]
  ring

private lemma plHerbrand_strictMono {c : ℤ → ℕ} (hc : ∀ i, 0 < c i) :
    StrictMono (plHerbrand c) := by
  have hstep : ∀ (m : ℕ) {a b : ℝ}, (m : ℝ) ≤ a → a < b → b ≤ (m : ℝ) + 1 →
      plHerbrand c a < plHerbrand c b := by
    intro m a b ha hab hb
    have hsub := plHerbrand_sub_of_Icc c m ha hab.le hb
    have hpos : 0 < (c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ) := by
      have h1 : (0 : ℝ) < c (m + 1 : ℤ) := by exact_mod_cast hc _
      have h2 : (0 : ℝ) < c 0 := by exact_mod_cast hc 0
      exact div_pos h1 h2
    have hdiff : 0 < (b - a) * ((c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ)) :=
      mul_pos (sub_pos.mpr hab) hpos
    linarith
  have hnat : StrictMono (fun m : ℕ => plHerbrand c (m : ℝ)) :=
    strictMono_nat_of_lt_succ fun m => by
      have := hstep m le_rfl (by linarith : (m : ℝ) < (m : ℝ) + 1) le_rfl
      simpa [Nat.cast_add, Nat.cast_one] using this
  have hnonneg : ∀ {a b : ℝ}, 0 ≤ a → a < b → plHerbrand c a < plHerbrand c b := by
    intro a b ha hab
    set m₁ := ⌊a⌋₊
    set m₂ := ⌊b⌋₊
    have hm1_le : (m₁ : ℝ) ≤ a := Nat.floor_le ha
    have ha_lt : a < (m₁ : ℝ) + 1 := Nat.lt_floor_add_one a
    have hm2_le : (m₂ : ℝ) ≤ b := Nat.floor_le (le_trans ha hab.le)
    have hb_lt : b < (m₂ : ℝ) + 1 := Nat.lt_floor_add_one b
    have hm12 : m₁ ≤ m₂ := Nat.floor_mono hab.le
    rcases eq_or_lt_of_le hm12 with heq | hlt
    · rw [← heq] at hb_lt
      exact hstep m₁ hm1_le hab hb_lt.le
    · have h1 : plHerbrand c a < plHerbrand c ((m₁ + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hstep m₁ hm1_le ha_lt le_rfl
      have h2 : plHerbrand c ((m₁ + 1 : ℕ) : ℝ) ≤ plHerbrand c (m₂ : ℝ) :=
        hnat.monotone hlt
      have h3 : plHerbrand c (m₂ : ℝ) ≤ plHerbrand c b := by
        rcases eq_or_lt_of_le hm2_le with heq2 | hlt2
        · rw [heq2]
        · exact (hstep m₂ le_rfl hlt2 hb_lt.le).le
      linarith
  intro a b hab
  by_cases ha : a ≤ 0
  · by_cases hb : b ≤ 0
    · rw [plHerbrand_of_nonpos c ha, plHerbrand_of_nonpos c hb]; exact hab
    · push Not at hb
      rw [plHerbrand_of_nonpos c ha]
      have h0 : plHerbrand c 0 = 0 := plHerbrand_of_nonpos c le_rfl
      have h0b : plHerbrand c 0 < plHerbrand c b := hnonneg le_rfl hb
      linarith
  · push Not at ha
    exact hnonneg ha.le hab

private lemma plHerbrand_exists_eq {c : ℤ → ℕ} (hc : ∀ i, 0 < c i)
    (u : ℝ) (hu : -1 ≤ u) :
    ∃ t : ℝ, -1 ≤ t ∧ plHerbrand c t = u := by
  by_cases hu0 : u ≤ 0
  · exact ⟨u, hu, plHerbrand_of_nonpos c hu0⟩
  · push Not at hu0
    have hge : ∀ m : ℕ, (m : ℝ) / (c 0 : ℝ) ≤ plHerbrand c (m : ℝ) := by
      intro m
      rw [plHerbrand_natCast]
      have hc0 : (0 : ℝ) < c 0 := by exact_mod_cast hc 0
      refine div_le_div_of_nonneg_right ?_ hc0.le
      have hsum : (m : ℝ) = ∑ _j ∈ Finset.range m, (1 : ℝ) := by simp
      rw [hsum]
      refine Finset.sum_le_sum fun j _ => ?_
      exact_mod_cast hc (j + 1 : ℤ)
    have hex : ∃ m : ℕ, u < plHerbrand c ((m + 1 : ℕ) : ℝ) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (u * (c 0 : ℝ))
      refine ⟨N, ?_⟩
      have hc0 : (0 : ℝ) < c 0 := by exact_mod_cast hc 0
      have h1 : u < ((N + 1 : ℕ) : ℝ) / (c 0 : ℝ) := by
        rw [lt_div_iff₀ hc0]
        have : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      exact lt_of_lt_of_le h1 (hge (N + 1))
    let m : ℕ := Nat.find hex
    have hm_gt : u < plHerbrand c ((m + 1 : ℕ) : ℝ) := Nat.find_spec hex
    have hm_le : plHerbrand c (m : ℝ) ≤ u := by
      cases hm : m with
      | zero =>
          simp [plHerbrand, hu0.le]
      | succ k =>
          have hk := Nat.find_min hex (show k < Nat.find hex by omega)
          push Not at hk
          exact hk
    have hslope_pos : 0 < (c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ) := by
      have h1 : (0 : ℝ) < c (m + 1 : ℤ) := by exact_mod_cast hc _
      have h2 : (0 : ℝ) < c 0 := by exact_mod_cast hc 0
      exact div_pos h1 h2
    let t : ℝ := (m : ℝ) + (u - plHerbrand c (m : ℝ)) / ((c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ))
    have ht1 : (m : ℝ) ≤ t := by
      dsimp only [t]
      have : 0 ≤ (u - plHerbrand c (m : ℝ)) / ((c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ)) :=
        div_nonneg (sub_nonneg.mpr hm_le) hslope_pos.le
      linarith
    have ht2 : t ≤ (m : ℝ) + 1 := by
      have hstep := plHerbrand_on_Icc c m (t := (m : ℝ) + 1) (by linarith) le_rfl
      have h1 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [← h1] at hm_gt
      have hdiff : u - plHerbrand c (m : ℝ) < (c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ) := by linarith
      have hdiv_lt : (u - plHerbrand c (m : ℝ)) / ((c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ)) < 1 :=
        (div_lt_one hslope_pos).mpr hdiff
      dsimp only [t]
      linarith
    refine ⟨t, by linarith [Nat.cast_nonneg (α := ℝ) m], ?_⟩
    rw [plHerbrand_on_Icc c m ht1 ht2]
    dsimp only [t]
    have hne : (c (m + 1 : ℤ) : ℝ) / (c 0 : ℝ) ≠ 0 := hslope_pos.ne'
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hne, add_sub_cancel]

private lemma plHerbrand_comp {cE cM cH : ℤ → ℕ}
    (_hcE : ∀ i, 0 < cE i) (hcM : ∀ i, 0 < cM i) (hcH : ∀ i, 0 < cH i)
    (h0 : cE 0 = cM 0 * cH 0)
    (hslope : ∀ (m k : ℕ) (t : ℝ),
      (m : ℝ) < t → t < (m : ℝ) + 1 →
      (k : ℝ) < plHerbrand cH t → plHerbrand cH t < (k : ℝ) + 1 →
      cE (m + 1 : ℤ) = cM (k + 1 : ℤ) * cH (m + 1 : ℤ)) :
    ∀ t : ℝ, plHerbrand cE t = plHerbrand cM (plHerbrand cH t) := by
  have hinterval : ∀ (m : ℕ) (d : ℕ) {t₁ t₂ : ℝ},
      (m : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ (m : ℝ) + 1 →
      ⌊plHerbrand cH t₂⌋₊ - ⌊plHerbrand cH t₁⌋₊ ≤ d →
      plHerbrand cE t₂ - plHerbrand cE t₁ =
        plHerbrand cM (plHerbrand cH t₂) - plHerbrand cM (plHerbrand cH t₁) := by
    intro m d
    induction d with
    | zero =>
        intro t₁ t₂ hm1 h12 hm2 hd
        rcases eq_or_lt_of_le h12 with rfl | h12lt
        · simp
        · set k := ⌊plHerbrand cH t₁⌋₊
          have hH1_nn : 0 ≤ plHerbrand cH t₁ := by
            have := (plHerbrand_strictMono hcH).monotone (le_trans (Nat.cast_nonneg m) hm1)
            rwa [plHerbrand_of_nonpos cH le_rfl] at this
          have hH1_ge : (k : ℝ) ≤ plHerbrand cH t₁ := Nat.floor_le hH1_nn
          have hH1_lt2 : plHerbrand cH t₁ < plHerbrand cH t₂ :=
            plHerbrand_strictMono hcH h12lt
          have hfl_eq : ⌊plHerbrand cH t₂⌋₊ = k := by
            have hle : k ≤ ⌊plHerbrand cH t₂⌋₊ := Nat.floor_mono hH1_lt2.le
            omega
          have hH2_lt : plHerbrand cH t₂ < (k : ℝ) + 1 := by
            rw [← hfl_eq]
            exact Nat.lt_floor_add_one _
          let tmid : ℝ := (t₁ + t₂) / 2
          have htmid1 : (m : ℝ) < tmid := by dsimp only [tmid]; linarith
          have htmid2 : tmid < (m : ℝ) + 1 := by dsimp only [tmid]; linarith
          have hHmid1 : (k : ℝ) < plHerbrand cH tmid :=
            lt_of_le_of_lt hH1_ge (plHerbrand_strictMono hcH (by dsimp only [tmid]; linarith))
          have hHmid2 : plHerbrand cH tmid < (k : ℝ) + 1 :=
            lt_trans (plHerbrand_strictMono hcH (by dsimp only [tmid]; linarith)) hH2_lt
          have hcard := hslope m k tmid htmid1 htmid2 hHmid1 hHmid2
          rw [plHerbrand_sub_of_Icc cE m hm1 h12 hm2,
            plHerbrand_sub_of_Icc cM k hH1_ge hH1_lt2.le hH2_lt.le,
            plHerbrand_sub_of_Icc cH m hm1 h12 hm2]
          have h0R : (cE 0 : ℝ) = (cM 0 : ℝ) * (cH 0 : ℝ) := by exact_mod_cast h0
          have hcR : (cE (m + 1 : ℤ) : ℝ) = (cM (k + 1 : ℤ) : ℝ) * (cH (m + 1 : ℤ) : ℝ) := by
            exact_mod_cast hcard
          have hcM0 : (cM 0 : ℝ) ≠ 0 := by exact_mod_cast (hcM 0).ne'
          have hcH0 : (cH 0 : ℝ) ≠ 0 := by exact_mod_cast (hcH 0).ne'
          rw [h0R, hcR]
          field_simp [hcM0, hcH0]
    | succ d ih =>
        intro t₁ t₂ hm1 h12 hm2 hd
        rcases eq_or_lt_of_le h12 with rfl | h12lt
        · simp
        · set k₁ := ⌊plHerbrand cH t₁⌋₊
          have hH1_nn : 0 ≤ plHerbrand cH t₁ := by
            have := (plHerbrand_strictMono hcH).monotone (le_trans (Nat.cast_nonneg m) hm1)
            rwa [plHerbrand_of_nonpos cH le_rfl] at this
          have hH1_ge : (k₁ : ℝ) ≤ plHerbrand cH t₁ := Nat.floor_le hH1_nn
          have hH1_lt : plHerbrand cH t₁ < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hH1_lt2 : plHerbrand cH t₁ < plHerbrand cH t₂ :=
            plHerbrand_strictMono hcH h12lt
          by_cases hle : plHerbrand cH t₂ ≤ (k₁ : ℝ) + 1
          · let tmid : ℝ := (t₁ + t₂) / 2
            have htmid1 : (m : ℝ) < tmid := by dsimp only [tmid]; linarith
            have htmid2 : tmid < (m : ℝ) + 1 := by dsimp only [tmid]; linarith
            have hHmid1 : (k₁ : ℝ) < plHerbrand cH tmid :=
              lt_of_le_of_lt hH1_ge (plHerbrand_strictMono hcH (by dsimp only [tmid]; linarith))
            have hHmid2 : plHerbrand cH tmid < (k₁ : ℝ) + 1 :=
              lt_of_lt_of_le (plHerbrand_strictMono hcH (by dsimp only [tmid]; linarith)) hle
            have hcard := hslope m k₁ tmid htmid1 htmid2 hHmid1 hHmid2
            rw [plHerbrand_sub_of_Icc cE m hm1 h12 hm2,
              plHerbrand_sub_of_Icc cM k₁ hH1_ge hH1_lt2.le hle,
              plHerbrand_sub_of_Icc cH m hm1 h12 hm2]
            have h0R : (cE 0 : ℝ) = (cM 0 : ℝ) * (cH 0 : ℝ) := by exact_mod_cast h0
            have hcR : (cE (m + 1 : ℤ) : ℝ) = (cM (k₁ + 1 : ℤ) : ℝ) * (cH (m + 1 : ℤ) : ℝ) := by
              exact_mod_cast hcard
            have hcM0 : (cM 0 : ℝ) ≠ 0 := by exact_mod_cast (hcM 0).ne'
            have hcH0 : (cH 0 : ℝ) ≠ 0 := by exact_mod_cast (hcH 0).ne'
            rw [h0R, hcR]
            field_simp [hcM0, hcH0]
          · push Not at hle
            set sH : ℝ := (cH (m + 1 : ℤ) : ℝ) / (cH 0 : ℝ)
            have hsH_pos : 0 < sH := by
              have h1 : (0 : ℝ) < cH (m + 1 : ℤ) := by exact_mod_cast hcH _
              have h2 : (0 : ℝ) < cH 0 := by exact_mod_cast hcH 0
              exact div_pos h1 h2
            let t_cut : ℝ := t₁ + ((k₁ : ℝ) + 1 - plHerbrand cH t₁) / sH
            have ht1_lt : t₁ < t_cut := by
              dsimp only [t_cut]
              have : 0 < ((k₁ : ℝ) + 1 - plHerbrand cH t₁) / sH :=
                div_pos (sub_pos.mpr hH1_lt) hsH_pos
              linarith
            have ht_cut_lt : t_cut < t₂ := by
              have hsub := plHerbrand_sub_of_Icc cH m hm1 h12 hm2
              have hgt : (k₁ : ℝ) + 1 - plHerbrand cH t₁ < (t₂ - t₁) * sH := by
                dsimp only [sH]; linarith
              have hdiv : ((k₁ : ℝ) + 1 - plHerbrand cH t₁) / sH < t₂ - t₁ :=
                (div_lt_iff₀ hsH_pos).mpr hgt
              dsimp only [t_cut]; linarith
            have hH_cut : plHerbrand cH t_cut = (k₁ : ℝ) + 1 := by
              have hsub := plHerbrand_sub_of_Icc cH m hm1 ht1_lt.le (le_trans ht_cut_lt.le hm2)
              dsimp only [t_cut, sH] at hsub ⊢
              have hsH_ne : (cH (m + 1 : ℤ) : ℝ) / (cH 0 : ℝ) ≠ 0 := hsH_pos.ne'
              have h1 : (t₁ + ((k₁ : ℝ) + 1 - plHerbrand cH t₁) /
                  ((cH (m + 1 : ℤ) : ℝ) / (cH 0 : ℝ)) - t₁) *
                  ((cH (m + 1 : ℤ) : ℝ) / (cH 0 : ℝ)) = (k₁ : ℝ) + 1 - plHerbrand cH t₁ := by
                rw [add_sub_cancel_left, div_mul_cancel₀ _ hsH_ne]
              linarith
            have hpart1 : plHerbrand cE t_cut - plHerbrand cE t₁ =
                plHerbrand cM (plHerbrand cH t_cut) - plHerbrand cM (plHerbrand cH t₁) := by
              let tmid : ℝ := (t₁ + t_cut) / 2
              have htmid1 : (m : ℝ) < tmid := by dsimp only [tmid]; linarith
              have htmid2 : tmid < (m : ℝ) + 1 := by dsimp only [tmid]; linarith
              have hHmid1 : (k₁ : ℝ) < plHerbrand cH tmid :=
                lt_of_le_of_lt hH1_ge (plHerbrand_strictMono hcH (by dsimp only [tmid]; linarith))
              have hHmid2 : plHerbrand cH tmid < (k₁ : ℝ) + 1 := by
                rw [← hH_cut]
                exact plHerbrand_strictMono hcH (by dsimp only [tmid]; linarith)
              have hcard := hslope m k₁ tmid htmid1 htmid2 hHmid1 hHmid2
              rw [plHerbrand_sub_of_Icc cE m hm1 ht1_lt.le (le_trans ht_cut_lt.le hm2),
                plHerbrand_sub_of_Icc cM k₁ hH1_ge (by linarith) (by linarith),
                plHerbrand_sub_of_Icc cH m hm1 ht1_lt.le (le_trans ht_cut_lt.le hm2)]
              have h0R : (cE 0 : ℝ) = (cM 0 : ℝ) * (cH 0 : ℝ) := by exact_mod_cast h0
              have hcR : (cE (m + 1 : ℤ) : ℝ) = (cM (k₁ + 1 : ℤ) : ℝ) * (cH (m + 1 : ℤ) : ℝ) := by
                exact_mod_cast hcard
              have hcM0 : (cM 0 : ℝ) ≠ 0 := by exact_mod_cast (hcM 0).ne'
              have hcH0 : (cH 0 : ℝ) ≠ 0 := by exact_mod_cast (hcH 0).ne'
              rw [h0R, hcR]
              field_simp [hcM0, hcH0]
            have hfl_cut : ⌊plHerbrand cH t_cut⌋₊ = k₁ + 1 := by
              rw [hH_cut]
              have : (k₁ : ℝ) + 1 = ((k₁ + 1 : ℕ) : ℝ) := by push_cast; rfl
              rw [this, Nat.floor_natCast]
            have hpart2 : plHerbrand cE t₂ - plHerbrand cE t_cut =
                plHerbrand cM (plHerbrand cH t₂) - plHerbrand cM (plHerbrand cH t_cut) :=
              ih (le_trans hm1 ht1_lt.le) ht_cut_lt.le hm2 (by omega)
            linarith
  have hnat : ∀ m : ℕ, plHerbrand cE (m : ℝ) = plHerbrand cM (plHerbrand cH (m : ℝ)) := by
    intro m
    induction m with
    | zero =>
        simp [plHerbrand]
    | succ m ih =>
        have hstep := hinterval m (⌊plHerbrand cH ((m : ℝ) + 1)⌋₊ - ⌊plHerbrand cH (m : ℝ)⌋₊)
          le_rfl (by linarith : (m : ℝ) ≤ (m : ℝ) + 1) le_rfl le_rfl
        have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
        rw [hm1]
        linarith
  intro t
  by_cases ht : t ≤ 0
  · rw [plHerbrand_of_nonpos cE ht, plHerbrand_of_nonpos cH ht, plHerbrand_of_nonpos cM ht]
  · push Not at ht
    set m := ⌊t⌋₊
    have hm1 : (m : ℝ) ≤ t := Nat.floor_le ht.le
    have hm2 : t ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one t).le
    have hstep := hinterval m (⌊plHerbrand cH t⌋₊ - ⌊plHerbrand cH (m : ℝ)⌋₊)
      le_rfl hm1 hm2 le_rfl
    have hbase := hnat m
    linarith

private lemma toNat_min_eq_sum_ite (n : ℕ) (a : ℕ∞) :
    (min (n : ℕ∞) a).toNat =
      ∑ k ∈ Finset.range n, if ((k + 1 : ℕ) : ℕ∞) ≤ a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      cases a with
      | top =>
          simp
      | coe m =>
          have hmin1 : (min ((n + 1 : ℕ) : ℕ∞) (m : ℕ∞)).toNat = min (n + 1) m := by
            rcases le_total (n + 1) m with h | h
            · rw [min_eq_left (Nat.cast_le.mpr h), ENat.toNat_natCast, min_eq_left h]
            · rw [min_eq_right (Nat.cast_le.mpr h), ENat.toNat_natCast, min_eq_right h]
          have hmin0 : (min (n : ℕ∞) (m : ℕ∞)).toNat = min n m := by
            rcases le_total n m with h | h
            · rw [min_eq_left (Nat.cast_le.mpr h), ENat.toNat_natCast, min_eq_left h]
            · rw [min_eq_right (Nat.cast_le.mpr h), ENat.toNat_natCast, min_eq_right h]
          rw [hmin1, hmin0]
          simp only [Nat.cast_le]
          split_ifs <;> omega

section HerbrandProof

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (E : Type v) [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (M : IntermediateField K E) [Normal K M]

private def lowerRel (i : ℤ) : Set M.fixingSubgroup :=
  { h | (h : E ≃ₐ[K] E) ∈ lowerGroup K E i }

omit [Normal K M] in
private lemma lowerRel_card_pos (i : ℤ) : 0 < Nat.card (lowerRel K E M i) := by
  have : Nonempty (lowerRel K E M i) := ⟨⟨1, lowerGroup_one K E i⟩⟩
  exact Nat.card_pos

private lemma lower_herbrand (v : ℝ) (hv : -1 ≤ v) (τ : M ≃ₐ[K] M) :
    τ ∈ lowerGroup K M ⌈plHerbrand (fun i => Nat.card (lowerRel K E M i)) v⌉ ↔
      ∃ σ ∈ lowerGroup K E ⌈v⌉, σ.restrictNormal M = τ := by
  let cH : ℤ → ℕ := fun i => Nat.card (lowerRel K E M i)
  have hcH_pos : ∀ i, 0 < cH i := fun i => lowerRel_card_pos K E M i
  have hcH0 : cH 0 = ramIdxRel K E M := card_inertia_rel_eq_ramIdxRel K E M
  have hφ_ge : -1 ≤ plHerbrand cH v := by
    have := (plHerbrand_strictMono hcH_pos).monotone hv
    rwa [plHerbrand_of_nonpos cH (by norm_num : (-1 : ℝ) ≤ 0)] at this
  by_cases hτ : τ = 1
  · subst hτ
    constructor
    · intro _
      exact ⟨1, lowerGroup_one K E ⌈v⌉, map_one (AlgEquiv.restrictNormalHom M)⟩
    · intro _
      exact lowerGroup_one K M _
  · let : Fintype M.fixingSubgroup := Fintype.ofFinite _
    obtain ⟨σ₀, hσ₀⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := M) (E := E) τ
    have hcoset_ne : (Finset.univ : Finset M.fixingSubgroup).Nonempty := Finset.univ_nonempty
    obtain ⟨hmax, _, hhmax⟩ := Finset.exists_max_image (Finset.univ : Finset M.fixingSubgroup)
      (fun h => ramIdx K E (σ₀ * h.1)) hcoset_ne
    let σ : E ≃ₐ[K] E := σ₀ * hmax.1
    have hσ_res : σ.restrictNormal M = τ := by
      change (AlgEquiv.restrictNormalHom M) (σ₀ * hmax.1) = τ
      rw [map_mul]
      have hh1 : (AlgEquiv.restrictNormalHom M) hmax.1 = 1 := by
        ext x
        exact (AlgEquiv.restrictNormal_commutes hmax.1 M x).trans (hmax.2 x)
      rw [hh1, mul_one]
      exact hσ₀
    have hσ_max : ∀ h : M.fixingSubgroup, ramIdx K E (σ * h.1) ≤ ramIdx K E σ := by
      intro h
      have h1 : σ * h.1 = σ₀ * (hmax * h).1 := by simp [σ, mul_assoc]
      rw [h1]
      exact hhmax (hmax * h) (Finset.mem_univ _)
    have hσ_ne1 : σ ≠ 1 := by
      intro h1
      have hres1 : (1 : E ≃ₐ[K] E).restrictNormal M = 1 := map_one (AlgEquiv.restrictNormalHom M)
      rw [h1, hres1] at hσ_res
      exact hτ hσ_res.symm
    have hσ_fin : ramIdx K E σ ≠ ⊤ := fun htop =>
      hσ_ne1 ((ramIdx_eq_top_iff K E σ).mp htop)
    set j : ℕ := (ramIdx K E σ).toNat
    have hσ_val : ramIdx K E σ = (j : ℕ∞) := (ENat.natCast_toNat hσ_fin).symm
    have hτ_fin : ramIdx K M τ ≠ ⊤ := fun htop =>
      hτ ((ramIdx_eq_top_iff K M τ).mp htop)
    set iM : ℕ := (ramIdx K M τ).toNat
    have hτ_val : ramIdx K M τ = (iM : ℕ∞) := (ENat.natCast_toNat hτ_fin).symm
    have hlemma3 : ∀ h : M.fixingSubgroup,
        ramIdx K E (σ * h.1) = min (j : ℕ∞) (ramIdx K E h.1) := by
      intro h
      rw [← hσ_val]
      by_cases hne : ramIdx K E σ ≠ ramIdx K E h.1
      · exact ramIdx_mul_eq_min_of_ne K E hne
      · push Not at hne
        rw [hne, min_self]
        refine le_antisymm ?_ ?_
        · rw [← hne]; exact hσ_max h
        · have := ramIdx_mul_ge K E σ h.1
          rwa [hne, min_self] at this
    have hserre := serre_prop3 K E M τ σ hσ_res
    dsimp only at hserre
    have hlemma4 : (iM : ℝ) - 1 = plHerbrand cH ((j : ℝ) - 1) := by
      rw [hτ_val] at hserre
      have hsum_eq : ∑ h : M.fixingSubgroup, ramIdx K E (σ * h.1) =
          ∑ h : M.fixingSubgroup, min (j : ℕ∞) (ramIdx K E h.1) :=
        Finset.sum_congr rfl fun h _ => hlemma3 h
      rw [hsum_eq] at hserre
      cases hj : j with
      | zero =>
          rw [hj] at hserre
          simp only [Nat.cast_zero, zero_sub] at hserre ⊢
          have hzero : ∑ h : M.fixingSubgroup, min (0 : ℕ∞) (ramIdx K E h.1) = 0 := by simp
          rw [hzero] at hserre
          have hiM0 : iM = 0 := by
            have h1 : ramIdxRel K E M * iM = 0 := by exact_mod_cast hserre
            rcases mul_eq_zero.mp h1 with h | h
            · exact False.elim ((ramIdxRel_pos K E M).ne' h)
            · exact h
          rw [hiM0, Nat.cast_zero, zero_sub, plHerbrand_of_nonpos cH (by norm_num)]
      | succ s =>
          rw [hj] at hserre
          have hsum_nat : ramIdxRel K E M * iM =
              ∑ k ∈ Finset.range (s + 1), cH (k : ℤ) := by
            have h1 : (ramIdxRel K E M * iM : ℕ) =
                (∑ h : M.fixingSubgroup, min ((s + 1 : ℕ) : ℕ∞) (ramIdx K E h.1)).toNat := by
              have hcast : ((ramIdxRel K E M * iM : ℕ) : ℕ∞) =
                  ∑ h : M.fixingSubgroup, min ((s + 1 : ℕ) : ℕ∞) (ramIdx K E h.1) := by
                push_cast; exact hserre
              rw [← hcast, ENat.toNat_natCast]
            rw [h1]
            have htoNat_sum : (∑ h : M.fixingSubgroup, min ((s + 1 : ℕ) : ℕ∞) (ramIdx K E h.1)).toNat =
                ∑ h : M.fixingSubgroup, (min ((s + 1 : ℕ) : ℕ∞) (ramIdx K E h.1)).toNat := by
              have hfin_all : ∀ h ∈ (Finset.univ : Finset M.fixingSubgroup),
                  min ((s + 1 : ℕ) : ℕ∞) (ramIdx K E h.1) ≠ ⊤ := fun h _ =>
                ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_left _ _)
              exact ENat.toNat_sum hfin_all
            rw [htoNat_sum]
            simp_rw [toNat_min_eq_sum_ite]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hcard_k : cH (k : ℤ) =
                ∑ h : M.fixingSubgroup, if ((k + 1 : ℕ) : ℕ∞) ≤ ramIdx K E h.1 then 1 else 0 := by
              classical
              dsimp only [cH, lowerRel]
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
                mem_lowerGroup_iff_ramIdx]
              have htoNat : ((k : ℤ) + 1).toNat = k + 1 := by omega
              rw [htoNat]
            exact hcard_k.symm
          rw [Finset.sum_range_succ'] at hsum_nat
          have hsum_R : (ramIdxRel K E M : ℝ) * (iM : ℝ) =
              (∑ k ∈ Finset.range s, (cH (k + 1 : ℤ) : ℝ)) + (cH 0 : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hsum_nat
            simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul] using this
          have hcH0_pos : (0 : ℝ) < (cH 0 : ℝ) := by exact_mod_cast hcH_pos 0
          have heq_s : ((s + 1 : ℕ) : ℝ) - 1 = (s : ℝ) := by push_cast; ring
          rw [← hcH0] at hsum_R
          rw [heq_s, plHerbrand_natCast]
          have hne0 : (cH 0 : ℝ) ≠ 0 := hcH0_pos.ne'
          field_simp [hne0]
          linarith
    have hlhs : τ ∈ lowerGroup K M ⌈plHerbrand cH v⌉ ↔ plHerbrand cH v ≤ (iM : ℝ) - 1 := by
      rw [mem_lowerGroup_iff_ramIdx, hτ_val, Nat.cast_le]
      have hnn : 0 ≤ ⌈plHerbrand cH v⌉ + 1 := by
        have : (-1 : ℤ) ≤ ⌈plHerbrand cH v⌉ := Int.le_ceil_iff.mpr (by push_cast; linarith)
        omega
      constructor
      · intro hle
        have h1 : ⌈plHerbrand cH v⌉ + 1 ≤ (iM : ℤ) := by omega
        have h2 : ⌈plHerbrand cH v⌉ ≤ (iM : ℤ) - 1 := by omega
        have h3 : plHerbrand cH v ≤ ((iM : ℤ) - 1 : ℤ) := Int.ceil_le.mp h2
        simpa using h3
      · intro hle
        have h1 : ⌈plHerbrand cH v⌉ ≤ (iM : ℤ) - 1 :=
          Int.ceil_le.mpr (by simpa using hle)
        omega
    have hrhs : (∃ σ' ∈ lowerGroup K E ⌈v⌉, σ'.restrictNormal M = τ) ↔ v ≤ (j : ℝ) - 1 := by
      have hσ_iff : σ ∈ lowerGroup K E ⌈v⌉ ↔ v ≤ (j : ℝ) - 1 := by
        rw [mem_lowerGroup_iff_ramIdx, hσ_val, Nat.cast_le]
        have hnn : 0 ≤ ⌈v⌉ + 1 := by
          have : (-1 : ℤ) ≤ ⌈v⌉ := Int.le_ceil_iff.mpr (by push_cast; linarith)
          omega
        constructor
        · intro hle
          have h1 : ⌈v⌉ ≤ (j : ℤ) - 1 := by omega
          simpa using Int.ceil_le.mp h1
        · intro hle
          have h1 : ⌈v⌉ ≤ (j : ℤ) - 1 := Int.ceil_le.mpr (by simpa using hle)
          omega
      rw [← hσ_iff]
      constructor
      · rintro ⟨σ', hσ'_mem, hσ'_res⟩
        have hinv_mem : σ⁻¹ * σ' ∈ M.fixingSubgroup := by
          rw [IntermediateField.mem_fixingSubgroup_iff]
          intro x hx
          have h1 : σ' x = (τ ⟨x, hx⟩ : E) := by
            rw [← hσ'_res]; exact (AlgEquiv.restrictNormal_commutes σ' M ⟨x, hx⟩).symm
          have h2 : σ x = (τ ⟨x, hx⟩ : E) := by
            rw [← hσ_res]; exact (AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩).symm
          change σ⁻¹ (σ' x) = x
          rw [h1, ← h2]
          exact σ.symm_apply_apply x
        have hle := hσ_max ⟨σ⁻¹ * σ', hinv_mem⟩
        have hmul_eq : σ * (σ⁻¹ * σ') = σ' := by simp
        rw [hmul_eq] at hle
        rw [mem_lowerGroup_iff_ramIdx] at hσ'_mem ⊢
        exact le_trans hσ'_mem hle
      · intro hσ_mem
        exact ⟨σ, hσ_mem, hσ_res⟩
    rw [hlhs, hrhs, hlemma4]
    exact (plHerbrand_strictMono hcH_pos).le_iff_le

private lemma card_lowerGroup_rel_mul (v : ℝ) (hv : -1 ≤ v) :
    Nat.card (lowerGroup K E ⌈v⌉) =
      Nat.card (lowerGroup K M ⌈plHerbrand (fun i => Nat.card (lowerRel K E M i)) v⌉) *
        Nat.card (lowerRel K E M ⌈v⌉) := by
  let cH : ℤ → ℕ := fun i => Nat.card (lowerRel K E M i)
  let Gv := lowerSubgroup K E ⌈v⌉
  let Mv := lowerSubgroup K M ⌈plHerbrand cH v⌉
  let φ : Gv →* Mv :=
    { toFun := fun σ => ⟨σ.1.restrictNormal M, (lower_herbrand K E M v hv (σ.1.restrictNormal M)).mpr
        ⟨σ.1, σ.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one (AlgEquiv.restrictNormalHom M))
      map_mul' := fun _ _ => Subtype.ext (map_mul (AlgEquiv.restrictNormalHom M) _ _) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨τ, hτ⟩
    obtain ⟨σ, hσ, hres⟩ := (lower_herbrand K E M v hv τ).mp hτ
    exact ⟨⟨σ, hσ⟩, Subtype.ext hres⟩
  have hker_card : Nat.card φ.ker = Nat.card (lowerRel K E M ⌈v⌉) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨⟨σ, hσ⟩, hker⟩ => ⟨⟨σ, ?_⟩, hσ⟩
        invFun := fun ⟨⟨σ, hM⟩, hσ⟩ => ⟨⟨σ, hσ⟩, ?_⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    · rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have hres1 : σ.restrictNormal M = 1 := congrArg Subtype.val hker
      have hc := AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩
      rw [hres1] at hc
      exact hc.symm
    · apply Subtype.ext
      ext ⟨x, hx⟩
      have hc : ((σ.restrictNormal M) ⟨x, hx⟩ : E) = σ x :=
        AlgEquiv.restrictNormal_commutes σ M ⟨x, hx⟩
      have hfx : σ x = x := hM ⟨x, hx⟩
      rw [hfx] at hc
      exact hc
  have hquot_card : Nat.card (Gv ⧸ φ.ker) = Nat.card Mv :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rw [hquot_card, hker_card] at hlag
  exact hlag

private lemma herbrand_trans (t : ℝ) :
    herbrand K E t =
      herbrand K M (plHerbrand (fun i => Nat.card (lowerRel K E M i)) t) := by
  let cE : ℤ → ℕ := fun i => Nat.card (lowerGroup K E i)
  let cM : ℤ → ℕ := fun i => Nat.card (lowerGroup K M i)
  let cH : ℤ → ℕ := fun i => Nat.card (lowerRel K E M i)
  have h0 : cE 0 = cM 0 * cH 0 := by
    have hcard := card_lowerGroup_rel_mul K E M 0 (by norm_num)
    have h0' : plHerbrand cH 0 = 0 := plHerbrand_of_nonpos cH le_rfl
    dsimp only [cH] at h0'
    rw [h0', Int.ceil_zero] at hcard
    exact hcard
  have hslope : ∀ (m k : ℕ) (s : ℝ),
      (m : ℝ) < s → s < (m : ℝ) + 1 →
      (k : ℝ) < plHerbrand cH s → plHerbrand cH s < (k : ℝ) + 1 →
      cE (m + 1 : ℤ) = cM (k + 1 : ℤ) * cH (m + 1 : ℤ) := by
    intro m k s hs1 hs2 hH1 hH2
    have hcs : ⌈s⌉ = (m + 1 : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      exact ⟨by linarith, hs2.le⟩
    have hcHs : ⌈plHerbrand cH s⌉ = (k + 1 : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      exact ⟨by linarith, hH2.le⟩
    have hcard := card_lowerGroup_rel_mul K E M s (by linarith [Nat.cast_nonneg (α := ℝ) m])
    rw [hcs, hcHs] at hcard
    exact hcard
  exact plHerbrand_comp (fun i => lowerGroup_card_pos K E i)
    (fun i => lowerGroup_card_pos K M i) (fun i => lowerRel_card_pos K E M i) h0 hslope t

end HerbrandProof

private lemma part2_herbrand :
    ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] (E : Type v) [Field E] [Algebra K E]
      [FiniteDimensional K E] [IsGalois K E]
      (M : IntermediateField K E) [Normal K M] (r : ℝ),
      -1 ≤ r →
        (∀ σ : E ≃ₐ[K] E, σ ∈ finiteUpperGroup K E r →
          σ.restrictNormal M ∈ finiteUpperGroup K M r) ∧
        (∀ τ : M ≃ₐ[K] M, τ ∈ finiteUpperGroup K M r →
          ∃ σ : E ≃ₐ[K] E, σ ∈ finiteUpperGroup K E r ∧ σ.restrictNormal M = τ) := by
  intro K _ _ _ _ E _ _ _ _ M _ r hr
  let cH : ℤ → ℕ := fun i => Nat.card (lowerRel K E M i)
  have hcH_pos : ∀ i, 0 < cH i := fun i => lowerRel_card_pos K E M i
  constructor
  · rintro σ ⟨t, ht, herbt, hσ⟩
    refine ⟨plHerbrand cH t, ?_, ?_, ?_⟩
    · have := (plHerbrand_strictMono hcH_pos).monotone ht
      rwa [plHerbrand_of_nonpos cH (by norm_num : (-1 : ℝ) ≤ 0)] at this
    · rw [← herbrand_trans K E M t]
      exact herbt
    · exact (lower_herbrand K E M t ht (σ.restrictNormal M)).mpr ⟨σ, hσ, rfl⟩
  · rintro τ ⟨w, hw, herbw, hτ⟩
    obtain ⟨t, ht, htw⟩ := plHerbrand_exists_eq hcH_pos w hw
    have hτ' : τ ∈ lowerGroup K M ⌈plHerbrand cH t⌉ := htw.symm ▸ hτ
    obtain ⟨σ, hσ, hres⟩ := (lower_herbrand K E M t ht τ).mp hτ'
    refine ⟨σ, ⟨t, ht, ?_, hσ⟩, hres⟩
    rw [herbrand_trans K E M t, htw]
    exact herbw

end HerbrandTheorem

/-!
## Section 6. Validity of the inverse-limit construction for infinite abelian towers (Part 3)
-/

section InverseLimit

private lemma finiteUpperGroup_antitone
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (E : Type v) [Field E] [Algebra K E]
    [FiniteDimensional K E] [Algebra.IsSeparable K E]
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) :
    finiteUpperGroup K E b ⊆ finiteUpperGroup K E a := by
  rintro σ ⟨tb, htb, herbb, hσb⟩
  let cE : ℤ → ℕ := fun i => Nat.card (lowerGroup K E i)
  have hcE : ∀ i, 0 < cE i := fun i => lowerGroup_card_pos K E i
  obtain ⟨ta, hta, herba⟩ := plHerbrand_exists_eq hcE a ha
  have htab : ta ≤ tb := by
    by_contra hlt
    push Not at hlt
    have hlt' : plHerbrand cE tb < plHerbrand cE ta := plHerbrand_strictMono hcE hlt
    change herbrand K E tb < herbrand K E ta at hlt'
    change herbrand K E ta = a at herba
    linarith
  have hceil : ⌈ta⌉ ≤ ⌈tb⌉ := Int.ceil_mono htab
  exact ⟨ta, hta, herba, lowerGroup_antitone K E hceil hσb⟩

private lemma mem_finiteUpperGroup_congr
    {K : Type u} [Field K] [ValuativeRel K]
    {E₁ E₂ : Type v} [Field E₁] [Field E₂] [Algebra K E₁] [Algebra K E₂]
    (e : E₁ ≃ₐ[K] E₂) (σ : E₁ ≃ₐ[K] E₁) (r : ℝ) :
    σ ∈ finiteUpperGroup K E₁ r ↔
      (e.symm.trans (σ.trans e)) ∈ finiteUpperGroup K E₂ r := by
  let eInt : Integers K E₁ ≃+* Integers K E₂ :=
    { toFun := fun x => ⟨e (x : E₁), IsIntegral.map e.toAlgHom x.2⟩
      invFun := fun y => ⟨e.symm (y : E₂), IsIntegral.map e.symm.toAlgHom y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply (x : E₁))
      right_inv := fun y => Subtype.ext (e.apply_symm_apply (y : E₂))
      map_mul' := fun x y => Subtype.ext (map_mul e (x : E₁) (y : E₁))
      map_add' := fun x y => Subtype.ext (map_add e (x : E₁) (y : E₁)) }
  have heInt_jac : ∀ (n : ℕ) (y : Integers K E₁),
      y ∈ ((⊥ : Ideal (Integers K E₁)).jacobson) ^ n ↔
        eInt y ∈ ((⊥ : Ideal (Integers K E₂)).jacobson) ^ n := by
    intro n y
    have hmap_jac : Ideal.map eInt.toRingHom ((⊥ : Ideal (Integers K E₁)).jacobson) =
        (⊥ : Ideal (Integers K E₂)).jacobson := by
      rw [Ideal.map_jacobson_of_bijective eInt.bijective, Ideal.map_bot]
    have hmap_pow : Ideal.map eInt.toRingHom (((⊥ : Ideal (Integers K E₁)).jacobson) ^ n) =
        ((⊥ : Ideal (Integers K E₂)).jacobson) ^ n := by
      rw [Ideal.map_pow, hmap_jac]
    rw [← hmap_pow, Ideal.mem_map_iff_of_surjective eInt.toRingHom eInt.surjective]
    exact ⟨fun hy => ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ => by rwa [eInt.injective hzy] at hz⟩
  have hlower_iff : ∀ (i : ℤ) (α : E₁ ≃ₐ[K] E₁),
      α ∈ lowerGroup K E₁ i ↔ (e.symm.trans (α.trans e)) ∈ lowerGroup K E₂ i := by
    intro i α
    constructor
    · intro hα x₂
      obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := hα (eInt.symm x₂)
      refine ⟨eInt y₁, (heInt_jac _ y₁).mp hy₁_mem, ?_⟩
      change e (y₁ : E₁) = e (α (e.symm (x₂ : E₂))) - (x₂ : E₂)
      rw [hy₁_eq, map_sub]
      change e (α (e.symm (x₂ : E₂))) - e (e.symm (x₂ : E₂)) = _
      rw [e.apply_symm_apply]
    · intro hα x₁
      obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := hα (eInt x₁)
      refine ⟨eInt.symm y₂, (heInt_jac _ (eInt.symm y₂)).mpr (by simpa using hy₂_mem), ?_⟩
      change e.symm (y₂ : E₂) = α (x₁ : E₁) - (x₁ : E₁)
      have h1 : (y₂ : E₂) = e (α (x₁ : E₁)) - e (x₁ : E₁) := by
        simpa [eInt] using hy₂_eq
      rw [h1, map_sub, e.symm_apply_apply, e.symm_apply_apply]
  have hcard_eq : ∀ i : ℤ, Nat.card (lowerGroup K E₁ i) = Nat.card (lowerGroup K E₂ i) := by
    intro i
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨α, hα⟩ => ⟨e.symm.trans (α.trans e), (hlower_iff i α).mp hα⟩
        invFun := fun ⟨β, hβ⟩ => ⟨e.trans (β.trans e.symm), (hlower_iff i _).mpr ?_⟩
        left_inv := fun ⟨α, _⟩ => by ext x; simp
        right_inv := fun ⟨β, _⟩ => by ext x; simp }
    have hconj : e.symm.trans ((e.trans (β.trans e.symm)).trans e) = β := by ext x; simp
    rwa [hconj]
  have hherb_eq : ∀ t : ℝ, herbrand K E₁ t = herbrand K E₂ t := by
    intro t
    simp only [herbrand, hcard_eq]
  constructor
  · rintro ⟨t, ht, herbt, hσ⟩
    exact ⟨t, ht, (hherb_eq t).symm.trans herbt, (hlower_iff ⌈t⌉ σ).mp hσ⟩
  · rintro ⟨t, ht, herbt, hσ⟩
    exact ⟨t, ht, (hherb_eq t).trans herbt, (hlower_iff ⌈t⌉ σ).mpr hσ⟩

private lemma part3_inverse_limit :
    ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] (L : Type v) [Field L] [Algebra K L]
      (F : ℕ → IntermediateField K L) [∀ n, FiniteDimensional K (F n)]
      [∀ n, IsAbelianGalois K (F n)] (hF : Monotone F),
      (∀ x : L, ∃ n, x ∈ F n) → ¬ FiniteDimensional K L →
      (IsGalois K L ∧ ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ) ∧
      (∀ r : ℝ, -1 ≤ r →
        (∀ ⦃n m : ℕ⦄ (h : n ≤ m),
          (∀ σ : (F m) ≃ₐ[K] (F m), σ ∈ finiteUpperGroup K (F m) r →
            ∃ τ : (F n) ≃ₐ[K] (F n), τ ∈ finiteUpperGroup K (F n) r ∧
              ∀ x : F n, ((σ ⟨x.1, hF h x.2⟩ : F m) : L) = ((τ x : F n) : L)) ∧
          (∀ τ : (F n) ≃ₐ[K] (F n), τ ∈ finiteUpperGroup K (F n) r →
            ∃ σ : (F m) ≃ₐ[K] (F m), σ ∈ finiteUpperGroup K (F m) r ∧
              ∀ x : F n, ((σ ⟨x.1, hF h x.2⟩ : F m) : L) = ((τ x : F n) : L))) ∧
        Function.Bijective (towerRestrictMap F hF r) ∧
        (∀ n (τ : (F n) ≃ₐ[K] (F n)), τ ∈ finiteUpperGroup K (F n) r →
          ∃ σ ∈ towerUpperGroup F r, σ.restrictNormal (F n) = τ)) := by
  intro K _ _ _ _ L _ _ F _ _ hF hUnion _
  have hGalL : IsGalois K L := by
    have : Algebra.IsAlgebraic K L := by
      constructor
      intro x
      obtain ⟨n, hx⟩ := hUnion x
      exact ((Algebra.IsIntegral.isIntegral (R := K) (⟨x, hx⟩ : F n)).map (F n).val).isAlgebraic
    have : Algebra.IsSeparable K L := by
      constructor
      intro x
      obtain ⟨n, hx⟩ := hUnion x
      have hsep_n : IsSeparable K (⟨x, hx⟩ : F n) := Algebra.IsSeparable.isSeparable K _
      have hmin : minpoly K x = minpoly K (⟨x, hx⟩ : F n) := by
        simpa using minpoly.algHom_eq (F n).val (F n).val.injective ⟨x, hx⟩
      rw [IsSeparable, hmin]
      exact hsep_n
    have : Normal K L := by
      refine ⟨fun x => ?_⟩
      obtain ⟨n, hx⟩ := hUnion x
      have hmin : minpoly K x = minpoly K (⟨x, hx⟩ : F n) := by
        simpa using minpoly.algHom_eq (F n).val (F n).val.injective ⟨x, hx⟩
      rw [hmin]
      have hsp : ((minpoly K (⟨x, hx⟩ : F n)).map (algebraMap K (F n))).Splits :=
        Normal.splits (inferInstance : Normal K (F n)) (⟨x, hx⟩ : F n)
      have hcomp : (F n).val.toRingHom.comp (algebraMap K (F n)) = algebraMap K L :=
        RingHom.ext fun c => (F n).val.commutes c
      rw [← hcomp, ← Polynomial.map_map]
      exact hsp.map (F n).val.toRingHom
    exact ⟨⟩
  have hAbL : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ := by
    intro σ τ
    ext x
    obtain ⟨n, hx⟩ := hUnion x
    have hcomm : σ.restrictNormal (F n) * τ.restrictNormal (F n) =
        τ.restrictNormal (F n) * σ.restrictNormal (F n) :=
      (inferInstance : IsMulCommutative ((F n) ≃ₐ[K] (F n))).is_comm.comm
        (σ.restrictNormal (F n)) (τ.restrictNormal (F n))
    have h1 : (σ * τ) x = (((σ * τ).restrictNormal (F n) ⟨x, hx⟩ : F n) : L) :=
      (AlgEquiv.restrictNormal_commutes (σ * τ) (F n) ⟨x, hx⟩).symm
    have h2 : (τ * σ) x = (((τ * σ).restrictNormal (F n) ⟨x, hx⟩ : F n) : L) :=
      (AlgEquiv.restrictNormal_commutes (τ * σ) (F n) ⟨x, hx⟩).symm
    rw [h1, h2]
    have hmul1 : (σ * τ).restrictNormal (F n) = σ.restrictNormal (F n) * τ.restrictNormal (F n) :=
      map_mul (AlgEquiv.restrictNormalHom (F n)) σ τ
    have hmul2 : (τ * σ).restrictNormal (F n) = τ.restrictNormal (F n) * σ.restrictNormal (F n) :=
      map_mul (AlgEquiv.restrictNormalHom (F n)) τ σ
    rw [hmul1, hmul2, hcomm]
  refine ⟨⟨hGalL, hAbL⟩, fun r hr => ?_⟩
  have htrans : ∀ ⦃n m : ℕ⦄ (h : n ≤ m),
      (∀ σ : (F m) ≃ₐ[K] (F m), σ ∈ finiteUpperGroup K (F m) r →
        ∃ τ : (F n) ≃ₐ[K] (F n), τ ∈ finiteUpperGroup K (F n) r ∧
          ∀ x : F n, ((σ ⟨x.1, hF h x.2⟩ : F m) : L) = ((τ x : F n) : L)) ∧
      (∀ τ : (F n) ≃ₐ[K] (F n), τ ∈ finiteUpperGroup K (F n) r →
        ∃ σ : (F m) ≃ₐ[K] (F m), σ ∈ finiteUpperGroup K (F m) r ∧
          ∀ x : F n, ((σ ⟨x.1, hF h x.2⟩ : F m) : L) = ((τ x : F n) : L)) := by
    intro n m h
    let incl : F n →ₐ[K] F m := IntermediateField.inclusion (hF h)
    let M : IntermediateField K (F m) := incl.fieldRange
    let e : F n ≃ₐ[K] M := AlgEquiv.ofInjectiveField incl
    have he_val : ∀ x : F n, (((e x : M) : F m) : L) = (x : L) := fun _ => rfl
    have : Normal K M := Normal.of_algEquiv e
    obtain ⟨hcompat, hsurj⟩ := part2_herbrand K (F m) M r hr
    constructor
    · intro σ hσ
      have hresM : σ.restrictNormal M ∈ finiteUpperGroup K M r := hcompat σ hσ
      let τ : (F n) ≃ₐ[K] (F n) := e.trans ((σ.restrictNormal M).trans e.symm)
      have hτ_mem : τ ∈ finiteUpperGroup K (F n) r := by
        rw [mem_finiteUpperGroup_congr e τ r]
        have hconj : e.symm.trans (τ.trans e) = σ.restrictNormal M := by ext z; simp [τ]
        rwa [hconj]
      refine ⟨τ, hτ_mem, fun x => ?_⟩
      have hc := AlgEquiv.restrictNormal_commutes σ M (e x)
      have h1 : (((σ.restrictNormal M) (e x) : M) : F m) = σ ⟨x.1, hF h x.2⟩ := hc
      have h2 : (((τ x : F n) : L)) = (((e (τ x) : M) : F m) : L) := (he_val (τ x)).symm
      rw [h2]
      have h3 : e (τ x) = (σ.restrictNormal M) (e x) := by simp [τ]
      rw [h3, h1]
    · intro τ hτ
      let τM : M ≃ₐ[K] M := e.symm.trans (τ.trans e)
      have hτM_mem : τM ∈ finiteUpperGroup K M r := (mem_finiteUpperGroup_congr e τ r).mp hτ
      obtain ⟨σ, hσ_mem, hσ_res⟩ := hsurj τM hτM_mem
      refine ⟨σ, hσ_mem, fun x => ?_⟩
      have hc := AlgEquiv.restrictNormal_commutes σ M (e x)
      rw [hσ_res] at hc
      have h1 : σ ⟨x.1, hF h x.2⟩ = ((τM (e x) : M) : F m) := hc.symm
      have h2 : τM (e x) = e (τ x) := by simp [τM]
      rw [h1, h2]
      exact he_val (τ x)
  have hbij : Function.Bijective (towerRestrictMap F hF r) := by
    constructor
    · intro σ₁ σ₂ hEq
      apply Subtype.ext
      ext x
      obtain ⟨n, hx⟩ := hUnion x
      have hn : σ₁.1.restrictNormal (F n) = σ₂.1.restrictNormal (F n) :=
        congrFun (congrArg Subtype.val hEq) n
      have h1 := AlgEquiv.restrictNormal_commutes σ₁.1 (F n) ⟨x, hx⟩
      have h2 := AlgEquiv.restrictNormal_commutes σ₂.1 (F n) ⟨x, hx⟩
      rw [hn] at h1
      exact h1.symm.trans h2
    · rintro ⟨f, hf_mem, hf_compat⟩
      let gFun : L → L := fun x => ((f (hUnion x).choose ⟨x, (hUnion x).choose_spec⟩ : F _) : L)
      have hg_stage : ∀ n (x : F n), gFun (x : L) = ((f n x : F n) : L) := by
        intro n x
        dsimp only [gFun]
        set m := (hUnion (x : L)).choose
        have hm : (x : L) ∈ F m := (hUnion (x : L)).choose_spec
        set k := max n m
        have h1 := hf_compat (le_max_left n m) x
        have h2 := hf_compat (le_max_right n m) ⟨x.1, hm⟩
        exact h2.symm.trans h1
      let gInv : L → L := fun x => (((f (hUnion x).choose).symm ⟨x, (hUnion x).choose_spec⟩ : F _) : L)
      have hginv_stage : ∀ n (x : F n), gInv (x : L) = (((f n).symm x : F n) : L) := by
        intro n x
        have hcompat_inv : ∀ ⦃a b : ℕ⦄ (hab : a ≤ b) (y : F a),
            (((f b).symm ⟨y.1, hF hab y.2⟩ : F b) : L) = (((f a).symm y : F a) : L) := by
          intro a b hab y
          have hfwd := hf_compat hab ((f a).symm y)
          simp only [AlgEquiv.apply_symm_apply] at hfwd
          have hEq_b : (f b) ⟨((f a).symm y : L), hF hab ((f a).symm y).2⟩ = ⟨y.1, hF hab y.2⟩ :=
            Subtype.ext hfwd
          have hinv := congrArg (f b).symm hEq_b
          rw [AlgEquiv.symm_apply_apply] at hinv
          exact congrArg Subtype.val hinv.symm
        dsimp only [gInv]
        set m := (hUnion (x : L)).choose
        have hm : (x : L) ∈ F m := (hUnion (x : L)).choose_spec
        have h1 := hcompat_inv (le_max_left n m) x
        have h2 := hcompat_inv (le_max_right n m) ⟨x.1, hm⟩
        exact h2.symm.trans h1
      let σ : L ≃ₐ[K] L :=
        { toFun := gFun
          invFun := gInv
          left_inv := fun x => by
            obtain ⟨n, hx⟩ := hUnion x
            rw [hg_stage n ⟨x, hx⟩, hginv_stage n (f n ⟨x, hx⟩), AlgEquiv.symm_apply_apply]
          right_inv := fun x => by
            obtain ⟨n, hx⟩ := hUnion x
            rw [hginv_stage n ⟨x, hx⟩, hg_stage n ((f n).symm ⟨x, hx⟩), AlgEquiv.apply_symm_apply]
          map_mul' := fun x y => by
            obtain ⟨nx, hnx⟩ := hUnion x
            obtain ⟨ny, hny⟩ := hUnion y
            set k := max nx ny
            have hxk : x ∈ F k := hF (le_max_left nx ny) hnx
            have hyk : y ∈ F k := hF (le_max_right nx ny) hny
            rw [hg_stage k ⟨x * y, mul_mem hxk hyk⟩, hg_stage k ⟨x, hxk⟩, hg_stage k ⟨y, hyk⟩]
            change ((f k (⟨x, hxk⟩ * ⟨y, hyk⟩) : F k) : L) = _
            rw [map_mul]
            rfl
          map_add' := fun x y => by
            obtain ⟨nx, hnx⟩ := hUnion x
            obtain ⟨ny, hny⟩ := hUnion y
            set k := max nx ny
            have hxk : x ∈ F k := hF (le_max_left nx ny) hnx
            have hyk : y ∈ F k := hF (le_max_right nx ny) hny
            rw [hg_stage k ⟨x + y, add_mem hxk hyk⟩, hg_stage k ⟨x, hxk⟩, hg_stage k ⟨y, hyk⟩]
            change ((f k (⟨x, hxk⟩ + ⟨y, hyk⟩) : F k) : L) = _
            rw [map_add]
            rfl
          commutes' := fun c => by
            have hc0 : algebraMap K L c ∈ F 0 := IntermediateField.algebraMap_mem (F 0) c
            rw [hg_stage 0 ⟨algebraMap K L c, hc0⟩]
            change ((f 0 (algebraMap K (F 0) c) : F 0) : L) = _
            rw [(f 0).commutes c]
            rfl }
      have hσ_res : ∀ n, σ.restrictNormal (F n) = f n := by
        intro n
        ext x
        have hc := AlgEquiv.restrictNormal_commutes σ (F n) x
        have h1 : σ (x : L) = ((f n x : F n) : L) := hg_stage n x
        exact hc.trans h1
      have hσ_mem : σ ∈ towerUpperGroup F r := fun n => by
        rw [hσ_res n]
        exact hf_mem n
      refine ⟨⟨σ, hσ_mem⟩, Subtype.ext ?_⟩
      funext n
      exact hσ_res n
  have hproj_surj : ∀ n (τ : (F n) ≃ₐ[K] (F n)), τ ∈ finiteUpperGroup K (F n) r →
      ∃ σ ∈ towerUpperGroup F r, σ.restrictNormal (F n) = τ := by
    intro n τ hτ
    let step : ∀ d : ℕ, { α : (F (n + d)) ≃ₐ[K] (F (n + d)) //
        α ∈ finiteUpperGroup K (F (n + d)) r } :=
      Nat.rec ⟨τ, hτ⟩ fun d prev =>
        let hex := (htrans (Nat.le_succ (n + d))).2 prev.1 prev.2
        ⟨hex.choose, hex.choose_spec.1⟩
    have hstep_compat : ∀ d (x : F (n + d)),
        (((step (d + 1)).1 ⟨x.1, hF (Nat.le_succ (n + d)) x.2⟩ : F (n + (d + 1))) : L) =
          (((step d).1 x : F (n + d)) : L) := by
      intro d x
      exact ((htrans (Nat.le_succ (n + d))).2 (step d).1 (step d).2).choose_spec.2 x
    have hstep_le : ∀ {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (x : F (n + d₁)),
        (((step d₂).1 ⟨x.1, hF (Nat.add_le_add_left hd n) x.2⟩ : F (n + d₂)) : L) =
          (((step d₁).1 x : F (n + d₁)) : L) := by
      intro d₁ d₂ hd
      induction hd with
      | refl => intro x; rfl
      | @step d hd ih =>
          intro x
          have h1 := hstep_compat d ⟨x.1, hF (Nat.add_le_add_left hd n) x.2⟩
          exact h1.trans (ih x)
    let castEq : ∀ {a b : ℕ}, a = b → ((F a) ≃ₐ[K] (F a)) → ((F b) ≃ₐ[K] (F b)) :=
      fun h α => h ▸ α
    have hcast_mem : ∀ {a b : ℕ} (h : a = b) {α : (F a) ≃ₐ[K] (F a)},
        α ∈ finiteUpperGroup K (F a) r → castEq h α ∈ finiteUpperGroup K (F b) r := by
      intro a b h α hα; subst h; exact hα
    have hcast_apply : ∀ {a b : ℕ} (h : a = b) (α : (F a) ≃ₐ[K] (F a)) (x : F b),
        ((castEq h α x : F b) : L) = ((α ⟨x.1, h ▸ x.2⟩ : F a) : L) := by
      intro a b h α x; subst h; rfl
    let f : ∀ k, (F k) ≃ₐ[K] (F k) := fun k =>
      if hk : k ≤ n then
        ((htrans hk).1 τ hτ).choose
      else
        castEq (Nat.add_sub_of_le (le_of_not_ge hk)) (step (k - n)).1
    have hf_mem : ∀ k, f k ∈ finiteUpperGroup K (F k) r := by
      intro k
      dsimp only [f]
      split_ifs with hk
      · exact ((htrans hk).1 τ hτ).choose_spec.1
      · exact hcast_mem _ (step (k - n)).2
    have hf_at_n : f n = τ := by
      have h1 : ∀ x : F n, ((f n x : F n) : L) = ((τ x : F n) : L) := by
        intro x
        dsimp only [f]
        rw [dif_pos le_rfl]
        exact (((htrans (le_rfl : n ≤ n)).1 τ hτ).choose_spec.2 x).symm
      ext x
      exact h1 x
    have hf_down : ∀ {k : ℕ} (hk : k ≤ n) (x : F k),
        ((τ ⟨x.1, hF hk x.2⟩ : F n) : L) = ((f k x : F k) : L) := by
      intro k hk x
      dsimp only [f]
      rw [dif_pos hk]
      exact ((htrans hk).1 τ hτ).choose_spec.2 x
    have hf_up : ∀ {k : ℕ} (hk : n ≤ k) (x : F n),
        ((f k ⟨x.1, hF hk x.2⟩ : F k) : L) = ((τ x : F n) : L) := by
      intro k hk x
      by_cases hkn : k ≤ n
      · have hEq : k = n := le_antisymm hkn hk
        subst hEq
        rw [hf_at_n]
      · dsimp only [f]
        rw [dif_neg hkn, hcast_apply]
        exact hstep_le (Nat.zero_le (k - n)) x
    have hf_compat : ∀ ⦃k₁ k₂ : ℕ⦄ (h : k₁ ≤ k₂) (x : F k₁),
        ((f k₂ ⟨x.1, hF h x.2⟩ : F k₂) : L) = ((f k₁ x : F k₁) : L) := by
      intro k₁ k₂ h x
      by_cases hk₂ : k₂ ≤ n
      · have hk₁ : k₁ ≤ n := le_trans h hk₂
        have h1 := hf_down hk₁ x
        have h2 := hf_down hk₂ ⟨x.1, hF h x.2⟩
        exact h2.symm.trans h1
      · by_cases hk₁ : k₁ ≤ n
        · have h1 := hf_down hk₁ x
          have h2 := hf_up (le_of_not_ge hk₂) ⟨x.1, hF hk₁ x.2⟩
          exact h2.trans h1
        · dsimp only [f]
          rw [dif_neg hk₂, dif_neg hk₁, hcast_apply, hcast_apply]
          exact hstep_le (Nat.sub_le_sub_right h n)
            ⟨x.1, (Nat.add_sub_of_le (le_of_not_ge hk₁)).symm ▸ x.2⟩
    obtain ⟨⟨σ, hσ_mem⟩, hσ_eq⟩ := hbij.2 ⟨f, hf_mem, hf_compat⟩
    refine ⟨σ, hσ_mem, ?_⟩
    have hn : σ.restrictNormal (F n) = f n := congrFun (congrArg Subtype.val hσ_eq) n
    exact hn.trans hf_at_n
  exact ⟨htrans, hbij, hproj_surj⟩

end InverseLimit

/-!
## Section 7. Exact jump characterization under finite Hasse-Arf (Part 4) and `OMA.solution`
-/

section JumpCharacterization

private lemma part4_jumps :
    ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] (L : Type v) [Field L] [Algebra K L]
      (F : ℕ → IntermediateField K L) [∀ n, FiniteDimensional K (F n)]
      [∀ n, IsAbelianGalois K (F n)],
      Monotone F → (∀ x : L, ∃ n, x ∈ F n) → ¬ FiniteDimensional K L →
      FiniteHasseArf.{u, v} K →
      ∀ r : ℝ, -1 ≤ r →
        (IsUpperJump (towerUpperGroup F) r ↔
          ∃ n, IsUpperJump (finiteUpperGroup K (F n)) r) := by
  intro K _ _ _ _ L _ _ F _ _ hF hUnion hInf hHA r hr
  constructor
  · intro hJump
    obtain ⟨k, rfl⟩ := part1_parent K L F hF hUnion hInf hHA r hr hJump
    obtain ⟨σ, hσr, hnot⟩ := hJump
    have hk_ge : (-1 : ℤ) ≤ k := by exact_mod_cast hr
    have hnot_k1 : σ ∉ towerUpperGroup F ((k : ℝ) + 1) := hnot ((k : ℝ) + 1) (by linarith)
    unfold towerUpperGroup at hnot_k1
    simp only [Set.mem_ofPred_eq, not_forall] at hnot_k1
    obtain ⟨n, hn⟩ := hnot_k1
    refine ⟨n, σ.restrictNormal (F n), hσr n, fun b hb hmem => hn ?_⟩
    by_cases hble : b ≤ (k : ℝ) + 1
    · have heq := hHA (F n) k b ((k : ℝ) + 1) hk_ge ⟨hb, hble⟩ ⟨by linarith, le_rfl⟩
      rwa [← heq]
    · push Not at hble
      exact finiteUpperGroup_antitone K (F n) (by linarith) hble.le hmem
  · rintro ⟨n, τ, hτr, hτnot⟩
    have hproj := (part3_inverse_limit K L F hF hUnion hInf).2 r hr
    obtain ⟨σ, hσr, hσ_res⟩ := hproj.2.2 n τ hτr
    refine ⟨σ, hσr, fun b hb hσb => hτnot b hb ?_⟩
    rw [← hσ_res]
    exact hσb n

end JumpCharacterization

end OMA.S_mo_507155_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_507155_c2.main :=
  ⟨OMA.S_mo_507155_c2_Proof.part1_parent,
   OMA.S_mo_507155_c2_Proof.part2_herbrand,
   OMA.S_mo_507155_c2_Proof.part3_inverse_limit,
   OMA.S_mo_507155_c2_Proof.part4_jumps⟩
