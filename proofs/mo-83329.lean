import OMAStatements.S_mo_83329
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic

namespace OMA.S_mo_83329

/-! ### Part 1: Semilinearity and Nakayama / base-change equivalence -/

private lemma hwFrobOp_add (p : ℕ) [Fact (Nat.Prime p)] {R : Type*} [CommRing R] [CharP R p]
    {g : ℕ} (A : Matrix (Fin g) (Fin g) R) (v w : Fin g → R) :
    hwFrobOp p A (v + w) = hwFrobOp p A v + hwFrobOp p A w := by
  unfold hwFrobOp
  have hpow : (fun j => (v + w) j ^ p) = (fun j => v j ^ p) + (fun j => w j ^ p) := by
    funext j
    exact add_pow_char (v j) (w j) p
  rw [hpow, Matrix.mulVec_add]

private lemma hwFrobOp_smul (p : ℕ) {R : Type*} [CommRing R]
    {g : ℕ} (A : Matrix (Fin g) (Fin g) R) (r : R) (v : Fin g → R) :
    hwFrobOp p A (r • v) = (r ^ p) • hwFrobOp p A v := by
  unfold hwFrobOp
  have hpow : (fun j => (r • v) j ^ p) = (r ^ p) • (fun j => v j ^ p) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hpow, Matrix.mulVec_smul]

private lemma hwLinearMap_bijective_iff_isUnit_det {R : Type*} [CommRing R] {g : ℕ}
    (A : Matrix (Fin g) (Fin g) R) :
    Function.Bijective (hwLinearMap A) ↔ IsUnit A.det := by
  constructor
  · intro hbij
    let e : (Fin g → R) ≃ₗ[R] (Fin g → R) :=
      LinearEquiv.ofBijective (Matrix.toLin' A) hbij
    let B : Matrix (Fin g) (Fin g) R := LinearMap.toMatrix' e.symm.toLinearMap
    have hAB : A * B = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have h1 : Matrix.toLin' (A * B) v = A.mulVec (B.mulVec v) := by
        rw [Matrix.toLin'_mul, LinearMap.comp_apply]
        rfl
      have hB : B.mulVec v = e.symm v := by
        change Matrix.toLin' B v = e.symm v
        rw [Matrix.toLin'_toMatrix']
        rfl
      rw [h1, hB, Matrix.toLin'_one, LinearMap.id_apply]
      exact e.apply_symm_apply v
    have hdet : A.det * B.det = 1 := by
      rw [← Matrix.det_mul, hAB, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩
  · intro hu
    rw [Function.bijective_iff_has_inverse]
    refine ⟨hwLinearMap A⁻¹, ?_, ?_⟩
    · intro v
      simp only [hwLinearMap, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hu, Matrix.one_mulVec]
    · intro v
      simp only [hwLinearMap, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]

private lemma isUnit_det_iff_maximal {R : Type} [CommRing R] {g : ℕ}
    (A : Matrix (Fin g) (Fin g) R) :
    IsUnit A.det ↔
      ∀ (m : Ideal R) [m.IsMaximal],
        Function.Bijective (hwLinearMap (hwSpec (Ideal.Quotient.mk m) A)) := by
  constructor
  · intro hu m _
    rw [hwLinearMap_bijective_iff_isUnit_det]
    unfold hwSpec
    rw [show (A.map (Ideal.Quotient.mk m)).det = (Ideal.Quotient.mk m) A.det from
      ((Ideal.Quotient.mk m).map_det A).symm]
    exact hu.map (Ideal.Quotient.mk m)
  · intro hall
    by_contra hnu
    have hne : Ideal.span ({A.det} : Set R) ≠ ⊤ := by
      rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
      intro hdvd
      exact hnu (isUnit_of_dvd_one hdvd)
    rcases Ideal.exists_le_maximal _ hne with ⟨m, hm, hle⟩
    have : m.IsMaximal := hm
    have hbij := hall m
    rw [hwLinearMap_bijective_iff_isUnit_det] at hbij
    unfold hwSpec at hbij
    rw [show (A.map (Ideal.Quotient.mk m)).det = (Ideal.Quotient.mk m) A.det from
      ((Ideal.Quotient.mk m).map_det A).symm] at hbij
    have hmem : A.det ∈ m := hle (Ideal.subset_span (Set.mem_singleton A.det))
    have hzero : Ideal.Quotient.mk m A.det = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [hzero] at hbij
    have : Field (R ⧸ m) := Ideal.Quotient.field m
    exact not_isUnit_zero hbij

private lemma isUnit_det_iff_fields {R : Type} [CommRing R] {g : ℕ}
    (A : Matrix (Fin g) (Fin g) R) :
    IsUnit A.det ↔
      ∀ (κ : Type) [Field κ] (s : R →+* κ), IsFiberOrdinary A s := by
  constructor
  · intro hu κ _ s
    unfold IsFiberOrdinary
    rw [hwLinearMap_bijective_iff_isUnit_det]
    unfold hwSpec
    rw [show (A.map s).det = s A.det from (s.map_det A).symm]
    exact hu.map s
  · intro hall
    rw [isUnit_det_iff_maximal]
    intro m hm
    let _ : Field (R ⧸ m) := Ideal.Quotient.field m
    exact hall (R ⧸ m) (Ideal.Quotient.mk m)

/-! ### Part 2: Single-fiber characterization over a field of prime characteristic -/

private lemma part2 (p : ℕ) [Fact (Nat.Prime p)] (κ : Type) [Field κ] [CharP κ p]
    (g : ℕ) (A : Matrix (Fin g) (Fin g) κ) :
    (Function.Bijective (hwLinearMap A) ↔ A.det ≠ 0) ∧
    (Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwLinearMap A)) ∧
    (Function.Bijective (hwLinearMap A) → Function.Injective (hwFrobOp p A)) ∧
    ((∀ c : κ, ∃ d : κ, d ^ p = c) →
      (Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwFrobOp p A)) ∧
      (Function.Bijective (hwLinearMap A) ↔ Function.Bijective (hwFrobOp p A)) ∧
      (Function.Bijective (hwLinearMap A) ↔
        ∀ m : ℕ, Function.Bijective ((hwFrobOp p A)^[m]))) := by
  have h1 : Function.Bijective (hwLinearMap A) ↔ A.det ≠ 0 := by
    rw [hwLinearMap_bijective_iff_isUnit_det, isUnit_iff_ne_zero]
  have h2 : Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwLinearMap A) := by
    constructor
    · exact fun h => h.1
    · intro hinj
      have hsurj : Function.Surjective (Matrix.toLin' A) :=
        LinearMap.injective_iff_surjective.mp hinj
      exact ⟨hinj, hsurj⟩
  have hfrob_inj : Function.Injective (fun (v : Fin g → κ) (j : Fin g) => v j ^ p) := by
    intro v w hvw
    funext j
    have hj : v j ^ p = w j ^ p := congr_fun hvw j
    exact frobenius_inj κ p hj
  have h3 : Function.Bijective (hwLinearMap A) → Function.Injective (hwFrobOp p A) := by
    intro hbij
    exact hbij.1.comp hfrob_inj
  refine ⟨h1, h2, h3, fun hperf => ?_⟩
  have hfrob_surj : Function.Surjective (fun (v : Fin g → κ) (j : Fin g) => v j ^ p) := by
    intro w
    choose d hd using fun j => hperf (w j)
    exact ⟨d, funext hd⟩
  have hfrob_bij : Function.Bijective (fun (v : Fin g → κ) (j : Fin g) => v j ^ p) :=
    ⟨hfrob_inj, hfrob_surj⟩
  have hcomp : hwFrobOp p A = hwLinearMap A ∘ (fun (v : Fin g → κ) (j : Fin g) => v j ^ p) := rfl
  have h4a : Function.Bijective (hwLinearMap A) ↔ Function.Injective (hwFrobOp p A) := by
    constructor
    · exact h3
    · intro hinj
      rw [h2]
      intro v w hvw
      rcases hfrob_surj v with ⟨v', rfl⟩
      rcases hfrob_surj w with ⟨w', rfl⟩
      have heq : v' = w' := hinj hvw
      rw [heq]
  have h4b : Function.Bijective (hwLinearMap A) ↔ Function.Bijective (hwFrobOp p A) := by
    constructor
    · intro hbij
      rw [hcomp]
      exact hbij.comp hfrob_bij
    · intro hbij
      exact h4a.mpr hbij.1
  have h4c : Function.Bijective (hwLinearMap A) ↔
      ∀ m : ℕ, Function.Bijective ((hwFrobOp p A)^[m]) := by
    constructor
    · intro hbij m
      exact (h4b.mp hbij).iterate m
    · intro hall
      exact h4b.mpr (hall 1)
  exact ⟨h4a, h4b, h4c⟩

/-! ### Part 3: Degree `n = 0` contrast -/

private lemma part3 (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [CharP R p] :
    Function.Bijective (hwLinearMap (hwMat1 (1 : R))) ∧
    ∀ v : Fin 1 → R, hwFrobOp p (hwMat1 (1 : R)) v = fun i => (v i) ^ p := by
  constructor
  · rw [hwLinearMap_bijective_iff_isUnit_det]
    simp [hwMat1]
  · intro v
    funext i
    fin_cases i
    simp [hwFrobOp, hwMat1, Matrix.mulVec, dotProduct]

/-! ### Part 4: Characteristic-3 elliptic curve family -/

private lemma part4a (R : Type) [CommRing R] [CharP R 3] (a b c x y xinv : R)
    (hy : y ^ 2 = x ^ 3 + a * x ^ 2 + b * x + c) (hx : x * xinv = 1) :
    (y * xinv) ^ 3 = y + a * (y * xinv) + b * (y * xinv ^ 2) + c * (y * xinv ^ 3) := by
  calc
    (y * xinv) ^ 3 = y * y ^ 2 * xinv ^ 3 := by ring
    _ = y * (x ^ 3 + a * x ^ 2 + b * x + c) * xinv ^ 3 := by rw [hy]
    _ = y * (x * xinv) ^ 3 + a * (y * xinv) * (x * xinv) ^ 2 +
        b * (y * xinv ^ 2) * (x * xinv) + c * (y * xinv ^ 3) := by ring
    _ = y + a * (y * xinv) + b * (y * xinv ^ 2) + c * (y * xinv ^ 3) := by rw [hx]; ring

private lemma part4b :
    IsUnit (paramSmooth ^ 2 + 1) ∧
    (∃ s₀ : SmoothBaseF3 →+* ZMod 3,
      s₀ paramSmooth = 0 ∧ ¬ IsFiberOrdinary (hwMat1 paramSmooth) s₀) ∧
    (∃ s₁ : SmoothBaseF3 →+* ZMod 3,
      s₁ paramSmooth = 1 ∧ IsFiberOrdinary (hwMat1 paramSmooth) s₁) ∧
    ¬ Function.Bijective (hwLinearMap (hwMat1 paramSmooth)) ∧
    IsUnit (paramOrdinary ^ 2 + 1) ∧
    Function.Bijective (hwLinearMap (hwMat1 paramOrdinary)) := by
  have hsmooth_unit : IsUnit (paramSmooth ^ 2 + 1) := by
    have hmap : paramSmooth ^ 2 + 1 =
        algebraMap (Polynomial (ZMod 3)) SmoothBaseF3 (Polynomial.X ^ 2 + 1) := by
      simp [paramSmooth]
    rw [hmap]
    exact IsLocalization.Away.algebraMap_isUnit (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3))
  have hs₀ : ∃ s₀ : SmoothBaseF3 →+* ZMod 3,
      s₀ paramSmooth = 0 ∧ ¬ IsFiberOrdinary (hwMat1 paramSmooth) s₀ := by
    let ev0 : Polynomial (ZMod 3) →+* ZMod 3 := Polynomial.evalRingHom 0
    have hu0 : IsUnit (ev0 (Polynomial.X ^ 2 + 1)) := by
      simp [ev0]
    let s₀ : SmoothBaseF3 →+* ZMod 3 :=
      IsLocalization.Away.lift (x := (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3))) hu0
    have hs₀_param : s₀ paramSmooth = 0 := by
      dsimp only [s₀, paramSmooth]
      rw [IsLocalization.Away.lift_eq]
      simp [ev0]
    refine ⟨s₀, hs₀_param, ?_⟩
    unfold IsFiberOrdinary
    rw [hwLinearMap_bijective_iff_isUnit_det]
    unfold hwSpec
    rw [show ((hwMat1 paramSmooth).map s₀).det = s₀ (hwMat1 paramSmooth).det from
      (s₀.map_det (hwMat1 paramSmooth)).symm]
    have hdet : (hwMat1 paramSmooth).det = paramSmooth := by simp [hwMat1]
    rw [hdet, hs₀_param]
    exact not_isUnit_zero
  have hs₁ : ∃ s₁ : SmoothBaseF3 →+* ZMod 3,
      s₁ paramSmooth = 1 ∧ IsFiberOrdinary (hwMat1 paramSmooth) s₁ := by
    let ev1 : Polynomial (ZMod 3) →+* ZMod 3 := Polynomial.evalRingHom 1
    have hu1 : IsUnit (ev1 (Polynomial.X ^ 2 + 1)) := by
      have : ev1 (Polynomial.X ^ 2 + 1) = 2 := by simp [ev1]; norm_num
      rw [this]
      exact isUnit_iff_ne_zero.mpr (by decide)
    let s₁ : SmoothBaseF3 →+* ZMod 3 :=
      IsLocalization.Away.lift (x := (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3))) hu1
    have hs₁_param : s₁ paramSmooth = 1 := by
      dsimp only [s₁, paramSmooth]
      rw [IsLocalization.Away.lift_eq]
      simp [ev1]
    refine ⟨s₁, hs₁_param, ?_⟩
    unfold IsFiberOrdinary
    rw [hwLinearMap_bijective_iff_isUnit_det]
    unfold hwSpec
    rw [show ((hwMat1 paramSmooth).map s₁).det = s₁ (hwMat1 paramSmooth).det from
      (s₁.map_det (hwMat1 paramSmooth)).symm]
    have hdet : (hwMat1 paramSmooth).det = paramSmooth := by simp [hwMat1]
    rw [hdet, hs₁_param]
    exact isUnit_one
  have hnot_bij : ¬ Function.Bijective (hwLinearMap (hwMat1 paramSmooth)) := by
    intro hbij
    rcases hs₀ with ⟨s₀, _, hnord⟩
    have hu := (hwLinearMap_bijective_iff_isUnit_det _).mp hbij
    exact hnord ((isUnit_det_iff_fields _).mp hu (ZMod 3) s₀)
  have hord_prod : IsUnit (paramOrdinary * (paramOrdinary ^ 2 + 1)) := by
    have hmap : paramOrdinary * (paramOrdinary ^ 2 + 1) =
        algebraMap (Polynomial (ZMod 3)) OrdinaryBaseF3 (Polynomial.X * (Polynomial.X ^ 2 + 1)) := by
      simp [paramOrdinary]
    rw [hmap]
    exact IsLocalization.Away.algebraMap_isUnit
      (Polynomial.X * (Polynomial.X ^ 2 + 1) : Polynomial (ZMod 3))
  have hord_smooth : IsUnit (paramOrdinary ^ 2 + 1) :=
    isUnit_of_mul_isUnit_right hord_prod
  have hord_param : IsUnit paramOrdinary :=
    isUnit_of_mul_isUnit_left hord_prod
  have hord_bij : Function.Bijective (hwLinearMap (hwMat1 paramOrdinary)) := by
    rw [hwLinearMap_bijective_iff_isUnit_det]
    simpa [hwMat1] using hord_param
  exact ⟨hsmooth_unit, hs₀, hs₁, hnot_bij, hord_smooth, hord_bij⟩

end OMA.S_mo_83329

theorem OMA.solution : type_of% @OMA.S_mo_83329.main :=
  ⟨fun p _ _ _ _ _ A =>
    ⟨OMA.S_mo_83329.hwFrobOp_add p A,
     OMA.S_mo_83329.hwFrobOp_smul p A,
     OMA.S_mo_83329.hwLinearMap_bijective_iff_isUnit_det A,
     (OMA.S_mo_83329.hwLinearMap_bijective_iff_isUnit_det A).trans
       (OMA.S_mo_83329.isUnit_det_iff_maximal A),
     (OMA.S_mo_83329.hwLinearMap_bijective_iff_isUnit_det A).trans
       (OMA.S_mo_83329.isUnit_det_iff_fields A)⟩,
   fun p _ κ _ _ g A => OMA.S_mo_83329.part2 p κ g A,
   fun p _ R _ _ => OMA.S_mo_83329.part3 p R,
   fun R _ _ a b c x y xinv hy hx => OMA.S_mo_83329.part4a R a b c x y xinv hy hx,
   OMA.S_mo_83329.part4b⟩
