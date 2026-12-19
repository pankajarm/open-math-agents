import OMAStatements.S_mo_359636
import Mathlib

namespace OMA.W3009.M359636

open AlgebraicGeometry CategoryTheory OMA.S_mo_359636

noncomputable abbrev T : Series := HahnSeries.single (-1 : ℤ) (1 : ℂ)

noncomputable def dh : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Series := MvPolynomial.aeval ![1, T]

lemma T_pow (k : ℕ) : T ^ k = HahnSeries.single (-(k : ℤ)) (1 : ℂ) := by
  rw [T, HahnSeries.single_pow]
  simp

lemma alg_eq (c : ℂ) : algebraMap ℂ Series c = HahnSeries.single 0 c := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

lemma dh_monomial (m : Fin 2 →₀ ℕ) (c : ℂ) :
    dh (MvPolynomial.monomial m c) = HahnSeries.single (-(m 1 : ℤ)) c := by
  rw [dh, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, T_pow,
    alg_eq, HahnSeries.single_mul_single]
  simp

lemma dh_coeff (p : MvPolynomial (Fin 2) ℂ) (i : ℤ) :
    (dh p).coeff i = ∑ m ∈ p.support, if i = -(m 1 : ℤ) then MvPolynomial.coeff m p else 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [dh_monomial, HahnSeries.coeff_single]
  apply Finset.sum_congr rfl
  intro m _
  congr

lemma dh_coeff_pos (p : MvPolynomial (Fin 2) ℂ) (i : ℤ) (hi : 0 < i) : (dh p).coeff i = 0 := by
  rw [dh_coeff]
  apply Finset.sum_eq_zero
  intro m _
  rw [if_neg]
  omega

lemma deg_two (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

lemma homog_deg {p : MvPolynomial (Fin 2) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ p.support) : m 0 + m 1 = n := by
  rw [← deg_two]
  by_contra h
  exact (MvPolynomial.mem_support_iff.mp hm) (hp.coeff_eq_zero h)

lemma ext_two {m m' : Fin 2 →₀ ℕ} (h0 : m 0 = m' 0) (h1 : m 1 = m' 1) : m = m' := by
  ext j
  fin_cases j
  · exact h0
  · exact h1

lemma dh_coeff_homog {p : MvPolynomial (Fin 2) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) :
    (dh p).coeff (-(m 1 : ℤ)) = MvPolynomial.coeff m p := by
  rw [dh_coeff]
  by_cases hms : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b hb hbm
      rw [if_neg]
      intro h
      apply hbm
      have hb' := homog_deg hp hb
      apply ext_two <;> omega
    · intro h; exact absurd hms h
  · rw [MvPolynomial.notMem_support_iff.mp hms]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro h
    apply hms
    have hb' := homog_deg hp hb
    have : b = m := by apply ext_two <;> omega
    rw [← this]; exact hb

lemma homog_eq_zero {p : MvPolynomial (Fin 2) ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    (h : dh p = 0) : p = 0 := by
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hms : m ∈ p.support
  · have := dh_coeff_homog hp m (homog_deg hp hms)
    rw [h] at this
    rw [← this]
    rfl
  · exact MvPolynomial.notMem_support_iff.mp hms

lemma dh_polebound {p : MvPolynomial (Fin 2) ℂ} {n : ℕ} (hp : p.IsHomogeneous n) :
    PoleBound n (dh p) := by
  intro i hi
  rw [dh_coeff]
  apply Finset.sum_eq_zero
  intro m hm
  have := homog_deg hp hm
  rw [if_neg]
  omega

noncomputable def mon (n k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (n - k) + Finsupp.single 1 k

lemma mon0 (n k : ℕ) : mon n k 0 = n - k := by simp [mon]
lemma mon1 (n k : ℕ) : mon n k 1 = k := by simp [mon]

noncomputable def homOf (n : ℕ) (f : Series) : MvPolynomial (Fin 2) ℂ :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.monomial (mon n k) (f.coeff (-(k : ℤ)))

lemma homOf_homog (n : ℕ) (f : Series) : (homOf n f).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro k hk
  apply MvPolynomial.isHomogeneous_monomial
  rw [deg_two, mon0, mon1]
  have := Finset.mem_range.mp hk
  omega

lemma dh_homOf (n : ℕ) (f : Series) (hA : ∀ i : ℤ, 0 < i → f.coeff i = 0) (hP : PoleBound n f) :
    dh (homOf n f) = f := by
  rw [homOf, map_sum]
  simp only [dh_monomial, mon1]
  ext i
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_single]
  by_cases h1 : 0 < i
  · rw [hA i h1]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    omega
  · by_cases h2 : i < -(n : ℤ)
    · rw [hP i h2]
      apply Finset.sum_eq_zero
      intro k hk
      have := Finset.mem_range.mp hk
      rw [if_neg]
      omega
    · rw [Finset.sum_eq_single (-i).toNat]
      · rw [if_pos (by omega)]
        congr 1
        omega
      · intro k _ hk
        rw [if_neg]
        omega
      · intro hk
        exfalso
        apply hk
        rw [Finset.mem_range]
        omega

lemma T_eq : T = dh (MvPolynomial.X 1) := by
  rw [dh, MvPolynomial.aeval_X]
  rfl

lemma T_not_integral : ¬ IsIntegral ℂ T := by
  rintro ⟨p, hmon, hp⟩
  have h2 : (Polynomial.aeval T p).coeff (-(p.natDegree : ℤ)) = 1 := by
    rw [Polynomial.aeval_eq_sum_range, HahnSeries.coeff_sum]
    simp only [T_pow, Algebra.smul_def, alg_eq, HahnSeries.single_mul_single, HahnSeries.coeff_single]
    rw [Finset.sum_eq_single p.natDegree]
    · simp only [if_pos (show -(p.natDegree : ℤ) = 0 + -(p.natDegree : ℤ) by simp), mul_one]
      exact hmon
    · intro k _ hk
      rw [if_neg (by omega)]
    · intro h
      exact absurd (Finset.self_mem_range_succ _) h
  have h3 : Polynomial.aeval T p = 0 := hp
  rw [h3] at h2
  simp at h2

theorem disproofAux : ¬ (type_of% @OMA.S_mo_359636.main) := by
  intro H
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℂ)
  let A : Subalgebra ℂ Series := dh.range
  have hTA : T ∈ A := by rw [T_eq]; exact ⟨_, rfl⟩
  have hdhA : ∀ f ∈ A, ∀ i : ℤ, 0 < i → f.coeff i = 0 := by
    rintro f ⟨p, rfl⟩ i hi
    exact dh_coeff_pos p i hi
  have graded_inj : ∀ n, Set.InjOn dh (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n : Set _) := by
    intro n x hx y hy hxy
    have hx' : x.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n x).mp hx
    have hy' : y.IsHomogeneous n := (MvPolynomial.mem_homogeneousSubmodule n y).mp hy
    have := homog_eq_zero (hx'.sub hy') (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp this
  have graded_range : ∀ n, dh '' (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n : Set _) =
      {f | f ∈ A ∧ PoleBound n f} := by
    intro n
    ext f
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, rfl⟩, dh_polebound ((MvPolynomial.mem_homogeneousSubmodule n p).mp hp)⟩
    · rintro ⟨hf, hP⟩
      exact ⟨homOf n f, (MvPolynomial.mem_homogeneousSubmodule n _).mpr (homOf_homog n f),
        dh_homOf n f (hdhA f hf) hP⟩
  have constants : ∀ f ∈ A, PoleBound 0 f → ∃ c : ℂ, f = algebraMap ℂ Series c := by
    intro f hf hP
    refine ⟨f.coeff 0, ?_⟩
    rw [alg_eq]
    ext i
    rw [HahnSeries.coeff_single]
    by_cases h1 : 0 < i
    · rw [hdhA f hf i h1, if_neg (by omega)]
    · by_cases h2 : i < 0
      · rw [hP i (by simpa using h2), if_neg (by omega)]
      · have : i = 0 := by omega
        subst this
        simp
  have pole_orders : ∃ N : ℕ, ∀ n ≥ N, ∃ f ∈ A, PoleBound n f ∧ f.coeff (-(n : ℤ)) ≠ 0 := by
    refine ⟨0, fun n _ => ⟨T ^ n, A.pow_mem hTA n, ?_, ?_⟩⟩
    · intro i hi
      rw [T_pow, HahnSeries.coeff_single, if_neg (by omega)]
    · rw [T_pow, HahnSeries.coeff_single, if_pos rfl]
      exact one_ne_zero
  have hI : (⊤ : Ideal A) ≠ ⊥ := top_ne_bot
  obtain ⟨e, he⟩ := H (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) A dh graded_inj graded_range
    constants pole_orders ⊤ hI 1 one_ne_zero
  have : IsScalarTower ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0) (MvPolynomial (Fin 2) ℂ) := by
    refine IsScalarTower.of_algebraMap_eq (R := ℂ) (S := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0)
      (A := MvPolynomial (Fin 2) ℂ) (fun c => ?_)
    rfl
  have : Algebra.FiniteType (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0) (MvPolynomial (Fin 2) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  have h1 : UniversallyClosed (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) :=
    inferInstance
  have hsurj : Function.Surjective
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0)) := by
    rintro ⟨x, hx⟩
    refine ⟨MvPolynomial.coeff 0 x, ?_⟩
    apply Subtype.ext
    show (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) (MvPolynomial.coeff 0 x) = x
    rw [MvPolynomial.algebraMap_eq]
    have hx' : x.IsHomogeneous 0 := (MvPolynomial.mem_homogeneousSubmodule 0 x).mp hx
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hx'.totalDegree hx0)).symm
  have h2 : IsIntegralHom (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0)))) :=
    IsIntegralHom.SpecMap_iff.mpr (RingHom.isIntegral_of_surjective _ hsurj)
  have h2' : UniversallyClosed (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ 0)))) :=
    (IsIntegralHom.iff_universallyClosed_and_isAffineHom.mp h2).1
  have h3 : UniversallyClosed (curveMap (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) := by
    unfold curveMap
    infer_instance
  have h4 : UniversallyClosed (e.hom ≫ curveMap (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) :=
    inferInstance
  rw [he] at h4
  have h5 : IsIntegralHom (spectralMap A ⊤ 1) := by
    rw [IsIntegralHom.iff_universallyClosed_and_isAffineHom]
    refine ⟨h4, ?_⟩
    unfold spectralMap
    infer_instance
  have h6 := IsIntegralHom.SpecMap_iff.mp h5
  have hTs : T ∈ stabilizer A ⊤ 1 := by
    show ∀ w ∈ kricheverPoint A ⊤ 1, T * w ∈ kricheverPoint A ⊤ 1
    intro w hw
    obtain ⟨a, _, rfl⟩ := hw
    simp only [kricheverPoint, Set.mem_ofPred_eq]
    refine ⟨⟨T * a, A.mul_mem hTA a.2⟩, Submodule.mem_top, ?_⟩
    simp
  have h7 : IsIntegral ℂ (⟨T, hTs⟩ : stabilizer A ⊤ 1) := h6 _
  have h8 : IsIntegral ℂ T := by
    exact (isIntegral_algHom_iff (stabilizer A ⊤ 1).val Subtype.val_injective).mpr h7
  exact T_not_integral h8

end OMA.W3009.M359636

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359636.main) := OMA.W3009.M359636.disproofAux
