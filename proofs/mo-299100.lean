import OMAStatements.S_mo_299100
import Mathlib

namespace W91C
open scoped InnerProductSpace ComplexOrder
open Module Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

lemma inner_real_mul (μ : ℝ) (c : ℂ) : RCLike.re (inner ℂ ((μ : ℂ) * c) c) = μ * ‖c‖ ^ 2 := by
  rw [show ((μ : ℂ) * c) = (μ : ℂ) • c from rfl, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
  norm_cast
  simp only [RCLike.re_to_complex]
  rw [Complex.re_ofReal_mul]
  rfl

lemma re_inner_eig {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℂ E = n) (x : E) :
    RCLike.re (inner ℂ (T x) x) =
      ∑ j, hT.eigenvalues hn j * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply]
  exact inner_real_mul _ _

lemma norm_sq_eig {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℂ E = n) (x : E) :
    ‖x‖ ^ 2 = ∑ j, ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.norm_map, EuclideanSpace.norm_sq_eq]

lemma norm_T_sq_eig {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {n : ℕ} (hn : finrank ℂ E = n) (x : E) :
    ‖T x‖ ^ 2 = ∑ j, hT.eigenvalues hn j ^ 2 * ‖(hT.eigenvectorBasis hn).repr x j‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply, norm_mul, mul_pow]
  congr 1
  simp [sq_abs]

lemma exists_common {n : ℕ} (hn : finrank ℂ E = n) (e f : OrthonormalBasis (Fin n) ℂ E) (k : Fin n)
    (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q] (hpk : ¬ p k) (hqk : ¬ q k) :
    ∃ x : E, x ≠ 0 ∧ (∀ j, p j → e.repr x j = 0) ∧ (∀ j, q j → ¬ p j → f.repr x j = 0) := by
  let g : E →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun j =>
    if p j then (EuclideanSpace.projₗ j).comp e.repr.toLinearEquiv.toLinearMap
    else if q j then (EuclideanSpace.projₗ j).comp f.repr.toLinearEquiv.toLinearMap else 0
  have hns : ¬ Function.Surjective g := by
    intro hs
    obtain ⟨x, hx⟩ := hs (Pi.single k 1)
    have := congrFun hx k
    simp [g, hpk, hqk] at this
  have hni : ¬ Function.Injective g := by
    intro hi
    apply hns
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).1 hi
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y, g x = g y ∧ x ≠ y := by
    by_contra h
    push Not at h
    exact hni fun x y hxy => h x y hxy
  refine ⟨x - y, sub_ne_zero.2 hne, fun j hj => ?_, fun j hj hpj => ?_⟩
  · have := congrFun hxy j
    simp [g, hj] at this
    simp [this]
  · have := congrFun hxy j
    simp [g, hj, hpj] at this
    simp [this]

lemma augmented_herm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (d : Fin n → ℝ) :
    (OMA.S_mo_299100.augmented A d).IsHermitian := by
  unfold OMA.S_mo_299100.augmented
  refine hA.add ?_
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]
  congr 3
  funext l
  simp

lemma key {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) (hB : (OMA.S_mo_299100.augmented A d).IsHermitian)
    (i : Fin n) :
    OMA.S_mo_299100.orderedEigenvalues hA.isHermitian i +
        Finset.univ.inf' Finset.univ_nonempty d * OMA.S_mo_299100.orderedEigenvalues hA.isHermitian i ^ 2
      ≤ OMA.S_mo_299100.orderedEigenvalues hB i ∧
    OMA.S_mo_299100.orderedEigenvalues hB i ≤
      OMA.S_mo_299100.orderedEigenvalues hA.isHermitian i +
        Finset.univ.sup' Finset.univ_nonempty d * OMA.S_mo_299100.orderedEigenvalues hA.isHermitian i ^ 2 := by
  have hTA : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hTB : (Matrix.toEuclideanLin (OMA.S_mo_299100.augmented A d)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hn : finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  change hTA.eigenvalues hn i + _ * hTA.eigenvalues hn i ^ 2 ≤ hTB.eigenvalues hn i ∧
    hTB.eigenvalues hn i ≤ hTA.eigenvalues hn i + _ * hTA.eigenvalues hn i ^ 2
  set dMin := Finset.univ.inf' Finset.univ_nonempty d
  set dMax := Finset.univ.sup' Finset.univ_nonempty d
  have hdmin : ∀ l, dMin ≤ d l := fun l => Finset.inf'_le _ (Finset.mem_univ l)
  have hdmax : ∀ l, d l ≤ dMax := fun l => Finset.le_sup' _ (Finset.mem_univ l)
  have hdmin0 : 0 < dMin := (Finset.lt_inf'_iff _).2 (fun l _ => hd l)
  have hdmax0 : 0 < dMax := lt_of_lt_of_le hdmin0 (hdmin ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ |>.trans (hdmax _))
  have hsplit : ∀ x, (Matrix.toEuclideanLin (OMA.S_mo_299100.augmented A d)) x = (Matrix.toEuclideanLin A) x + (Matrix.toEuclideanLin A) (WithLp.toLp 2
      (Matrix.diagonal (fun l => (d l : ℂ)) *ᵥ ((Matrix.toEuclideanLin A) x).ofLp)) := by
    intro x
    ext l
    show ((A + A * Matrix.diagonal (fun i => (d i : ℂ)) * A) *ᵥ x.ofLp) l =
      (A *ᵥ x.ofLp) l + (A *ᵥ (Matrix.diagonal (fun l => (d l : ℂ)) *ᵥ (A *ᵥ x.ofLp))) l
    rw [Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rfl
  have hdiag : ∀ y : EuclideanSpace ℂ (Fin n),
      RCLike.re (inner ℂ (WithLp.toLp 2 (Matrix.diagonal (fun l => (d l : ℂ)) *ᵥ y.ofLp)) y) =
        ∑ l, d l * ‖y l‖ ^ 2 := by
    intro y
    rw [PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mulVec_diagonal]
    exact inner_real_mul _ _
  have hquad : ∀ x, RCLike.re (inner ℂ ((Matrix.toEuclideanLin (OMA.S_mo_299100.augmented A d)) x) x) =
      RCLike.re (inner ℂ ((Matrix.toEuclideanLin A) x) x) + ∑ l, d l * ‖((Matrix.toEuclideanLin A) x) l‖ ^ 2 := by
    intro x
    rw [hsplit, inner_add_left, map_add, hTA (WithLp.toLp 2 (Matrix.diagonal (fun l => (d l : ℂ)) *ᵥ ((Matrix.toEuclideanLin A) x).ofLp)) x, hdiag]
  have hsumlo : ∀ y : EuclideanSpace ℂ (Fin n), dMin * ‖y‖ ^ 2 ≤ ∑ l, d l * ‖y l‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hdmin l) (sq_nonneg _)
  have hsumhi : ∀ y : EuclideanSpace ℂ (Fin n), ∑ l, d l * ‖y l‖ ^ 2 ≤ dMax * ‖y‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hdmax l) (sq_nonneg _)
  have ha0 : ∀ j, 0 ≤ hTA.eigenvalues hn j := by
    intro j
    apply eigenvalue_nonneg_of_nonneg (hTA.hasEigenvalue_eigenvalues hn j)
    intro x
    have := hA.posSemidef.re_dotProduct_nonneg x.ofLp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact this
  have hanti := hTA.eigenvalues_antitone hn
  have hbnti := hTB.eigenvalues_antitone hn
  set a := hTA.eigenvalues hn
  set b := hTB.eigenvalues hn
  constructor
  · obtain ⟨x, hx0, hxA, hxB⟩ := exists_common hn (hTA.eigenvectorBasis hn) (hTB.eigenvectorBasis hn) i
      (fun j => i < j) (fun j => j < i) (lt_irrefl _) (lt_irrefl _)
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    have h1 : RCLike.re (inner ℂ ((Matrix.toEuclideanLin (OMA.S_mo_299100.augmented A d)) x) x) ≤ b i * ‖x‖ ^ 2 := by
      rw [re_inner_eig hTB hn, norm_sq_eig hTB hn, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < i
      · rw [hxB j hj (not_lt.2 hj.le)]; simp
      · exact mul_le_mul_of_nonneg_right (hbnti (not_lt.1 hj)) (sq_nonneg _)
    have h2 : a i * ‖x‖ ^ 2 ≤ RCLike.re (inner ℂ ((Matrix.toEuclideanLin A) x) x) := by
      rw [re_inner_eig hTA hn, norm_sq_eig hTA hn, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : i < j
      · rw [hxA j hj]; simp
      · exact mul_le_mul_of_nonneg_right (hanti (not_lt.1 hj)) (sq_nonneg _)
    have h3 : a i ^ 2 * ‖x‖ ^ 2 ≤ ‖(Matrix.toEuclideanLin A) x‖ ^ 2 := by
      rw [norm_T_sq_eig hTA hn, norm_sq_eig hTA hn, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : i < j
      · rw [hxA j hj]; simp
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha0 i) (hanti (not_lt.1 hj)) 2) (sq_nonneg _)
    have h4 := hquad x
    have h5 := hsumlo ((Matrix.toEuclideanLin A) x)
    have h6 : (a i + dMin * a i ^ 2) * ‖x‖ ^ 2 ≤ b i * ‖x‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hdmin0.le]
    exact le_of_mul_le_mul_right h6 hx2
  · obtain ⟨x, hx0, hxA, hxB⟩ := exists_common hn (hTA.eigenvectorBasis hn) (hTB.eigenvectorBasis hn) i
      (fun j => j < i) (fun j => i < j) (lt_irrefl _) (lt_irrefl _)
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    have h1 : b i * ‖x‖ ^ 2 ≤ RCLike.re (inner ℂ ((Matrix.toEuclideanLin (OMA.S_mo_299100.augmented A d)) x) x) := by
      rw [re_inner_eig hTB hn, norm_sq_eig hTB hn, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : i < j
      · rw [hxB j hj (not_lt.2 hj.le)]; simp
      · exact mul_le_mul_of_nonneg_right (hbnti (not_lt.1 hj)) (sq_nonneg _)
    have h2 : RCLike.re (inner ℂ ((Matrix.toEuclideanLin A) x) x) + dMax * ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤
        (a i + dMax * a i ^ 2) * ‖x‖ ^ 2 := by
      rw [re_inner_eig hTA hn, norm_T_sq_eig hTA hn, norm_sq_eig hTA hn, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j < i
      · rw [hxA j hj]; simp
      · have e1 := hanti (not_lt.1 hj)
        have e2 := ha0 j
        have e3 : 0 ≤ ‖(hTA.eigenvectorBasis hn).repr x j‖ ^ 2 := sq_nonneg _
        have e4 : a j ^ 2 ≤ a i ^ 2 := pow_le_pow_left₀ e2 e1 2
        nlinarith [mul_le_mul_of_nonneg_left e4 hdmax0.le, mul_le_mul_of_nonneg_right e1 e3,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 hdmax0.le) e3]
    have h4 := hquad x
    have h5 := hsumhi ((Matrix.toEuclideanLin A) x)
    have h6 : b i * ‖x‖ ^ 2 ≤ (a i + dMax * a i ^ 2) * ‖x‖ ^ 2 := by linarith
    exact le_of_mul_le_mul_right h6 hx2

lemma herm' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (d : Fin n → ℝ) :
    (OMA.S_mo_299100.augmented A d).IsHermitian :=
  augmented_herm A hA.isHermitian d

end W91C

theorem OMA.solution : type_of% @OMA.S_mo_299100.main := by
  intro n _ A hA d hd
  exact ⟨W91C.herm' A hA d, fun i => W91C.key A hA d hd _ i⟩
