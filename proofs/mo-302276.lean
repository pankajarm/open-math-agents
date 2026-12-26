import OMAStatements.S_mo_302276
import Mathlib

namespace OMA_mo302276
open OMA.S_mo_302276 Polynomial Matrix MeasureTheory
open scoped ComplexOrder

lemma det_rank_one {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (A : Matrix m m K) (hA : A.det ≠ 0) :
    ∃ s : K, ∀ c : K, (A + Matrix.of fun _ _ => c).det = A.det * (1 + c * s) := by
  refine ⟨(fun _ => 1) ⬝ᵥ (A⁻¹ *ᵥ fun _ => 1), fun c => ?_⟩
  have h : (Matrix.of fun _ _ => c : Matrix m m K) =
      replicateCol Unit (fun _ : m => c) * replicateRow Unit (fun _ : m => (1 : K)) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hA)]
  congr 1
  rw [det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, replicateRow_apply,
    replicateCol_apply, dotProduct, mulVec, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma charpoly_affine {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (c : ℂ) :
    (A + Matrix.of fun _ _ => c).charpoly =
      C (1 - c) * A.charpoly + C c * (A + Matrix.of fun _ _ => 1).charpoly := by
  let f : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  have hf : Function.Injective f := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have h0 : ((charmatrix A).map f).det ≠ 0 := by
    have : f A.charpoly = ((charmatrix A).map f).det := RingHom.map_det f _
    rw [← this]
    exact (map_ne_zero_iff f hf).mpr A.charpoly_monic.ne_zero
  obtain ⟨s, hs⟩ := det_rank_one _ h0
  have key : ∀ d : ℂ, f (A + Matrix.of fun _ _ => d).charpoly =
      f A.charpoly * (1 + f (C (-d)) * s) := by
    intro d
    have e1 : f A.charpoly = ((charmatrix A).map f).det := RingHom.map_det f _
    have e2 : f (A + Matrix.of fun _ _ => d).charpoly =
      ((charmatrix (A + Matrix.of fun _ _ => d)).map f).det := RingHom.map_det f _
    rw [e1, e2, ← hs]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, charmatrix_apply, Matrix.of_apply, ← map_add]
    congr 1
    simp only [map_add, map_neg]
    ring
  apply hf
  rw [map_add, map_mul, map_mul, key, key]
  simp only [map_sub, map_neg, map_one]
  ring

lemma H_eq {n : ℕ} (x : Sample n) (q : ℝ) :
    H x q = H x 0 + Matrix.of fun _ _ => (q : ℂ) := by
  ext i j
  apply Complex.ext <;> simp [H, raw] <;> ring

lemma H_herm {n : ℕ} (x : Sample n) (q : ℝ) : (H x q).IsHermitian := by
  ext i j
  apply Complex.ext <;> simp [H, raw] <;> ring

lemma test_affine {n : ℕ} (x : Sample n) (q t : ℝ) (k : ℕ) :
    test x q t k = (1 - q) * test x 0 t k + q * test x 1 t k := by
  have h1 := H_eq x 1
  rw [Complex.ofReal_one] at h1
  have e : ((1 : ℂ) - q) = ((1 - q : ℝ) : ℂ) := by push_cast; rfl
  unfold test
  rw [H_eq x q, charpoly_affine, ← h1, e]
  simp only [map_add, taylor_mul, taylor_C, coeff_add, coeff_C_mul, Complex.add_re,
    Complex.re_ofReal_mul]

lemma prod_nonneg_coeff {ι : Type*} (s : Finset ι) (p : ι → ℂ[X])
    (h : ∀ i ∈ s, ∀ k, 0 ≤ (p i).coeff k) : ∀ k, 0 ≤ (∏ i ∈ s, p i).coeff k := by
  refine Finset.prod_induction p (fun p => ∀ k, 0 ≤ p.coeff k) ?_ ?_ h
  · intro a b ha hb k
    rw [coeff_mul]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)
  · intro k
    rw [coeff_one]
    split_ifs <;> simp

lemma top_iff {n : ℕ} (x : Sample n) (q t : ℝ) :
    topLE x q t ↔ ∀ k ≤ n, 0 ≤ test x q t k := by
  constructor
  · intro h k _
    have hH := H_herm x q
    have hc := hH.charpoly_eq
    have hn : 0 ≤ (taylor (t : ℂ) (H x q).charpoly).coeff k := by
      have e : taylor (t : ℂ) (H x q).charpoly =
          ∏ i, (X + C ((t - hH.eigenvalues i : ℝ) : ℂ)) := by
        rw [hc]
        change taylorAlgHom (t : ℂ) _ = _
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [taylorAlgHom_apply]
        ring
      rw [e]
      refine prod_nonneg_coeff _ _ (fun i _ k => ?_) k
      have hi : hH.eigenvalues i ≤ t := by
        apply h
        rw [mem_spectrum_iff_isRoot_charpoly, hc, IsRoot.def, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [coeff_add, coeff_X, coeff_C]
      refine add_nonneg (by split_ifs <;> simp) ?_
      split_ifs
      · exact Complex.zero_le_real.mpr (sub_nonneg.mpr hi)
      · exact le_rfl
    exact (Complex.le_def.mp hn).1
  · intro h r hr
    by_contra hlt
    have hpos : 0 < r - t := by linarith [not_le.mp hlt]
    rw [mem_spectrum_iff_isRoot_charpoly, IsRoot.def] at hr
    have hd : (taylor (t : ℂ) (H x q).charpoly).natDegree = n + 1 := by
      rw [natDegree_taylor, charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hm : (taylor (t : ℂ) (H x q).charpoly).coeff (n + 1) = 1 := by
      have h5 : (taylor (t : ℂ) (H x q).charpoly).leadingCoeff = 1 := by
        rw [leadingCoeff_taylor]
        exact (H x q).charpoly_monic
      rwa [leadingCoeff, hd] at h5
    have he : (taylor (t : ℂ) (H x q).charpoly).eval (((r - t : ℝ)) : ℂ) = 0 := by
      rw [taylor_eval, ← hr]
      congr 1
      push_cast
      ring
    rw [eval_eq_sum_range, hd, Finset.sum_range_succ, hm] at he
    have h2 := congrArg Complex.re he
    simp only [← Complex.ofReal_pow, Complex.add_re, Complex.re_sum, Complex.re_mul_ofReal,
      one_mul, Complex.ofReal_re, Complex.zero_re] at h2
    have h3 : 0 ≤ ∑ k ∈ Finset.range (n + 1),
        ((taylor (t : ℂ) (H x q).charpoly).coeff k).re * (r - t) ^ k :=
      Finset.sum_nonneg fun k hk =>
        mul_nonneg (h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (pow_nonneg hpos.le _)
    have h4 := pow_pos hpos (n + 1)
    linarith

end OMA_mo302276

theorem OMA.solution : type_of% @OMA.S_mo_302276.main := by
  intro n μ _ _ q t
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, OMA_mo302276.top_iff, ← OMA_mo302276.test_affine]
