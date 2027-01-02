import OMAStatements.S_mo_475892_c2
import Mathlib

/-!
Proof of mo-475892-c2: diagonalizable matrices over an algebraically closed field of characteristic
zero are Zariski dense for integer polynomials in the matrix entries.

Route (the one described in the source by Qiaochu Yuan): `D n`, the resultant of the characteristic
polynomial of the generic matrix and its derivative, is a nonzero element of `ℤ[a_ij]`; if `f ≠ 0` then
`f * D n ≠ 0` has a point `x` over `K` where it does not vanish; the matrix with entries `x` has a
separable characteristic polynomial, hence `n` distinct eigenvalues, hence is diagonalizable; so `f`
does not vanish at a diagonalizable matrix.

The instances `Nontrivial K` and `Module.IsTorsionFree K (Fin n → K)` are given by hand on purpose:
the instances that Lean finds by itself pass through Mathlib results on integral extensions whose
proofs use the Cayley-Hamilton theorem, and this proof is meant not to depend on it.
-/

namespace Ed475892
open Polynomial

theorem torsionFree_pi {K : Type} [Field K] (n : ℕ) : Module.IsTorsionFree K (Fin n → K) :=
  ⟨fun r hr v w hvw => by
    have : Nontrivial K := DivisionRing.toNontrivial
    have hr0 : r ≠ 0 := hr.ne_zero
    have hvw' : r • v = r • w := hvw
    calc v = r⁻¹ • (r • v) := (inv_smul_smul₀ hr0 v).symm
      _ = r⁻¹ • (r • w) := by rw [hvw']
      _ = w := inv_smul_smul₀ hr0 w⟩

lemma diag_of_separable {n : ℕ} {K : Type} [Field K] [IsAlgClosed K]
    (M : Matrix (Fin n) (Fin n) K) (hs : M.charpoly.Separable) :
    ∃ (P : Matrix (Fin n) (Fin n) K) (d : Fin n → K),
      IsUnit P.det ∧ P * Matrix.diagonal d * P⁻¹ = M := by
  classical
  have : Nontrivial K := DivisionRing.toNontrivial
  have : Module.IsTorsionFree K (Fin n → K) := torsionFree_pi n
  have hcard : M.charpoly.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), IsAlgClosed.card_roots_eq_natDegree,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq hcard).symm
  let d : Fin n → K := fun i => (e i : K)
  have hd : Function.Injective d := fun i j h => e.injective (Subtype.ext h)
  have hroot : ∀ i, (Matrix.scalar (Fin n) (d i) - M).det = 0 := by
    intro i
    have h1 : d i ∈ M.charpoly.roots.toFinset := (e i).2
    rw [Multiset.mem_toFinset, mem_roots (M.charpoly_monic.ne_zero)] at h1
    rw [← Matrix.eval_charpoly]; exact h1
  have hv : ∀ i, ∃ v : Fin n → K, v ≠ 0 ∧ M.mulVec v = d i • v := by
    intro i
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (hroot i)
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]
    ext k
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  choose v hv0 hv using hv
  have hli : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) d hd v (fun i => by
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact ⟨hv i, hv0 i⟩)
  have hQ : IsUnit (Matrix.of v) := Matrix.linearIndependent_rows_iff_isUnit.mp hli
  let P : Matrix (Fin n) (Fin n) K := Matrix.transpose (Matrix.of v)
  have hP : IsUnit P.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hQ
  have hMP : M * P = P * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal]
    have := congrFun (hv j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, P, Matrix.transpose_apply, Matrix.of_apply]
    rw [this, mul_comm]
  refine ⟨P, d, hP, ?_⟩
  rw [← hMP, Matrix.mul_nonsing_inv_cancel_right _ _ hP]

/-- The discriminant (up to sign) of the characteristic polynomial of the generic matrix. -/
noncomputable def D (n : ℕ) : MvPolynomial (Fin n × Fin n) ℤ :=
  resultant (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).charpoly
    (derivative (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).charpoly) n (n - 1)

lemma eval_D {n : ℕ} {K : Type} [Field K] (M : Matrix (Fin n) (Fin n) K) :
    MvPolynomial.eval₂ (Int.castRingHom K) (fun p : Fin n × Fin n => M p.1 p.2) (D n)
      = resultant M.charpoly (derivative M.charpoly) n (n - 1) := by
  set φ := MvPolynomial.eval₂Hom (Int.castRingHom K) (fun p : Fin n × Fin n => M p.1 p.2)
  have hM : M.charpoly = (Matrix.mvPolynomialX (Fin n) (Fin n) ℤ).charpoly.map φ := by
    rw [← Matrix.charpoly_map]
    congr 1
    exact (Matrix.mvPolynomialX_map_eval₂ (Int.castRingHom K) M).symm
  rw [hM, derivative_map, resultant_map_map]
  rfl

lemma separable_of_resultant_ne_zero {K : Type} [Field K] [CharZero K] (p : K[X]) (hp : p.Monic)
    (h : resultant p (derivative p) p.natDegree (p.natDegree - 1) ≠ 0) : p.Separable := by
  have : Nontrivial K := DivisionRing.toNontrivial
  by_cases h0 : p.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hp h0]; exact separable_one
  · have hd : (derivative p).natDegree = p.natDegree - 1 :=
      natDegree_eq_of_degree_eq_some (degree_derivative h0)
    rw [← hd] at h
    by_contra hns
    exact h (resultant_eq_zero_iff.mpr ⟨Or.inl hp.ne_zero, hns⟩)

lemma resultant_ne_zero_of_separable {K : Type} [Field K] [CharZero K] (p : K[X])
    (hs : p.Separable) : resultant p (derivative p) p.natDegree (p.natDegree - 1) ≠ 0 := by
  have : Nontrivial K := DivisionRing.toNontrivial
  by_cases h0 : p.natDegree = 0
  · rw [h0]; simp
  · have hd : (derivative p).natDegree = p.natDegree - 1 :=
      natDegree_eq_of_degree_eq_some (degree_derivative h0)
    rw [← hd]
    intro h
    exact (resultant_eq_zero_iff.mp h).2 hs

lemma D_ne_zero (n : ℕ) : D n ≠ 0 := by
  intro h0
  let M : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal fun i => ((i : ℕ) : ℚ)
  have h1 := eval_D M
  rw [h0, MvPolynomial.eval₂_zero] at h1
  have hs : M.charpoly.Separable := by
    rw [Matrix.charpoly_diagonal, separable_prod_X_sub_C_iff]
    intro i j hij
    have hij' : ((i : ℕ) : ℚ) = ((j : ℕ) : ℚ) := hij
    exact Fin.ext (by exact_mod_cast hij')
  have h2 := resultant_ne_zero_of_separable M.charpoly hs
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h2
  exact h2 h1.symm

theorem density (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (f : MvPolynomial (Fin n × Fin n) ℤ)
    (h : ∀ (P : Matrix (Fin n) (Fin n) K) (d : Fin n → K), IsUnit P.det →
      MvPolynomial.aeval (fun ij : Fin n × Fin n => (P * Matrix.diagonal d * P⁻¹) ij.1 ij.2) f = 0) :
    f = 0 := by
  have : Nontrivial K := DivisionRing.toNontrivial
  by_contra hf
  have hg : f * D n ≠ 0 := mul_ne_zero hf (D_ne_zero n)
  have hg' : MvPolynomial.map (Int.castRingHom K) (f * D n) ≠ 0 := fun h0 =>
    hg (MvPolynomial.map_injective _ Int.cast_injective (by rw [h0, map_zero]))
  obtain ⟨x, hx⟩ : ∃ x : Fin n × Fin n → K,
      MvPolynomial.eval x (MvPolynomial.map (Int.castRingHom K) (f * D n)) ≠ 0 := by
    by_contra hall
    exact hg' (MvPolynomial.funext (fun x => by
      rw [map_zero]
      by_contra hx
      exact hall ⟨x, hx⟩))
  rw [MvPolynomial.eval_map, MvPolynomial.eval₂_mul] at hx
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => x (i, j)
  have hxM : x = fun p : Fin n × Fin n => M p.1 p.2 := by funext p; rfl
  have hD := right_ne_zero_of_mul hx
  have hf' := left_ne_zero_of_mul hx
  rw [hxM] at hD hf'
  rw [eval_D M] at hD
  have hsep : M.charpoly.Separable :=
    separable_of_resultant_ne_zero M.charpoly M.charpoly_monic
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hD)
  obtain ⟨P, d, hP, hPM⟩ := diag_of_separable M hsep
  have h3 := h P d hP
  rw [hPM, MvPolynomial.aeval_def] at h3
  exact hf' (by rw [← h3, algebraMap_int_eq])

end Ed475892

theorem OMA.solution : type_of% @OMA.S_mo_475892_c2.main :=
  fun n K _ _ _ f h => Ed475892.density n K f h
