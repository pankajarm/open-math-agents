import OMAStatements.S_mo_335205_c2
import Mathlib

namespace Y6Pres
open OMA.S_mo_335205_c2
open scoped LaurentPolynomial

variable {R : Type} [CommRing R]

lemma pivot_coker {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1))
    (h : IsUnit (A i j)) : Nonempty (Coker A ≃ₗ[R] Coker (pivot A i j)) := by
  have hu : A i j * Ring.inverse (A i j) = 1 := Ring.mul_inverse_cancel _ h
  set u := Ring.inverse (A i j) with hudef
  let p : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) :=
    { toFun := fun v r => v (i.succAbove r) - A (i.succAbove r) j * u * v i
      map_add' := by intro v w; ext r; simp; ring
      map_smul' := by intro c v; ext r; simp; ring }
  have hp : ∀ x : Fin (n + 1) → R, p (A.mulVec x) =
      (pivot A i j).mulVec (fun s => x (j.succAbove s)) := by
    intro x
    ext r
    simp only [p, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, pivot, ← hudef]
    rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove _ j]
    simp only [sub_mul, Finset.sum_sub_distrib]
    have : ∑ s, A (i.succAbove r) j * u * A i (j.succAbove s) * x (j.succAbove s) =
        A (i.succAbove r) j * u * ∑ s, A i (j.succAbove s) * x (j.succAbove s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [this]
    linear_combination (-(A (i.succAbove r) j * x j)) * hu
  let g := (LinearMap.range (Matrix.mulVecLin (pivot A i j))).mkQ ∘ₗ p
  have hpsurj : Function.Surjective p := by
    intro w
    refine ⟨i.insertNth 0 w, ?_⟩
    ext r
    simp [p]
  have hg : Function.Surjective g := (Submodule.mkQ_surjective _).comp hpsurj
  have hker : LinearMap.ker g = LinearMap.range (Matrix.mulVecLin A) := by
    ext v
    simp only [g, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨y, hy⟩
      let x : Fin (n + 1) → R := j.insertNth (u * (v i - ∑ s, A i (j.succAbove s) * y s)) y
      have hxj : x j = u * (v i - ∑ s, A i (j.succAbove s) * y s) := by simp [x]
      have hxs : ∀ s, x (j.succAbove s) = y s := by intro s; simp [x]
      have h1 : A.mulVec x i = v i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_succAbove _ j, hxj]
        simp only [hxs]
        linear_combination (v i - ∑ s, A i (j.succAbove s) * y s) * hu
      refine ⟨x, ?_⟩
      have h2 : p (A.mulVec x) = p v := by
        rw [hp, ← hy]; congr 1; ext s; exact hxs s
      ext r
      refine Fin.succAboveCases i h1 (fun r => ?_) r
      have h3 := congrFun h2 r
      simp only [p, LinearMap.coe_mk, AddHom.coe_mk, h1] at h3
      exact sub_left_injective h3
    · rintro ⟨x, rfl⟩
      exact ⟨_, (hp x).symm⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hg)⟩

lemma pivot_det {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i j : Fin (n + 1))
    (h : IsUnit (A i j)) : Associated A.det (pivot A i j).det := by
  have hu : A i j * Ring.inverse (A i j) = 1 := Ring.mul_inverse_cancel _ h
  set u := Ring.inverse (A i j) with hudef
  let c : Fin (n + 1) → R := fun r => if r = i then 0 else A r j * u
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun r s => A r s - c r * A i s
  have hci : c i = 0 := by simp [c]
  have hdet : A.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const c i hci ?_
    intro r s
    simp only [B, hci]; ring
  have hB0 : ∀ r, r ≠ i → B r j = 0 := by
    intro r hr
    simp only [B, c, hr, if_false]
    linear_combination (-(A r j)) * hu
  have hBi : B i j = A i j := by simp [B, hci]
  have hsub : B.submatrix i.succAbove j.succAbove = pivot A i j := by
    funext r s
    change A (i.succAbove r) (j.succAbove s) -
      (if i.succAbove r = i then 0 else A (i.succAbove r) j * u) * A i (j.succAbove s) = _
    rw [if_neg (Fin.succAbove_ne _ _)]
    rfl
  rw [hdet, Matrix.det_succ_column B j, Finset.sum_eq_single i, hsub, hBi]
  · have h1 : IsUnit ((-1 : R) ^ ((i : ℕ) + (j : ℕ)) * A i j) := (isUnit_one.neg.pow _).mul h
    obtain ⟨w, hw⟩ := h1
    rw [← hw]
    exact (associated_unit_mul_left _ _ w.isUnit)
  · intro r _ hr; rw [hB0 r hr]; ring
  · simp

lemma reduce : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) R), ∃ m ≤ n, ∃ B : Matrix (Fin m) (Fin m) R,
    (∀ i j, ¬ IsUnit (B i j)) ∧ Nonempty (Coker A ≃ₗ[R] Coker B) ∧ Associated A.det B.det := by
  intro n
  induction n with
  | zero => intro A; exact ⟨0, le_rfl, A, fun i => i.elim0, ⟨LinearEquiv.refl _ _⟩, Associated.refl _⟩
  | succ n ih =>
    intro A
    by_cases h : ∃ i j, IsUnit (A i j)
    · obtain ⟨i, j, h⟩ := h
      obtain ⟨m, hm, B, hB, ⟨e⟩, hd⟩ := ih (pivot A i j)
      obtain ⟨e'⟩ := pivot_coker A i j h
      exact ⟨m, by omega, B, hB, ⟨e'.trans e⟩, (pivot_det A i j h).trans hd⟩
    · push Not at h
      exact ⟨n + 1, le_rfl, A, h, ⟨LinearEquiv.refl _ _⟩, Associated.refl _⟩

section
variable {K : Type} [Field K] [Algebra R K]

/-- Functionals on the cokernel are row vectors killed by the matrix. -/
noncomputable def ev {m l : ℕ} (A : Matrix (Fin m) (Fin l) R) :
    (Coker A →ₗ[R] K) →ₗ[K] (Fin m → K) where
  toFun h i := h (Submodule.Quotient.mk (Pi.single i 1))
  map_add' := by intro a b; rfl
  map_smul' := by intro a b; rfl

lemma ev_apply {m l : ℕ} (A : Matrix (Fin m) (Fin l) R) (h : Coker A →ₗ[R] K) (v : Fin m → R) :
    h (Submodule.Quotient.mk v) = ∑ i, algebraMap R K (v i) * ev A h i := by
  have : v = ∑ i, v i • (Pi.single i 1 : Fin m → R) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  rw [← Submodule.mkQ_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Algebra.smul_def]; rfl

lemma ev_inj {m l : ℕ} (A : Matrix (Fin m) (Fin l) R) :
    Function.Injective (ev (K := K) A) := by
  intro h h' e
  refine LinearMap.ext fun q => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [ev_apply, ev_apply, e]

lemma ev_range {m l : ℕ} (A : Matrix (Fin m) (Fin l) R) :
    LinearMap.range (ev (K := K) A) =
      LinearMap.ker (Matrix.mulVecLin (A.map (algebraMap R K)).transpose) := by
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨h, rfl⟩
    ext s
    have h1 := ev_apply A h (A.mulVec (Pi.single s 1))
    have h2 : (Submodule.Quotient.mk (A.mulVec (Pi.single s 1)) : Coker A) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩
    rw [h2, map_zero] at h1
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (algebraMap R K)] using h1.symm
  · intro hw
    let L : (Fin m → R) →ₗ[R] K :=
      { toFun := fun v => ∑ i, algebraMap R K (v i) * w i
        map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intro a b; simp [Algebra.smul_def, Finset.mul_sum, mul_assoc] }
    have hL : LinearMap.range (Matrix.mulVecLin A) ≤ LinearMap.ker L := by
      rintro _ ⟨x, rfl⟩
      simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun s _ => ?_
      have := congrFun hw s
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Pi.zero_apply] at this
      calc _ = algebraMap R K (x s) * ∑ i, algebraMap R K (A i s) * w i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [this, mul_zero]
    refine ⟨(LinearMap.range (Matrix.mulVecLin A)).liftQ L hL, ?_⟩
    ext i
    change L (Pi.single i 1) = w i
    simp [L, Pi.single_apply, apply_ite (algebraMap R K)]

lemma finrank_hom {m l : ℕ} (A : Matrix (Fin m) (Fin l) R) :
    Module.finrank K (Coker A →ₗ[R] K) + (A.map (algebraMap R K)).rank = m := by
  have h1 := LinearMap.finrank_range_of_inj (ev_inj (K := K) A)
  rw [← h1, ev_range, ← Matrix.rank_transpose, Matrix.rank, add_comm,
    LinearMap.finrank_range_add_finrank_ker]
  simp

lemma rank_eq {m l m' l' : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin m') (Fin l') R)
    (e : Coker A ≃ₗ[R] Coker B) :
    m + (B.map (algebraMap R K)).rank = m' + (A.map (algebraMap R K)).rank := by
  have h1 := finrank_hom (K := K) A
  have h2 := finrank_hom (K := K) B
  let E : (Coker A →ₗ[R] K) ≃ₗ[K] (Coker B →ₗ[R] K) :=
    { toFun := fun h => h ∘ₗ e.symm.toLinearMap
      invFun := fun h => h ∘ₗ e.toLinearMap
      left_inv := by intro h; ext x; simp
      right_inv := by intro h; ext x; simp
      map_add' := by intro a b; rfl
      map_smul' := by intro a b; rfl }
  have h3 := E.finrank_eq
  omega
end

lemma bound {K : Type} [Field K] (φ : R →+* K) (m l m' l' : ℕ)
    (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin m') (Fin l') R)
    (h : Nonempty (Coker A ≃ₗ[R] Coker B)) :
    m + (B.map φ).rank = m' + (A.map φ).rank ∧ ((∀ i j, φ (A i j) = 0) → m ≤ m') := by
  obtain ⟨e⟩ := h
  let _ := φ.toAlgebra
  have h1 : m + (B.map φ).rank = m' + (A.map φ).rank := rank_eq (K := K) A B e
  refine ⟨h1, fun h0 => ?_⟩
  have : A.map φ = 0 := by ext i j; simp [h0]
  rw [this, Matrix.rank_zero] at h1
  omega

lemma not_unit (k : ℤ) (hk : ¬ IsUnit k) : ¬ IsUnit ((k : ℤ) : ℤ[T;T⁻¹]) := by
  intro h
  apply hk
  have := h.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ))
  simpa using this

end Y6Pres

open OMA.S_mo_335205_c2 Y6Pres in
open scoped LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_335205_c2.main := by
  refine ⟨fun R _ => ⟨fun n A i j h => ⟨pivot_coker A i j h, pivot_det A i j h⟩, reduce,
    fun K _ φ m l m' l' A B h => bound φ m l m' l' A B h⟩, ?_⟩
  have h2 : ¬ IsUnit (2 : ℤ[T;T⁻¹]) := by
    simpa using not_unit 2 (by decide)
  have h3 : ¬ IsUnit (3 : ℤ[T;T⁻¹]) := by
    simpa using not_unit 3 (by decide)
  have h5 : ¬ IsUnit (5 : ℤ[T;T⁻¹]) := by
    simpa using not_unit 5 (by decide)
  rintro A rfl
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [h2, h3, h5]
  · rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
    intro v _
    refine ⟨![5 * v 0 - 3 * v 1, -3 * v 0 + 2 * v 1], ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf
