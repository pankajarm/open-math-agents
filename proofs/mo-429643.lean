import OMAStatements.S_mo_429643
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_429643 in
theorem OMA.x212w4_ut_bt {F : Type} [CommRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (hA : IsUpperUnitriangular A) : A.BlockTriangular id := fun _ _ h => hA.1 _ _ h

theorem OMA.x212w4_diag_mul {F : Type} [CommRing F] {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA (show id k < id i from h), zero_mul]
    · rw [hB (show id i < id k from h), mul_zero]
  · simp

open OMA.S_mo_429643 in
theorem OMA.x212w4_ut_mul {F : Type} [CommRing F] {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) :
    IsUpperUnitriangular (A * B) := by
  refine ⟨fun i j h => ((OMA.x212w4_ut_bt A hA).mul (OMA.x212w4_ut_bt B hB)) h, fun i => ?_⟩
  rw [OMA.x212w4_diag_mul A B (OMA.x212w4_ut_bt A hA) (OMA.x212w4_ut_bt B hB), hA.2, hB.2,
    mul_one]

open OMA.S_mo_429643 in
theorem OMA.x212w4_det {F : Type} [CommRing F] {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (hA : IsUpperUnitriangular A) : A.det = 1 := by
  rw [Matrix.det_of_upperTriangular (OMA.x212w4_ut_bt A hA)]
  simp [hA.2]

open OMA.S_mo_429643 in
theorem OMA.x212w4_one {F : Type} [CommRing F] {n : ℕ} :
    IsUpperUnitriangular (1 : Matrix (Fin n) (Fin n) F) :=
  ⟨fun i j h => Matrix.one_apply_ne (ne_of_gt h), fun i => Matrix.one_apply_eq i⟩

open OMA.S_mo_429643 in
theorem OMA.x212w4_inv {F : Type} [CommRing F] {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) F)
    (hA : IsUpperUnitriangular A.1) : IsUpperUnitriangular (A⁻¹).1 := by
  have e : (A⁻¹).1 = (A.1)⁻¹ := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, A.2]
    simp
  haveI : Invertible (A.1).det := ⟨1, by rw [A.2, mul_one], by rw [A.2, mul_one]⟩
  haveI : Invertible A.1 := Matrix.invertibleOfDetInvertible A.1
  have hbt : (A.1)⁻¹.BlockTriangular id :=
    Matrix.blockTriangular_inv_of_blockTriangular (OMA.x212w4_ut_bt _ hA)
  rw [e]
  refine ⟨fun i j h => hbt h, fun i => ?_⟩
  have h1 := OMA.x212w4_diag_mul _ _ hbt (OMA.x212w4_ut_bt _ hA) i
  rw [Matrix.inv_mul_of_invertible, Matrix.one_apply_eq, hA.2, mul_one] at h1
  exact h1.symm

open OMA.S_mo_429643 in
theorem OMA.x212w4_sd_one {F : Type} [CommRing F] {n : ℕ} :
    superdiagSum (1 : Matrix (Fin n) (Fin n) F) = 0 := by
  unfold superdiagSum
  apply Finset.sum_eq_zero
  intro i _
  apply Matrix.one_apply_ne
  intro h
  have := congrArg Fin.val h
  simp at this

open OMA.S_mo_429643 in
theorem OMA.x212w4_sd_mul {F : Type} [CommRing F] {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (hA : IsUpperUnitriangular A) (hB : IsUpperUnitriangular B) :
    superdiagSum (A * B) = superdiagSum A + superdiagSum B := by
  unfold superdiagSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  set a : Fin n := ⟨i.1, by omega⟩
  set b : Fin n := ⟨i.1 + 1, by omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_add a b]
  · rw [hA.2, hB.2, one_mul, mul_one, add_comm]
  · intro h
    have := congrArg Fin.val h
    simp [a, b] at this
  · intro c _ hc
    rcases lt_or_gt_of_ne hc.1 with h | h
    · rw [hA.1 _ _ h, zero_mul]
    · have : b < c := by
        have h2 := hc.2
        rw [Fin.lt_def] at h ⊢
        rw [Ne, Fin.ext_iff] at h2
        simp only [a, b] at h h2 ⊢
        omega
      rw [hB.1 _ _ this, mul_zero]
  · simp
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_429643.main := by
  intro F _ n
  refine ⟨fun A hA => OMA.x212w4_det A hA, OMA.x212w4_one, fun A B hA hB => OMA.x212w4_ut_mul A B hA hB,
    fun A hA => OMA.x212w4_inv A hA, OMA.x212w4_sd_one,
    fun A B hA hB => OMA.x212w4_sd_mul A B hA hB, ?_⟩
  intro G _ ψ h0 hadd
  refine ⟨by rw [OMA.x212w4_sd_one, h0], fun A B hA hB => ?_⟩
  rw [OMA.x212w4_sd_mul A B hA hB, hadd]
