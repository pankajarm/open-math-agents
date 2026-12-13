import OMAStatements.S_mo_261893
import Mathlib

theorem OMA.W2685.degmul {K : Type*} [Field K] {n : ℕ} (M N : Matrix (Fin n) (Fin n) K) (a b : ℕ)
    (hM : ∀ i j : Fin n, j.val < i.val + a → M i j = 0)
    (hN : ∀ i j : Fin n, j.val < i.val + b → N i j = 0) :
    ∀ i j : Fin n, j.val < i.val + (a + b) → (M * N) i j = 0 := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l.val < i.val + a
  · rw [hM i l hl, zero_mul]
  · rw [hN l j (by omega), mul_zero]

theorem OMA.W2685.degpow {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j : Fin n, j ≤ i → A i j = 0) :
    ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (A ^ k) i j = 0 := by
  have hA' : ∀ i j : Fin n, j.val < i.val + 1 → A i j = 0 := fun i j h =>
    hA i j (Fin.le_def.mpr (by omega))
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply_ne]
    intro e; rw [e] at h; omega
  | succ k ih =>
    rw [pow_succ]
    exact OMA.W2685.degmul _ _ k 1 ih hA'

theorem OMA.W2685.powzero {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j : Fin n, j ≤ i → A i j = 0) : A ^ n = 0 := by
  ext i j
  rw [OMA.W2685.degpow A hA n i j (by omega)]
  rfl

theorem OMA.W2685.expN_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A ^ n = 0) : OMA.S_mo_261893.expN n A = IsNilpotent.exp A := by
  rw [IsNilpotent.exp_eq_sum hA, OMA.S_mo_261893.expN]
  apply Finset.sum_congr rfl
  intro k _
  ext i j
  simp only [Matrix.smul_apply]
  rw [Rat.smul_def]
  push_cast
  rfl

theorem OMA.W2685.aux.{u} : ∀ {K : Type u} [Field K] [CharZero K] (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
      (∀ i j : Fin n, j ≤ i → A i j = 0) →
      A ^ n = 0 ∧
      (∀ i j : Fin n, j < i → OMA.S_mo_261893.expN n A i j = 0) ∧
      (∀ i : Fin n, OMA.S_mo_261893.expN n A i i = 1) ∧
      (OMA.S_mo_261893.expN n A).det = 1 ∧
      ((∀ i j : Fin n, j ≤ i → B i j = 0) → A * B = B * A →
        OMA.S_mo_261893.expN n (A + B) = OMA.S_mo_261893.expN n A * OMA.S_mo_261893.expN n B) := by
  intro K _ _ n A B hA
  have hAn := OMA.W2685.powzero A hA
  -- entries of expN: only k = 0 term survives on and below the diagonal
  have hent : ∀ i j : Fin n, j ≤ i → OMA.S_mo_261893.expN n A i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
    intro i j hij
    have hn : 0 < n := by have := i.2; omega
    rw [OMA.S_mo_261893.expN, Matrix.sum_apply, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      rw [Matrix.smul_apply, OMA.W2685.degpow A hA k i j (by rw [Fin.le_def] at hij; omega), smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  have hlow : ∀ i j : Fin n, j < i → OMA.S_mo_261893.expN n A i j = 0 := by
    intro i j hij
    rw [hent i j hij.le, Matrix.one_apply_ne hij.ne']
  have hdiag : ∀ i : Fin n, OMA.S_mo_261893.expN n A i i = 1 := by
    intro i; rw [hent i i le_rfl, Matrix.one_apply_eq]
  refine ⟨hAn, hlow, hdiag, ?_, ?_⟩
  · rw [Matrix.det_of_isUpperTriangular (fun i j h => hlow i j h)]
    simp [hdiag]
  · intro hB hAB
    have hBn := OMA.W2685.powzero B hB
    have hABn := OMA.W2685.powzero (A + B) (fun i j h => by
      simp [Matrix.add_apply, hA i j h, hB i j h])
    rw [OMA.W2685.expN_eq _ hAn, OMA.W2685.expN_eq _ hBn, OMA.W2685.expN_eq _ hABn]
    exact IsNilpotent.exp_add_of_commute hAB ⟨n, hAn⟩ ⟨n, hBn⟩

theorem OMA.solution : type_of% @OMA.S_mo_261893.main := OMA.W2685.aux
