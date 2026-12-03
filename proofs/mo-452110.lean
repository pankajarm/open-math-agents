import OMAStatements.S_mo_452110
import Mathlib

theorem OMA.mo452110_eval {K : Type*} [Field K] {m n k : ℕ} (v : Fin m × Fin n → K)
    (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n) :
    MvPolynomial.eval v
      ((Matrix.of (fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin m × Fin n) K))).submatrix
        rows cols).det
      = ((Matrix.of (fun i j => v (i, j))).submatrix rows cols).det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp

theorem OMA.mo452110_ne {K : Type*} [Field K] {m n k : ℕ}
    (rows : Fin k ↪ Fin m) (cols : Fin k ↪ Fin n) :
    ((Matrix.of (fun i j => (MvPolynomial.X (i, j) : MvPolynomial (Fin m × Fin n) K))).submatrix
        rows cols).det ≠ 0 := by
  classical
  intro h0
  let w : Fin m × Fin n → K := fun p => if ∃ c, rows c = p.1 ∧ cols c = p.2 then 1 else 0
  have h1 := OMA.mo452110_eval w rows cols
  rw [h0, map_zero] at h1
  have h2 : (Matrix.of (fun i j => w (i, j))).submatrix rows cols = 1 := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, w, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg]
      rintro ⟨c, hc1, hc2⟩
      exact hab ((rows.injective hc1).symm.trans (cols.injective hc2))
  rw [h2, Matrix.det_one] at h1
  exact one_ne_zero h1.symm

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  intro K _ _ m n
  classical
  let X : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K) :=
    Matrix.of (fun i j => MvPolynomial.X (i, j))
  let P : MvPolynomial (Fin m × Fin n) K :=
    ∏ s : (Σ k : Fin (m + 1), (Fin k ↪ Fin m) × (Fin k ↪ Fin n)),
      (X.submatrix s.2.1 s.2.2).det
  have hP : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro s _
    exact OMA.mo452110_ne s.2.1 s.2.2
  obtain ⟨v, hv⟩ : ∃ v, MvPolynomial.eval v P ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [hc x, map_zero]
  refine ⟨Matrix.of (fun i j => v (i, j)), ?_⟩
  intro k rows cols
  have hk : k < m + 1 := by
    have := Fintype.card_le_of_embedding rows
    simp at this
    omega
  have hv' := hv
  simp only [P, map_prod] at hv'
  rw [Finset.prod_ne_zero_iff] at hv'
  have := hv' ⟨⟨k, hk⟩, rows, cols⟩ (Finset.mem_univ _)
  rw [OMA.mo452110_eval] at this
  exact this
