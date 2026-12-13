import OMAStatements.S_mo_133615
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.FinCases

theorem OMA.solution : type_of% @OMA.S_mo_133615.main := by
  intro R _ I m Γ P
  have key : ∀ (A B : Matrix (Fin (m+1)) (Fin (m+1)) R),
      (∀ j, j ≠ Fin.last m → A (Fin.last m) j ∈ I) → A (Fin.last m) (Fin.last m) - 1 ∈ I →
      ∀ j, (A * B) (Fin.last m) j - B (Fin.last m) j ∈ I := by
    intro A B hA hA' j
    have e : (A * B) (Fin.last m) j - B (Fin.last m) j
        = ((A - 1) * B) (Fin.last m) j := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    rw [e, Matrix.mul_apply]
    apply Submodule.sum_mem
    intro k _
    apply Ideal.mul_mem_right
    by_cases hk : k = Fin.last m
    · subst hk; simpa using hA'
    · simpa [Matrix.one_apply, Ne.symm hk] using hA k hk
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ⟨fun j hj => ?_, ?_⟩
    · simp [Ne.symm hj]
    · simp
  · intro A hA B hB
    refine ⟨fun j hj => ?_, ?_⟩
    · have h1 := key A.1 B.1 hA.1 hA.2 j
      have h2 := hB.1 j hj
      have : (A * B).1 (Fin.last m) j
          = ((A.1 * B.1) (Fin.last m) j - B.1 (Fin.last m) j) + B.1 (Fin.last m) j := by
        simp [Units.val_mul]
      rw [this]; exact I.add_mem h1 h2
    · have h1 := key A.1 B.1 hA.1 hA.2 (Fin.last m)
      have h2 := hB.2
      have : (A * B).1 (Fin.last m) (Fin.last m) - 1
          = ((A.1 * B.1) (Fin.last m) (Fin.last m) - B.1 (Fin.last m) (Fin.last m))
            + (B.1 (Fin.last m) (Fin.last m) - 1) := by
        simp [Units.val_mul]
      rw [this]; exact I.add_mem h1 h2
  · intro A hA
    have hinv : A.1 * (A⁻¹).1 = 1 := by simp
    refine ⟨fun j hj => ?_, ?_⟩
    · have h1 := key A.1 (A⁻¹).1 hA.1 hA.2 j
      rw [hinv, Matrix.one_apply_ne (Ne.symm hj), zero_sub] at h1
      exact (I.neg_mem_iff).mp h1
    · have h1 := key A.1 (A⁻¹).1 hA.1 hA.2 (Fin.last m)
      rw [hinv, Matrix.one_apply_eq] at h1
      have := I.neg_mem h1
      rwa [neg_sub] at this
  · rintro ⟨u, hu⟩ hPΓ
    let d : Fin (m+1) → R := fun i => if i = Fin.last m then (u : R) else 1
    let d' : Fin (m+1) → R := fun i => if i = Fin.last m then ((u⁻¹ : Rˣ) : R) else 1
    have hdd : Matrix.diagonal d * Matrix.diagonal d' = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; simp only [d, d']; split_ifs <;> simp
    have hd'd : Matrix.diagonal d' * Matrix.diagonal d = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; simp only [d, d']; split_ifs <;> simp
    let D : Matrix.GeneralLinearGroup (Fin (m+1)) R :=
      ⟨Matrix.diagonal d, Matrix.diagonal d', hdd, hd'd⟩
    have hDP : D ∈ P := by
      intro i j hij
      show Matrix.diagonal d i j ∈ I
      rw [Matrix.diagonal_apply_ne _ (ne_of_gt hij)]
      exact I.zero_mem
    have := (hPΓ hDP).2
    apply hu
    simpa [D, d] using this
  · intro hm A hA i j hij
    subst hm
    have h0 := hA.1 0 (by decide)
    fin_cases i <;> fin_cases j <;> simp at hij
    exact h0
  · intro hm hI hΓP
    let i0 : Fin (m+1) := ⟨1, by omega⟩
    let j0 : Fin (m+1) := ⟨0, by omega⟩
    have hij : i0 ≠ j0 := by simp [i0, j0, Fin.ext_iff]
    have hli : Fin.last m ≠ i0 := by simp [i0, Fin.ext_iff]; omega
    let T : Matrix.GeneralLinearGroup (Fin (m+1)) R :=
      ⟨Matrix.transvection i0 j0 1, Matrix.transvection i0 j0 (-1),
        by
          have h := Matrix.transvection_mul_transvection_same i0 j0 hij (1:R) (-1)
          rw [add_neg_cancel, Matrix.transvection_zero] at h
          exact h,
        by
          have h := Matrix.transvection_mul_transvection_same i0 j0 hij (-1:R) 1
          rw [neg_add_cancel, Matrix.transvection_zero] at h
          exact h⟩
    have hTΓ : T ∈ Γ := by
      refine ⟨fun j hj => ?_, ?_⟩
      · show Matrix.transvection i0 j0 1 (Fin.last m) j ∈ I
        simp [Matrix.transvection, Ne.symm hli, Matrix.one_apply_ne (Ne.symm hj)]
      · show Matrix.transvection i0 j0 1 (Fin.last m) (Fin.last m) - 1 ∈ I
        simp [Matrix.transvection, Ne.symm hli]
    have := hΓP hTΓ i0 j0 (by simp [i0, j0, Fin.lt_def])
    apply hI
    rw [Ideal.eq_top_iff_one]
    have e : T.1 i0 j0 = 1 := by
      show Matrix.transvection i0 j0 1 i0 j0 = 1
      simp [Matrix.transvection, Matrix.one_apply_ne hij]
    rwa [e] at this
