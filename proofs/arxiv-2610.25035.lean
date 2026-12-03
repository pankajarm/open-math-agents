import OMAStatements.S_arxiv_2610_25035

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25035.main := by
  intro n A hA
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let ev : Fin n → ℝ := hA.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop)
  have hU_mul' : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop)
  have hspec : A = U * Matrix.diagonal ev * Uᵀ := by
    have h := hA.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h
  have hquad : ∀ u v : Fin n → ℝ,
      u ⬝ᵥ (A *ᵥ v) = ∑ i, ev i * ((Uᵀ *ᵥ u) i * (Uᵀ *ᵥ v) i) := by
    intro u v
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hsaddle
    have heig_orth : ∀ i j : Fin n,
        (U *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (U *ᵥ Pi.single j (1 : ℝ)) = if i = j then 1 else 0 := by
      intro i j
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU_mul',
        Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply, eq_comm]
    have heig_A : ∀ i j : Fin n,
        (U *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ (U *ᵥ Pi.single j (1 : ℝ))) =
          if i = j then ev i else 0 := by
      intro i j
      rw [hquad, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec,
        Matrix.one_mulVec]
      by_cases hij : i = j
      · subst hij
        simp [Pi.single_apply]
      · rw [if_neg hij]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : k = i
        · subst hki; simp [Ne.symm hij]
        · simp [Pi.single_apply, hki]
    constructor
    · by_contra hgt
      push Not at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have h := hsaddle (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single j 1)
        ((heig_orth i i).trans (if_pos rfl))
        ((heig_orth j j).trans (if_pos rfl))
        ((heig_orth i j).trans (if_neg hij))
      rw [heig_A i i, heig_A j j, heig_A i j, if_pos rfl, if_pos rfl, if_neg hij] at h
      change ev i * ev j - 0 ^ 2 ≤ 0 at h
      have hi' : 0 < ev i := hi
      have hj' : 0 < ev j := hj
      nlinarith
    · by_contra hgt
      push Not at hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have h := hsaddle (U *ᵥ Pi.single i 1) (U *ᵥ Pi.single j 1)
        ((heig_orth i i).trans (if_pos rfl))
        ((heig_orth j j).trans (if_pos rfl))
        ((heig_orth i j).trans (if_neg hij))
      rw [heig_A i i, heig_A j j, heig_A i j, if_pos rfl, if_pos rfl, if_neg hij] at h
      change ev i * ev j - 0 ^ 2 ≤ 0 at h
      have hi' : ev i < 0 := hi
      have hj' : ev j < 0 := hj
      nlinarith
  · rintro ⟨hpos, hneg⟩ u v _ _ _
    have hprod_le : ∀ i j : Fin n, i ≠ j → ev i * ev j ≤ 0 := by
      intro i j hij
      by_cases hi : 0 < ev i
      · by_cases hj : 0 < ev j
        · exact absurd (Finset.card_le_one.mp hpos i
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) hij
        · push Not at hj; nlinarith
      · push Not at hi
        by_cases hj : ev j < 0
        · by_cases hi0 : ev i < 0
          · exact absurd (Finset.card_le_one.mp hneg i
              (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩) j
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)) hij
          · push Not at hi0; nlinarith
        · push Not at hj; nlinarith
    rw [hquad u u, hquad v v, hquad u v]
    set x := Uᵀ *ᵥ u
    set y := Uᵀ *ᵥ v
    have hlag : 2 * ((∑ i, ev i * (x i * x i)) * (∑ j, ev j * (y j * y j)) -
        (∑ i, ev i * (x i * y i)) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ev i * ev j * (x i * y j - x j * y i) ^ 2 := by
      have hexp : ∀ i j : Fin n, ev i * ev j * (x i * y j - x j * y i) ^ 2 =
          (ev i * (x i * x i)) * (ev j * (y j * y j)) +
          (ev i * (y i * y i)) * (ev j * (x j * x j)) -
          2 * ((ev i * (x i * y i)) * (ev j * (x j * y j))) := fun i j => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      ring
    have hsum_nonpos : ∑ i : Fin n, ∑ j : Fin n, ev i * ev j * (x i * y j - x j * y i) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · subst hij; rw [sub_self, zero_pow two_ne_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hprod_le i j hij) (sq_nonneg _)
    linarith
