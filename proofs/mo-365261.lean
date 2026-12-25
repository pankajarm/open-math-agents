import OMAStatements.S_mo_365261

namespace OMA.S_mo_365261.Sol4
open Matrix OMA.S_mo_365261

theorem J_mul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ) (i k : Fin N) :
    (Jalt N * M) i k = (-1) ^ (i : ℕ) * M i.rev k := by
  simp [Matrix.mul_apply, Jalt, ite_mul]

theorem mul_Jt {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ) (i k : Fin N) :
    (M * (Jalt N).transpose) i k = M i k.rev * (-1) ^ (k : ℕ) := by
  simp [Matrix.mul_apply, Jalt, mul_ite]

theorem sq1 (n : ℕ) : (-1 : ℚ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_pow]; norm_num

theorem sgrev {N : ℕ} (i : Fin N) : (-1 : ℚ) ^ (i : ℕ) * (-1) ^ (i.rev : ℕ) = (-1) ^ (N - 1) := by
  rw [← pow_add]; congr 1; simp [Fin.val_rev]; omega

theorem s_apply {N : ℕ} (X : Matrix (Fin N) (Fin N) ℚ) (i k : Fin N) :
    s X i k = -((-1) ^ (i : ℕ) * X k.rev i.rev * (-1) ^ (k : ℕ)) := by
  simp only [s, Matrix.neg_apply, mul_Jt, J_mul, Matrix.transpose_apply]

theorem JtJ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ) : (Jalt N).transpose * (Jalt N * M) = M := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, J_mul]
  simp only [Jalt, Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i.rev]
  · simp [Fin.rev_rev]; rw [← mul_assoc, sq1, one_mul]
  · intro b _ hb; rw [if_neg]; intro h; apply hb; rw [h, Fin.rev_rev]
  · simp

theorem s_single {N : ℕ} (a b : Fin N) :
    s (Matrix.single a b (1 : ℚ)) = (-((-1 : ℚ) ^ (b.rev : ℕ) * (-1) ^ (a.rev : ℕ))) • Matrix.single b.rev a.rev (1 : ℚ) := by
  ext x y
  rw [s_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases h : a = y.rev ∧ b = x.rev
  · obtain ⟨rfl, rfl⟩ := h
    simp [Fin.rev_rev]
  · rw [if_neg h, if_neg]
    · simp
    · rintro ⟨h1, h2⟩; apply h; subst h1 h2; simp [Fin.rev_rev]

end OMA.S_mo_365261.Sol4
open OMA.S_mo_365261.Sol4 Matrix OMA.S_mo_365261

theorem OMA.solution : type_of% @OMA.S_mo_365261.main := by
  intro N hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    simp only [s, Matrix.transpose_sub, Matrix.transpose_mul, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc, JtJ]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  · intro X
    ext i k
    rw [s_apply, s_apply, Fin.rev_rev, Fin.rev_rev]
    have h1 := sgrev i
    have h2 := sgrev k
    have : (-1 : ℚ) ^ (N - 1) * (-1) ^ (N - 1) = 1 := sq1 _
    linear_combination (X i k * ((-1) ^ (k : ℕ) * (-1) ^ (k.rev : ℕ))) * h1 + (X i k * (-1) ^ (N - 1)) * h2 + X i k * this
  · intro i _
    rw [s_single, Fin.rev_rev, sgrev]
    congr 1
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simp [pow_succ]
  · constructor
    · rintro ⟨i, j, _, hj, _⟩
      have := congrArg Fin.val hj
      simp [Fin.val_rev] at this
      exact ⟨j, by omega⟩
    · rintro ⟨n, rfl⟩
      refine ⟨⟨0, by omega⟩, ⟨n, by omega⟩, ?_, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · ext; simp [Fin.val_rev]; omega
      · intro h; have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
  · intro i m hm him
    have hi : i.rev ≠ i := by
      intro h; apply him
      have h1 := congrArg Fin.val h
      have h2 := congrArg Fin.val hm
      simp [Fin.val_rev] at h1 h2; ext; omega
    rw [s_single, ← hm]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne (h := hi), smul_zero, sub_zero]
    intro h
    have := congrFun (congrFun h i) i.rev
    simp at this
