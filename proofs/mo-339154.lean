import OMAStatements.S_mo_339154
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_339154

lemma one_mem_scalar_x214 (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ scalarMat n :=
  Submodule.subset_span rfl

lemma scalar_le_sym_x214 (n : ℕ) : scalarMat n ≤ symMat n := by
  rw [scalarMat, Submodule.span_le, Set.singleton_subset_iff]
  exact Matrix.transpose_one

lemma traceless_le_sym_x214 (n : ℕ) : tracelessSym n ≤ symMat n := fun _ h => h.1

lemma mem_scalar_x214 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A ∈ scalarMat n) :
    ∃ c : ℝ, c • (1 : Matrix (Fin n) (Fin n) ℝ) = A :=
  Submodule.mem_span_singleton.mp h

theorem OMA.solution : type_of% @OMA.S_mo_339154.main := by
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm (sup_le (scalar_le_sym_x214 n) (traceless_le_sym_x214 n))
    intro A hA
    have hA' : A.transpose = A := hA
    rw [Submodule.mem_sup]
    refine ⟨(A.trace / n) • 1, Submodule.smul_mem _ _ (one_mem_scalar_x214 n),
      A - (A.trace / n) • 1, ⟨?_, ?_⟩, by abel⟩
    · rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA']
    · rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
      simp only [Fintype.card_fin, smul_eq_mul]
      field_simp
      ring
  · rw [eq_bot_iff]
    rintro A ⟨h1, h2⟩
    obtain ⟨c, rfl⟩ := mem_scalar_x214 h1
    have ht := h2.2
    rw [Matrix.trace_smul, Matrix.trace_one] at ht
    simp only [Fintype.card_fin, smul_eq_mul, mul_eq_zero, hn0, or_false] at ht
    rw [Submodule.mem_bot, ht, zero_smul]
  · intro h
    have h1 := one_mem_scalar_x214 n
    rw [h, Submodule.mem_bot] at h1
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact one_ne_zero h1
  · intro h
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i.val + j.val = 1 then 1 else 0
    have hE : E ∈ tracelessSym n := by
      refine ⟨?_, ?_⟩
      · ext i j
        simp [E, add_comm]
      · show ∑ i, E i i = 0
        apply Finset.sum_eq_zero
        intro i _
        simp only [E, Matrix.of_apply]
        rw [if_neg (by omega)]
    rw [h, Submodule.mem_bot] at hE
    have := congrFun (congrFun hE ⟨0, by omega⟩) ⟨1, by omega⟩
    simp [E] at this
  · intro Q
    have hQ : Q.1 * Q.1.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.2
    have hQ' : Q.1.transpose * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
    have hsym : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = A →
        (Q.1 * A * Q.1.transpose).transpose = Q.1 * A * Q.1.transpose := by
      intro A hA
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
        Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨c, rfl⟩ := mem_scalar_x214 hA
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ]
      exact Submodule.smul_mem _ _ (one_mem_scalar_x214 n)
    · intro A hA
      refine ⟨hsym A hA.1, ?_⟩
      rw [Matrix.trace_mul_cycle, hQ', Matrix.one_mul]
      exact hA.2
    · intro A hA
      exact hsym A hA
