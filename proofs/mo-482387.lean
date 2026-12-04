import OMAStatements.S_mo_482387
import Mathlib

theorem OMA.W285.memsl (A : Matrix (Fin 2) (Fin 2) ℂ) (h : A.trace = 0) :
    A ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := by
  show A ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)
  simpa using h

theorem OMA.W285.trsl (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : A.val.trace = 0 := by
  have h : A.val ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ) := A.2
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_482387.main := by
  refine ⟨?_, ?_⟩
  · intro W hW
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    let E : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
      ⟨!![0, 1; 0, 0], OMA.W285.memsl _ (by simp [Matrix.trace])⟩
    let F : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
      ⟨!![0, 0; 1, 0], OMA.W285.memsl _ (by simp [Matrix.trace])⟩
    have hE : ∀ x : Fin 2 → ℂ, E.val.mulVec x = ![x 1, 0] := by
      intro x; ext i; fin_cases i <;> simp [E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hF : ∀ x : Fin 2 → ℂ, F.val.mulVec x = ![0, x 0] := by
      intro x; ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have e0 : (![1, 0] : Fin 2 → ℂ) ∈ W ∧ (![0, 1] : Fin 2 → ℂ) ∈ W := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1; apply hv0; ext i; fin_cases i <;> simp [h0, h1]
        have a : (![1, 0] : Fin 2 → ℂ) ∈ W := by
          have := W.smul_mem (v 1)⁻¹ (hW E v hvW)
          rw [hE] at this
          convert this using 1
          ext i; fin_cases i <;> simp [h1]
        refine ⟨a, ?_⟩
        have := hW F _ a
        rw [hF] at this
        simpa using this
      · have b : (![0, 1] : Fin 2 → ℂ) ∈ W := by
          have := W.smul_mem (v 0)⁻¹ (hW F v hvW)
          rw [hF] at this
          convert this using 1
          ext i; fin_cases i <;> simp [h0]
        refine ⟨?_, b⟩
        have := hW E _ b
        rw [hE] at this
        simpa using this
    rw [eq_top_iff]
    intro x _
    have : x = x 0 • (![1, 0] : Fin 2 → ℂ) + x 1 • (![0, 1] : Fin 2 → ℂ) := by
      ext i; fin_cases i <;> simp
    rw [this]
    exact W.add_mem (W.smul_mem _ e0.1) (W.smul_mem _ e0.2)
  · intro hs
    obtain ⟨A, hA⟩ := hs LinearMap.id
    have h1 : A.val = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_one]; exact hA
    have := OMA.W285.trsl A
    rw [h1, Matrix.trace_one] at this
    norm_num at this

