import OMAStatements.S_mo_337233
import Mathlib

-- Credit: @pankajarm

open Matrix

namespace OMA337233

abbrev Mt : Type := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

instance instMtLie : LieRing Mt := OMA.S_mo_337233.instMatLieRing 2

def E1 : Mt := Matrix.fromBlocks !![0, 0; 1, 0] !![-2, 0; 0, 1] !![-1, 0; 0, -2] !![0, -1; 0, 0]
def H1 : Mt := Matrix.fromBlocks !![1, 0; 0, -1] !![0, -2; -2, 0] !![0, -2; -2, 0] !![-1, 0; 0, 1]
def F1 : Mt := Matrix.fromBlocks !![0, 2; 0, 0] !![-2, 0; 0, -3] !![-3, 0; 0, 2] !![0, 0; -2, 0]

lemma lieHE : ⁅H1, E1⁆ = (2 : ℂ) • E1 := by
  rw [Ring.lie_def]
  simp only [E1, H1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  simp
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  simp
  norm_num

lemma lieHF : ⁅H1, F1⁆ = (-2 : ℂ) • F1 := by
  rw [Ring.lie_def]
  simp only [F1, H1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  simp
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  simp
  norm_num

lemma lieEF : ⁅E1, F1⁆ = (2 : ℂ) • H1 := by
  rw [Ring.lie_def]
  simp only [F1, H1, E1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul]
  simp
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  simp
  norm_num


lemma sp_tac (X : Mt) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (hX : X = Matrix.fromBlocks A B C D)
    (h1 : Cᵀ = C) (h2 : -Aᵀ = D) (h3 : Dᵀ = -A) (h4 : Bᵀ = B) :
    X ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  unfold Matrix.IsSkewAdjoint Matrix.IsAdjointPair
  subst hX
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, zero_add, add_zero, neg_neg]
  rw [Matrix.fromBlocks_inj]
  simp only [neg_zero, zero_add, add_zero]
  exact ⟨h1, h2, h3, by rw [h4]⟩

lemma E1_sp : E1 ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  refine sp_tac _ _ _ _ _ rfl ?_ ?_ ?_ ?_ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

lemma H1_sp : H1 ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  refine sp_tac _ _ _ _ _ rfl ?_ ?_ ?_ ?_ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

lemma F1_sp : F1 ∈ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  refine sp_tac _ _ _ _ _ rfl ?_ ?_ ?_ ?_ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp)

lemma trE : Matrix.trace (OMA.S_mo_337233.centerGen 2 * E1) = 0 := by
  simp [OMA.S_mo_337233.centerGen, E1, Matrix.fromBlocks_multiply, Matrix.trace,
    Fintype.sum_sum_type, Fin.sum_univ_two]

lemma trH : Matrix.trace (OMA.S_mo_337233.centerGen 2 * H1) = 0 := by
  simp [OMA.S_mo_337233.centerGen, H1, Matrix.fromBlocks_multiply, Matrix.trace,
    Fintype.sum_sum_type, Fin.sum_univ_two]

lemma trF : Matrix.trace (OMA.S_mo_337233.centerGen 2 * F1) = 0 := by
  simp [OMA.S_mo_337233.centerGen, F1, Matrix.fromBlocks_multiply, Matrix.trace,
    Fintype.sum_sum_type, Fin.sum_univ_two]

def L : LieSubalgebra ℂ Mt where
  carrier := {X | ∃ a b c : ℂ, X = a • E1 + b • H1 + c • F1}
  add_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨a + a', b + b', c + c', by module⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  smul_mem' := by
    rintro t _ ⟨a, b, c, rfl⟩
    exact ⟨t * a, t * b, t * c, by module⟩
  lie_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    refine ⟨2 * (b * a' - a * b'), 2 * (a * c' - c * a'), 2 * (c * b' - b * c'), ?_⟩
    have hEH : ⁅E1, H1⁆ = (-2 : ℂ) • E1 := by rw [← lie_skew, lieHE]; module
    have hFH : ⁅F1, H1⁆ = (2 : ℂ) • F1 := by rw [← lie_skew, lieHF]; module
    have hFE : ⁅F1, E1⁆ = (-2 : ℂ) • H1 := by rw [← lie_skew, lieEF]; module
    simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, lieHE, lieHF, lieEF, hEH, hFH, hFE]
    module

lemma L_le : L ≤ LieAlgebra.Symplectic.sp (Fin 2) ℂ := by
  rintro _ ⟨a, b, c, rfl⟩
  exact add_mem (add_mem (Submodule.smul_mem _ a E1_sp) (Submodule.smul_mem _ b H1_sp))
    (Submodule.smul_mem _ c F1_sp)

lemma L_tr : ∀ X ∈ L, Matrix.trace (OMA.S_mo_337233.centerGen 2 * X) = 0 := by
  rintro _ ⟨a, b, c, rfl⟩
  simp [mul_add, Matrix.trace_add, Matrix.trace_smul, trE, trH, trF]


def wv : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim ![0, 1] ![1, 0]

lemma E1_mulVec (v : Fin 2 ⊕ Fin 2 → ℂ) : E1 *ᵥ v =
    Sum.elim ![-2 * v (Sum.inr 0), v (Sum.inl 0) + v (Sum.inr 1)]
      ![-(v (Sum.inl 0)) - v (Sum.inr 1), -2 * v (Sum.inl 1)] := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [E1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks] <;> ring

lemma F1_mulVec (v : Fin 2 ⊕ Fin 2 → ℂ) : F1 *ᵥ v =
    Sum.elim ![2 * v (Sum.inl 1) - 2 * v (Sum.inr 0), -3 * v (Sum.inr 1)]
      ![-3 * v (Sum.inl 0), 2 * v (Sum.inl 1) - 2 * v (Sum.inr 0)] := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [F1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.fromBlocks] <;> ring

lemma irr : OMA.S_mo_337233.IsIrreducibleAction L := by
  intro W hW
  have hE : ∀ v ∈ W, E1 *ᵥ v ∈ W := hW _ ⟨1, 0, 0, by simp⟩
  have hF : ∀ v ∈ W, F1 *ᵥ v ∈ W := hW _ ⟨0, 0, 1, by simp⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hw : wv ∈ W := by
    by_cases ha : v (Sum.inr 1) - v (Sum.inl 0) = 0
    · have hx : v (Sum.inr 1) = v (Sum.inl 0) := by linear_combination ha
      by_cases hb : v (Sum.inr 0) - v (Sum.inl 1) = 0
      · have hy : v (Sum.inr 0) = v (Sum.inl 1) := by linear_combination hb
        by_cases hc : v (Sum.inl 0) = 0
        · have h1 : v (Sum.inl 1) ≠ 0 := by
            intro h1
            apply hv0
            funext i
            rcases i with i | i <;> fin_cases i
            · exact hc
            · exact h1
            · simp only [Pi.zero_apply]; rw [← h1, ← hy]; rfl
            · simp only [Pi.zero_apply]; rw [← hc, ← hx]; rfl
          have := W.smul_mem (1 / v (Sum.inl 1)) hv
          convert this using 1
          funext i
          rcases i with i | i <;> fin_cases i <;>
            simp only [wv, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr] <;>
            simp [hx, hy, hc, h1]
        · have := W.smul_mem (1 / (-3 * v (Sum.inl 0))) (hF _ hv)
          convert this using 1
          funext i
          rcases i with i | i <;> fin_cases i <;>
            simp only [wv, F1_mulVec, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr] <;>
            simp [hx, hy] <;> field_simp
      · have hb' : v (Sum.inr 0) - v (Sum.inl 1) ≠ 0 := hb
        have := W.smul_mem (1 / (6 * (v (Sum.inr 0) - v (Sum.inl 1)))) (hF _ (hF _ hv))
        convert this using 1
        funext i
        rcases i with i | i <;> fin_cases i <;>
          simp only [wv, F1_mulVec, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr] <;>
          simp [hx] <;> field_simp <;> ring
    · have ha' : v (Sum.inr 1) - v (Sum.inl 0) ≠ 0 := ha
      have := W.smul_mem (1 / (18 * (v (Sum.inr 1) - v (Sum.inl 0)))) (hF _ (hF _ (hF _ hv)))
      convert this using 1
      funext i
      rcases i with i | i <;> fin_cases i <;>
        simp only [wv, F1_mulVec, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr] <;>
        simp <;> field_simp <;> ring
  rw [eq_top_iff]
  intro u _
  have key : u = ((u (Sum.inl 1) + u (Sum.inr 0)) / 2) • wv
      + (-(u (Sum.inl 0) + u (Sum.inr 1)) / 4) • (E1 *ᵥ wv)
      + ((u (Sum.inr 0) - u (Sum.inl 1)) / 8) • (E1 *ᵥ (E1 *ᵥ wv))
      + ((u (Sum.inr 1) - u (Sum.inl 0)) / 16) • (E1 *ᵥ (E1 *ᵥ (E1 *ᵥ wv))) := by
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [wv, E1_mulVec] <;> ring
  rw [key]
  have h1 := hE _ hw
  have h2 := hE _ h1
  have h3 := hE _ h2
  exact add_mem (add_mem (add_mem (W.smul_mem _ hw) (W.smul_mem _ h1)) (W.smul_mem _ h2))
    (W.smul_mem _ h3)

end OMA337233

theorem OMA.solution : type_of% @OMA.S_mo_337233.main :=
  ⟨2, OMA337233.L, by norm_num, OMA337233.L_le, OMA337233.L_tr, OMA337233.irr⟩
