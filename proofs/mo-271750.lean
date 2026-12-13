import OMAStatements.S_mo_271750
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic

open OMA.S_mo_271750

lemma W14_sympForm_expand (u v : Fin 4 → ℂ) :
    sympForm u v = u 0 * v 3 + u 1 * v 2 - u 2 * v 1 - u 3 * v 0 := by
  simp [sympForm, sympJ, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_271750.main := by
  have hexp := W14_sympForm_expand
  have halt : ∀ u : Fin 4 → ℂ, sympForm u u = 0 := by
    intro u; rw [hexp]; ring
  have hnd : ∀ u : Fin 4 → ℂ, (∀ v : Fin 4 → ℂ, sympForm u v = 0) → u = 0 := by
    intro u h
    have h0 := h (Pi.single 0 1)
    have h1 := h (Pi.single 1 1)
    have h2 := h (Pi.single 2 1)
    have h3 := h (Pi.single 3 1)
    simp [hexp] at h0 h1 h2 h3
    funext i; fin_cases i <;> simp_all
  have hskew : ∀ u v, sympForm u v = - sympForm v u := by
    intro u v; rw [hexp, hexp]; ring
  let B : LinearMap.BilinForm ℂ (Fin 4 → ℂ) := Matrix.toBilin' sympJ
  have hB : ∀ u v, B u v = sympForm u v := by
    intro u v; simp [B, Matrix.toBilin'_apply', sympForm]
  have hOrth : ∀ V, sympOrth V = B.orthogonal V := by
    intro V; ext v
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    simp only [hB]
    rfl
  have hBnd : B.Nondegenerate := by
    refine ⟨fun u h => hnd u (fun v => by rw [← hB]; exact h v), fun u h => hnd u (fun v => ?_)⟩
    have := h v
    rw [hB, hskew] at this
    simpa using this
  have hBrefl : B.IsRefl := by
    intro u v h; rw [hB] at h ⊢; rw [hskew, h, neg_zero]
  refine ⟨?_, ?_, halt, hnd, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ, Matrix.mul_apply, Fin.sum_univ_four]
  · intro V
    constructor
    · rw [hOrth, LinearMap.BilinForm.finrank_orthogonal hBnd]
      have := Submodule.finrank_le V
      simp only [Module.finrank_fin_fun] at this ⊢
      omega
    · rw [hOrth, hOrth, LinearMap.BilinForm.orthogonal_orthogonal hBnd hBrefl]
  · ext v
    constructor
    · intro h
      have h0 := h (Pi.single 0 1) (Submodule.subset_span (by simp))
      have h1 := h (Pi.single 1 1) (Submodule.subset_span (by simp))
      simp [hexp] at h0 h1
      rw [Submodule.mem_span_pair]
      refine ⟨v 0, v 1, ?_⟩
      funext i; fin_cases i <;> simp [h0, h1]
    · intro hv u hu
      rw [Submodule.mem_span_pair] at hv hu
      obtain ⟨a, b, rfl⟩ := hu
      obtain ⟨c, d, rfl⟩ := hv
      rw [hexp]
      simp
