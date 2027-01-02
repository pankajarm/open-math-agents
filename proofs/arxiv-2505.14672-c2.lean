import OMAStatements.S_arxiv_2505_14672_c2
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

open OMA.S_arxiv_2505_14672_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_14672_c2.main := by
  intro F _ r u v w hr h1 hu hv hw
  have h2 : 1-r ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h3 : r-1 ≠ 0 := sub_ne_zero.mpr h1
  have h4 := mul_ne_zero hr h3
  let A : Triple F := (u/(1-r), v/(r*(r-1)), w/r)
  have ev : param A 1 r = (u,v,w) := by
    simp only [A, param, mul_one, mul_assoc, div_mul_cancel₀ _ h2,
      div_mul_cancel₀ _ h4, div_mul_cancel₀ _ hr]
  have inj : Function.Injective (fun B : Triple F => param B 1 r) := by
    intro B C h
    simp only [param, Prod.mk.injEq, mul_one, mul_assoc] at h
    exact Prod.ext (mul_right_cancel₀ h2 h.1)
      (Prod.ext (mul_right_cancel₀ h4 h.2.1) (mul_right_cancel₀ hr h.2.2))
  refine ⟨A, fun B => ⟨fun e => inj (e.trans ev.symm), fun e => e.symm ▸ ev⟩,
    fun D h => inj (show param D 1 r = param (0,0,0) 1 r by rw [h]; simp [param]), ?_, ?_⟩
  · have a : A.1 ≠ 0 := div_ne_zero hu h2
    have b : A.2.1 ≠ 0 := div_ne_zero hv h4
    have c : A.2.2 ≠ 0 := div_ne_zero hw hr
    intro s t h
    simp only [param, Prod.mk.injEq] at h
    rcases mul_eq_zero.mp h.2.2 with e|e
    · have hs := (mul_eq_zero.mp e).resolve_left c
      have ht := h.2.1
      rw [hs, sub_zero] at ht
      exact ⟨hs, by by_contra k; exact mul_ne_zero (mul_ne_zero b k) k ht⟩
    · have hs := h.1
      rw [e, sub_zero] at hs
      exact ⟨by by_contra k; exact mul_ne_zero (mul_ne_zero a k) k hs,e⟩
  · intro s t z
    dsimp [onConic, param]
    ring
