import OMAStatements.S_mo_331719
import Mathlib

theorem OMA.W274.hd (s : ℂ) :
    HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 + s * z.1 ^ 2))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
  have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 :=
    hasFDerivAt_snd
  have h3 := (h1.pow 2).const_mul s
  have h4 := h1.prodMk (h2.add h3)
  refine h4.congr_fderiv ?_
  ext v <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  intro F φ
  have eF : F = fun z : ℂ × ℂ => (z.1, z.2 + 1 * z.1 ^ 2) := by
    funext z; simp [F]
  have eφ : φ = fun z : ℂ × ℂ => (z.1, z.2 + (-1) * z.1 ^ 2) := by
    funext z; simp [φ, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; simp only [F]; fun_prop
  · intro z; simp only [φ]; fun_prop
  · simp [F]
  · simp [φ]
  · rw [eF]; exact (OMA.W274.hd 1).fderiv
  · rw [eφ]; exact (OMA.W274.hd (-1)).fderiv
  · intro z; simp [F, φ]
