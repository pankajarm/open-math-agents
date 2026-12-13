import OMAStatements.S_mo_439189
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

namespace X215w2A

theorem projP {A : Type} [Ring A] [Algebra ℂ A] (j : A) (hj : j * j = -1) (s : ℂ) (hs : s * s = -1) :
    ((2 : ℂ)⁻¹ • (1 - s • j)) * ((2 : ℂ)⁻¹ • (1 - s • j)) = (2 : ℂ)⁻¹ • (1 - s • j) := by
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hj, smul_smul]
  have hs2 : s ^ 2 = -1 := by rw [sq, hs]
  match_scalars <;> first | ring1 | (ring_nf; simp only [hs2]; ring1)

theorem projQ {A : Type} [Ring A] [Algebra ℂ A] (j : A) (hj : j * j = -1) (s : ℂ) (hs : s * s = -1) :
    ((2 : ℂ)⁻¹ • (1 - s • j)) * ((2 : ℂ)⁻¹ • (1 - (-s) • j)) = 0 := by
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hj, smul_smul]
  have hs2 : s ^ 2 = -1 := by rw [sq, hs]
  match_scalars <;> first | ring1 | (ring_nf; simp only [hs2]; ring1)

theorem eigP {A : Type} [Ring A] [Algebra ℂ A] (j : A) (hj : j * j = -1) (s : ℂ) (hs : s * s = -1) :
    j * ((2 : ℂ)⁻¹ • (1 - s • j)) = s • ((2 : ℂ)⁻¹ • (1 - s • j)) := by
  have hs2 : s ^ 2 = -1 := by rw [sq, hs]
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hj, smul_smul]
  match_scalars <;> first | ring1 | (ring_nf; simp only [hs2]; ring1)

theorem commP {A : Type} [Ring A] [Algebra ℂ A] (j g : A) (h : g * j = j * g) (s : ℂ) :
    g * ((2 : ℂ)⁻¹ • (1 - s • j)) = ((2 : ℂ)⁻¹ • (1 - s • j)) * g := by
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]

end X215w2A

open X215w2A in
theorem OMA.solution : type_of% @OMA.S_mo_439189.main := by
  intro V _ _ J hJ Jc Pplus Pminus
  have hJc : Jc * Jc = -1 := by
    show (J.baseChange ℂ).comp (J.baseChange ℂ) = -LinearMap.id
    rw [← LinearMap.baseChange_comp, hJ, LinearMap.baseChange_neg, LinearMap.baseChange_id]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hnI : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, hI]
  have hPm : Pminus = (2 : ℂ)⁻¹ • (1 - (-Complex.I) • Jc) := by
    show (2 : ℂ)⁻¹ • (LinearMap.id + Complex.I • Jc) = _
    rw [← Module.End.one_eq_id]; module
  have hPp : Pplus = (2 : ℂ)⁻¹ • (1 - Complex.I • Jc) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hJc
  · show Pplus * Pplus = Pplus
    rw [hPp]; exact projP Jc hJc _ hI
  · show Pminus * Pminus = Pminus
    rw [hPm]; exact projP Jc hJc _ hnI
  · rw [hPm, hPp]; show _ = (1 : Module.End ℂ (ℂ ⊗[ℝ] V)); module
  · show Pplus * Pminus = 0
    rw [hPm, hPp]; exact projQ Jc hJc _ hI
  · show Jc * Pplus = _
    rw [hPp]; exact eigP Jc hJc _ hI
  · show Jc * Pminus = _
    rw [hPm]; exact eigP Jc hJc _ hnI
  · intro g hg
    have hc : g.baseChange ℂ * Jc = Jc * g.baseChange ℂ := by
      show (g.baseChange ℂ).comp (J.baseChange ℂ) = (J.baseChange ℂ).comp (g.baseChange ℂ)
      rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hg]
    exact ⟨by rw [hPp]; exact commP Jc _ hc _, by rw [hPm]; exact commP Jc _ hc _⟩
