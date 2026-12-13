import OMAStatements.S_mo_393712
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_393712.main := by
  intro G _ _ v hv k ξ η
  have hterm : ∀ l : G, star (OMA.S_mo_393712.twistedLeftReg v k ξ l) *
      OMA.S_mo_393712.twistedLeftReg v k η l = star (ξ (k⁻¹ * l)) * η (k⁻¹ * l) := by
    intro l
    simp only [OMA.S_mo_393712.twistedLeftReg, star_mul']
    have h1 : star (v (l⁻¹, k)) * v (l⁻¹, k) = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hv]
      simp
    calc star (v (l⁻¹, k)) * star (ξ (k⁻¹ * l)) * (v (l⁻¹, k) * η (k⁻¹ * l))
        = (star (v (l⁻¹, k)) * v (l⁻¹, k)) * (star (ξ (k⁻¹ * l)) * η (k⁻¹ * l)) := by ring
      _ = star (ξ (k⁻¹ * l)) * η (k⁻¹ * l) := by rw [h1, one_mul]
  simp only [hterm]
  exact Fintype.sum_equiv (Equiv.mulLeft k⁻¹) _ _ (fun l => rfl)
