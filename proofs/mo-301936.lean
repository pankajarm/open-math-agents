import OMAStatements.S_mo_301936
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_301936.main := by
  intro G H _ _ θ h θ'
  have hθ' : ∀ x, θ' x = h * θ x * h⁻¹ := fun x => rfl
  have hker : θ'.ker = θ.ker := by
    ext x
    simp only [MonoidHom.mem_ker, hθ']
    constructor
    · intro hx
      have : θ x = h⁻¹ * (h * θ x * h⁻¹) * h := by group
      rw [this, hx]; group
    · intro hx; rw [hx]; group
  refine ⟨hker, ?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_one, injective_iff_map_eq_one]
    constructor
    · intro H1 a ha
      apply H1 a
      rw [hθ', ha]; group
    · intro H1 a ha
      apply H1 a
      have : a ∈ θ'.ker := ha
      rw [hker] at this
      exact this
  · apply Abelianization.hom_ext
    ext x
    simp only [MonoidHom.comp_apply, Abelianization.map_of, hθ', map_mul, map_inv]
    rw [mul_comm (Abelianization.of h)]
    group
  · intro K _ ρ x
    rw [hθ']; simp [map_mul, map_inv]
  · intro g
    ext x
    simp [MulAut.conj_apply, map_mul, map_inv]
