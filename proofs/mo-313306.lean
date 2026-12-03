import OMAStatements.S_mo_313306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let d : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    LinearMap.prod (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ)
  have hsurj : LinearMap.range d = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨((y.1 + y.2) / 2, (y.1 - y.2) / 2), ?_⟩
    ext <;> simp [d] <;> ring
  have hax : Module.finrank ℚ OMA.S_mo_313306.axis = 1 := by
    have : OMA.S_mo_313306.axis = Submodule.span ℚ {((1:ℚ), (0:ℚ))} := by
      ext x
      simp only [OMA.S_mo_313306.axis, LinearMap.mem_ker, LinearMap.snd_apply, Submodule.mem_span_singleton]
      constructor
      · intro h; exact ⟨x.1, by ext <;> simp [h]⟩
      · rintro ⟨a, rfl⟩; simp
    rw [this, finrank_span_singleton]
    simp
  refine ⟨d, by simp [d], by simp [d], by simp [d], by simp [d], ?_, ?_⟩
  · rw [hsurj, top_inf_eq, hax]; norm_num
  · rw [hsurj, hax]
    have : Module.finrank ℚ ((ℚ × ℚ) ⧸ (⊤ : Submodule ℚ (ℚ × ℚ))) = 0 := by
      rw [Submodule.finrank_quotient, finrank_top]; simp
    rw [this]; norm_num

