import OMAStatements.S_mo_300516
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_300516.main := by
  intro V _ _ α hadd hsmul hinv hinner
  have hzero : α 0 = 0 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    exact left_eq_add.mp h
  refine ⟨fun c v₁ v₂ w => ⟨?_, ?_⟩, fun c v w₁ w₂ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · show inner ℂ (α (v₁ + v₂)) w = inner ℂ (α v₁) w + inner ℂ (α v₂) w
    rw [hadd, inner_add_left]
  · show inner ℂ (α (c • v₁)) w = c * inner ℂ (α v₁) w
    rw [hsmul, inner_smul_left]
    simp
  · show inner ℂ (α v) (w₁ + w₂) = inner ℂ (α v) w₁ + inner ℂ (α v) w₂
    rw [inner_add_right]
  · show inner ℂ (α v) (c • w₁) = c * inner ℂ (α v) w₁
    rw [inner_smul_right]
  · intro v w
    show inner ℂ (α v) w = inner ℂ (α w) v
    conv_lhs => rw [← hinv w]
    rw [hinner]
  · intro v h
    have h1 : inner ℂ (α v) (α v) = (0 : ℂ) := h (α v)
    rw [inner_self_eq_zero] at h1
    rw [← hinv v, h1, hzero]
  · intro V₁ V₂ _ _ _ _ J p
    simp only [J]
    ext <;> simp [smul_smul]
