import OMAStatements.S_mo_207853
import Mathlib

-- Credit: @pankajarm

theorem OMA.x202w5_adj {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (d δ : H →ₗ[ℂ] H) (h : ∀ x y : H, inner ℂ (d x) y = inner ℂ x (δ y)) (u y : H) :
    inner ℂ (δ u) y = inner ℂ u (d y) := by
  rw [← inner_conj_symm, ← h, inner_conj_symm]

theorem OMA.x202w5_form {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (d δ : H →ₗ[ℂ] H) (h : ∀ x y : H, inner ℂ (d x) y = inner ℂ x (δ y)) (x y : H) :
    inner ℂ ((d.comp δ + δ.comp d) x) y = inner ℂ (δ x) (δ y) + inner ℂ (d x) (d y) := by
  simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left]
  rw [h (δ x) y, OMA.x202w5_adj d δ h (d x) y]

theorem OMA.solution : type_of% @OMA.S_mo_207853.main := by
  intro H _ _ d δ h lap
  have hf : ∀ x y, inner ℂ (lap x) y = inner ℂ (δ x) (δ y) + inner ℂ (d x) (d y) :=
    OMA.x202w5_form d δ h
  have hre : ∀ x, (inner ℂ (lap x) x).re = ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 := by
    intro x
    rw [hf, Complex.add_re, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    norm_cast
  refine ⟨fun x y => ?_, fun x => ⟨hre x, by rw [hre]; positivity⟩, fun x => ⟨fun h0 => ?_, ?_⟩⟩
  · rw [hf]
    simp only [lap, LinearMap.add_apply, LinearMap.comp_apply, inner_add_right]
    rw [← h x (d y), ← OMA.x202w5_adj d δ h x (δ y)]
  · have e := hre x
    rw [h0, inner_zero_left, Complex.zero_re] at e
    have a : ‖δ x‖ = 0 := by nlinarith [norm_nonneg (δ x), norm_nonneg (d x)]
    have b : ‖d x‖ = 0 := by nlinarith [norm_nonneg (δ x), norm_nonneg (d x)]
    exact ⟨norm_eq_zero.mp b, norm_eq_zero.mp a⟩
  · rintro ⟨h1, h2⟩
    simp [lap, h1, h2]
