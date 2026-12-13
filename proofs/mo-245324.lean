import OMAStatements.S_mo_245324
import Mathlib
-- Credit: @pankajarm

theorem x202w7_spec (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (F : A)
    (hs : star F = F) (hF : F * F = 1) :
    ((1 / 2 : ℂ) • (1 + F)) * ((1 / 2 : ℂ) • (1 + F)) = ((1 / 2 : ℂ) • (1 + F)) ∧
    ((1 / 2 : ℂ) • (1 - F)) * ((1 / 2 : ℂ) • (1 - F)) = ((1 / 2 : ℂ) • (1 - F)) ∧
    star ((1 / 2 : ℂ) • (1 + F)) = ((1 / 2 : ℂ) • (1 + F)) ∧
    star ((1 / 2 : ℂ) • (1 - F)) = ((1 / 2 : ℂ) • (1 - F)) ∧
    ((1 / 2 : ℂ) • (1 + F)) + ((1 / 2 : ℂ) • (1 - F)) = 1 ∧
    ((1 / 2 : ℂ) • (1 + F)) * ((1 / 2 : ℂ) • (1 - F)) = 0 ∧
    ((1 / 2 : ℂ) • (1 - F)) * ((1 / 2 : ℂ) • (1 + F)) = 0 ∧
    ((1 / 2 : ℂ) • (1 + F)) - ((1 / 2 : ℂ) • (1 - F)) = F ∧
    ∀ a : A, F * a - a * F = (2 : ℂ) • (((1 / 2 : ℂ) • (1 + F)) * a * ((1 / 2 : ℂ) • (1 - F))
      - ((1 / 2 : ℂ) • (1 - F)) * a * ((1 / 2 : ℂ) • (1 + F))) := by
  have hst : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [smul_mul_smul, mul_add, add_mul, mul_one, one_mul, hF]; module
  · simp only [smul_mul_smul, mul_sub, sub_mul, mul_one, one_mul, hF]; module
  · rw [star_smul, hst, star_add, star_one, hs]
  · rw [star_smul, hst, star_sub, star_one, hs]
  · module
  · simp only [smul_mul_smul, mul_add, mul_sub, add_mul, sub_mul, mul_one, one_mul, hF]; module
  · simp only [smul_mul_smul, mul_add, mul_sub, add_mul, sub_mul, mul_one, one_mul, hF]; module
  · module
  · intro a
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, mul_sub, add_mul, sub_mul,
      mul_one, one_mul, mul_assoc, hF]
    simp only [← mul_assoc, hF, one_mul]
    module

theorem OMA.solution : type_of% @OMA.S_mo_245324.main := by
  intro A _ _ _ _ F hs hF
  exact x202w7_spec A F hs hF
