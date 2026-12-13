import OMAStatements.S_mo_480547
import Mathlib
-- Credit: @pankajarm

namespace OMA.X480547

lemma part1 (f : ℝ →+ ℝ) (hf : Continuous f) (c x : ℝ) : f (c * x) = c * f x := by
  have := map_real_smul f hf c x
  simpa [smul_eq_mul] using this

lemma part2 (f : ℝ →+ ℚ) (hf : Continuous (fun x => (f x : ℝ))) (x : ℝ) : f x = 0 := by
  let g : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp f
  have hg : Continuous g := hf
  have hgx : ∀ t, g t = (f t : ℝ) := fun t => rfl
  have lin : ∀ t, (f t : ℝ) = t * (f 1 : ℝ) := by
    intro t
    have := part1 g hg t 1
    rw [mul_one] at this
    rw [← hgx, ← hgx, this]
  by_cases h1 : (f 1 : ℝ) = 0
  · have := lin x
    rw [h1, mul_zero] at this
    exact_mod_cast this
  · exfalso
    have := lin (Real.sqrt 2 / (f 1 : ℝ))
    rw [div_mul_cancel₀ _ h1] at this
    exact irrational_sqrt_two ⟨f (Real.sqrt 2 / (f 1 : ℝ)), this⟩

theorem sol : type_of% @OMA.S_mo_480547.main := ⟨part1, part2⟩

end OMA.X480547

theorem OMA.solution : type_of% @OMA.S_mo_480547.main := OMA.X480547.sol
