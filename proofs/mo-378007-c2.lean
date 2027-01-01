import OMAStatements.S_mo_378007_c2
import Mathlib.Data.Complex.BigOperators
import Mathlib.Logic.Function.Iterate

open OMA.S_mo_378007_c2

theorem OMA.solution : type_of% @OMA.S_mo_378007_c2.main := by
  intro G I _ _ _ χ hχ basis p a
  have diagonal (b : I → ℂ) :
      update p (synth χ b) = synth χ (fun i => multiplier χ p i * b i) := by
    funext x
    unfold update synth multiplier
    simp only [Finset.mul_sum, Finset.sum_mul, hχ]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro y _
    ac_rfl
  have inverse_step (ha : ∀ i, multiplier χ p i = 0 → a i = 0) :
      update p (synth χ (fun i => a i / multiplier χ p i)) = synth χ a := by
    rw [diagonal]
    apply congrArg (synth χ)
    funext i
    by_cases hi : multiplier χ p i = 0
    · simp [hi, ha i hi]
    · exact mul_div_cancel₀ _ hi
  refine ⟨?_, ⟨?_, fun h => ⟨_, inverse_step h⟩⟩, inverse_step⟩
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, diagonal]
      simp only [pow_succ', mul_assoc]
  · rintro ⟨f, hf⟩ i hi
    obtain ⟨b, rfl⟩ := basis.2 f
    rw [diagonal] at hf
    have he := congrFun (basis.1 hf) i
    simpa [hi] using he.symm
