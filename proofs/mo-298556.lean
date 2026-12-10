import OMAStatements.S_mo_298556
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_298556.main := by
  intro Ω m μ _ ℱ X hX hint hle
  intro A
  have hsm : ∀ i n, i ≤ n → StronglyMeasurable[ℱ n]
      (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) := by
    intro i n hin
    exact (stronglyMeasurable_condExp.mono (ℱ.mono hin)).sub
      (continuous_abs.comp_stronglyMeasurable (stronglyMeasurable_condExp.mono (ℱ.mono hin)))
  have hint_term : ∀ i, Integrable
      (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) μ :=
    fun i => integrable_condExp.sub integrable_condExp.abs
  have hAsm : ∀ n, StronglyMeasurable[ℱ n] (A n) := by
    intro n
    exact Finset.stronglyMeasurable_sum _ fun i hi =>
      hsm i n (le_of_lt (Finset.mem_range.1 hi))
  have hAsm' : ∀ n, StronglyMeasurable[ℱ n] (A (n + 1)) := by
    intro n
    exact Finset.stronglyMeasurable_sum _ fun i hi =>
      hsm i n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hAint : ∀ n, Integrable (A n) μ := fun n =>
    integrable_finsetSum' _ fun i _ => hint_term i
  have hAsucc : ∀ n, A (n + 1) = A n +
      (μ[(fun ω => |X (n + 1) ω|) | ℱ n] - |μ[X (n + 1) | ℱ n]|) := by
    intro n
    simp only [A, Finset.sum_range_succ]
  refine ⟨?_, ?_, martingale_martingalePart hX hint⟩
  · refine supermartingale_nat ?_ ?_ ?_
    · intro n
      exact (continuous_abs.comp_stronglyMeasurable (hX n)).sub (hAsm n)
    · intro n
      exact (hint n).abs.sub (hAint n)
    · intro n
      have h1 : μ[(fun ω => |X (n + 1) ω|) - A (n + 1) | ℱ n] =ᵐ[μ]
          μ[(fun ω => |X (n + 1) ω|) | ℱ n] - A (n + 1) := by
        refine (condExp_sub (hint (n + 1)).abs (hAint (n + 1)) _).trans ?_
        rw [condExp_of_stronglyMeasurable (ℱ.le n) (hAsm' n) (hAint (n + 1))]
      filter_upwards [h1, hle n] with ω h1ω hω
      rw [h1ω, hAsucc n]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.abs_apply] at hω ⊢
      linarith
  · have hmono : ∀ n, ∀ᵐ ω ∂μ, A n ω ≤ A (n + 1) ω := by
      intro n
      filter_upwards [abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ n) (X (n + 1))] with ω hω
      have e : (|X (n + 1)|) = (fun ω => |X (n + 1) ω|) := by funext ω; simp
      rw [e] at hω
      rw [hAsucc n]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.abs_apply] at hω ⊢
      linarith
    rw [← ae_all_iff] at hmono
    filter_upwards [hmono] with ω hω
    exact monotone_nat_of_le_succ hω

