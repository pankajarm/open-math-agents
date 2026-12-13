import OMAStatements.S_mo_252872
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.mo252872_part1 {R : Type*} [CommRing R] (X : ℕ → R) (n : ℕ) :
    X n ^ 2 - X 0 ^ 2 =
      2 * ∑ k ∈ Finset.range n, X k * (X (k + 1) - X k) +
        ∑ k ∈ Finset.range n, (X (k + 1) - X k) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linear_combination ih

theorem OMA.mo252872_part2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ)
    (n : ℕ) (hsq : ∀ k : ℕ, Integrable (fun ω => (X k ω) ^ 2) μ)
    (hcross : ∀ k : ℕ, Integrable (fun ω => X k ω * (X (k + 1) ω - X k ω)) μ)
    (horth : ∀ k : ℕ, ∫ ω, X k ω * (X (k + 1) ω - X k ω) ∂μ = 0) :
    ∫ ω, (∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2) ∂μ =
      ∫ ω, ((X n ω) ^ 2 - (X 0 ω) ^ 2) ∂μ := by
  have hpt : ∀ ω, ∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2 =
      ((X n ω) ^ 2 - (X 0 ω) ^ 2) - 2 * ∑ k ∈ Finset.range n, X k ω * (X (k + 1) ω - X k ω) := by
    intro ω
    rw [OMA.mo252872_part1 (fun k => X k ω) n]
    ring
  simp_rw [hpt]
  have hA : Integrable (fun ω => X n ω ^ 2 - X 0 ω ^ 2) μ := (hsq n).sub (hsq 0)
  have hB : Integrable (fun ω => 2 * ∑ k ∈ Finset.range n, X k ω * (X (k + 1) ω - X k ω)) μ :=
    (integrable_finsetSum _ (fun k _ => hcross k)).const_mul 2
  rw [integral_sub hA hB, integral_const_mul, integral_finsetSum _ (fun k _ => hcross k)]
  simp [horth]

theorem OMA.solution : type_of% @OMA.S_mo_252872.main :=
  ⟨fun X n => OMA.mo252872_part1 X n,
    fun μ X n hsq hcross _ horth => OMA.mo252872_part2 μ X n hsq hcross horth⟩
