import OMAStatements.S_mo_400852
import Mathlib
-- Credit: @pankajarm

theorem OMA.aux_400852 {n k : ℕ} (M K : Set (Fin n → ℂ))
    (p : Fin k → MvPolynomial (Fin n) ℂ) (h : Fin k → (Fin n → ℂ) → ℂ)
    (hK : IsCompact K) (hp : ∀ i : Fin k, ∀ z ∈ M, MvPolynomial.eval z (p i) = 0)
    (hh : ∀ i : Fin k, OMA.S_mo_400852.ApproxOnVanishing ∅ K (h i)) :
    OMA.S_mo_400852.ApproxOnVanishing M K
      (fun z => ∑ i : Fin k, MvPolynomial.eval z (p i) * h i z) := by
  intro ε hε
  have hcont : Continuous (fun z : Fin n → ℂ => ∑ i : Fin k, ‖MvPolynomial.eval z (p i)‖) := by
    exact continuous_finsetSum _ (fun i _ => (MvPolynomial.continuous_eval (p i)).norm)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  set C' : ℝ := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  have hbd : ∀ i, ∀ z ∈ K, ‖MvPolynomial.eval z (p i)‖ ≤ C' := by
    intro i z hz
    have h1 := hC z hz
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun j _ => norm_nonneg _))] at h1
    exact ((Finset.single_le_sum (f := fun j => ‖MvPolynomial.eval z (p j)‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)).trans h1).trans (le_max_left _ _)
  set δ : ℝ := ε / (((k : ℝ) + 1) * (C' + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  choose g hg0 hg using fun i => hh i δ hδpos
  refine ⟨∑ i, p i * g i, ?_, ?_⟩
  · intro z hz
    simp [map_sum, hp _ z hz]
  · intro z hz
    have : MvPolynomial.eval z (∑ i, p i * g i) - ∑ i, MvPolynomial.eval z (p i) * h i z
        = ∑ i, MvPolynomial.eval z (p i) * (MvPolynomial.eval z (g i) - h i z) := by
      simp [map_sum, mul_sub, Finset.sum_sub_distrib]
    rw [this]
    calc ‖∑ i, MvPolynomial.eval z (p i) * (MvPolynomial.eval z (g i) - h i z)‖
        ≤ ∑ i, ‖MvPolynomial.eval z (p i) * (MvPolynomial.eval z (g i) - h i z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, C' * δ := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul]
          exact mul_le_mul (hbd i z hz) (hg i z hz).le (norm_nonneg _) hC0
      _ = (k : ℝ) * C' * δ := by simp; ring
      _ < ε := by
          rw [hδ]
          have hpos : 0 < ((k : ℝ) + 1) * (C' + 1) := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          have hk : (0 : ℝ) ≤ k := by positivity
          nlinarith [mul_nonneg hk hC0]

theorem OMA.solution : type_of% @OMA.S_mo_400852.main := by
  intro n k M K p h hK hp hh
  exact OMA.aux_400852 M K p h hK hp hh
