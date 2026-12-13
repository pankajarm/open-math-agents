import OMAStatements.S_mo_282155
import Mathlib
-- Credit: @pankajarm

theorem symm_sum_x2 {n : ℕ} (Hf : Fin n → Fin n → ℝ) (hs : ∀ i j : Fin n, Hf i j = Hf j i)
    (x y : Fin n → ℝ) :
    ∑ i : Fin n, x i * ∑ j : Fin n, Hf i j * y j =
      ∑ i : Fin n, (∑ j : Fin n, Hf i j * x j) * y i := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hs j i]; ring

theorem OMA.solution : type_of% @OMA.S_mo_282155.main := by
  refine ⟨?_, ?_⟩
  · intro n df α β Hf s t q p v₁ v₂ hs hd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_282155.fiberFlow]
    · simp only [OMA.S_mo_282155.fiberFlow, add_smul, Prod.mk.injEq, true_and]
      abel
    · simp only [OMA.S_mo_282155.fiberFlow, one_smul, Prod.mk.injEq, true_and, ← hd]
      abel
    · simp only [OMA.S_mo_282155.sympForm, OMA.S_mo_282155.fiberFlowDeriv]
      have e : ∀ i : Fin n, v₁.1 i * (v₂.2 i + t * ∑ j : Fin n, Hf i j * v₂.1 j) -
          (v₁.2 i + t * ∑ j : Fin n, Hf i j * v₁.1 j) * v₂.1 i =
          (v₁.1 i * v₂.2 i - v₁.2 i * v₂.1 i) +
            t * (v₁.1 i * ∑ j : Fin n, Hf i j * v₂.1 j - (∑ j : Fin n, Hf i j * v₁.1 j) * v₂.1 i) := by
        intro i; ring
      have z : ∑ i : Fin n, (v₁.1 i * ∑ j : Fin n, Hf i j * v₂.1 j -
          (∑ j : Fin n, Hf i j * v₁.1 j) * v₂.1 i) = 0 := by
        rw [Finset.sum_sub_distrib, symm_sum_x2 Hf hs, sub_self]
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum,
        z, mul_zero, add_zero]
    · simp [OMA.S_mo_282155.sympForm, Finset.sum_neg_distrib]
  · intro action action' F F' hA hAc hint hF hFc hper
    have h0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, action' t = 0 := by
      intro t ht
      rw [hint t ht, intervalIntegral.integral_eq_sub_of_hasDerivAt (hF t ht)
        ((hFc t ht).intervalIntegrable), hper t ht, sub_self]
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hA hAc.intervalIntegrable
    rw [intervalIntegral.integral_congr h0] at this
    simp only [intervalIntegral.integral_zero] at this
    linarith
