import OMAStatements.S_mo_406409
import Mathlib

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_406409.main := by
  intro n X v lam t hX hv ht0 ht1 hsum
  set c : Fin n → ℝ := fun i => ⟪v, X i⟫_ℝ with hc
  have hlam : lam = ∑ i, c i ^ 2 := by
    have h1 : ⟪v, lam • v⟫_ℝ = lam := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv]; ring
    rw [← h1, ← hsum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]; simp [c]; ring
  have hc1 : ∀ i, |c i| ≤ 1 := by
    intro i
    have := abs_real_inner_le_norm v (X i)
    rw [hv, hX i] at this; simpa [c] using this
  classical
  set S := Finset.univ.filter (fun i : Fin n => t ≤ |c i|) with hS
  have hk : Set.ncard {i : Fin n | t ≤ |⟪v, X i⟫_ℝ|} = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [S, c]
  refine ⟨S.card, hk.symm, ?_, ?_⟩
  · rw [hlam, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => t ≤ |c i|)]
    have h1 : ∑ i ∈ S, t ^ 2 ≤ ∑ i ∈ S, c i ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have := (Finset.mem_filter.mp hi).2
      rw [← sq_abs (c i)]; exact pow_le_pow_left₀ ht0 this 2
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ t ≤ |c i|), c i ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    rw [← hS]; linarith
  · rw [hlam, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => t ≤ |c i|)]
    have h1 : ∑ i ∈ S, c i ^ 2 ≤ ∑ i ∈ S, (1:ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← sq_abs (c i)]; nlinarith [hc1 i, abs_nonneg (c i)]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ t ≤ |c i|), c i ^ 2 ≤
        ∑ i ∈ Finset.univ.filter (fun i => ¬ t ≤ |c i|), t ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have := (Finset.mem_filter.mp hi).2
      rw [← sq_abs (c i)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt (not_le.mp this)) 2
    have hcard : (Finset.univ.filter (fun i => ¬ t ≤ |c i|)).card = n - S.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp [S]
    have hle : S.card ≤ n := by
      calc S.card ≤ Finset.univ.card := Finset.card_le_univ _
        _ = n := by simp
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, mul_one] at h1 h2
    rw [Nat.cast_sub hle] at h2
    rw [← hS]; nlinarith
