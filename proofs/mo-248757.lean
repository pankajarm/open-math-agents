import OMAStatements.S_mo_248757
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_248757.main := by
  intro d m n v p _ _ _ hp hsum
  classical
  -- bound on the missing fraction
  have hmf : ∀ a : Fin n → Fin m, OMA.S_mo_248757.missingFraction v a ≤
      ∑ i, ∏ j, (if a j = i then (0:ℝ) else 1) := by
    intro a
    by_cases h : ∃ i, ∀ j, a j ≠ i
    · obtain ⟨i, hi⟩ := h
      have h1 : OMA.S_mo_248757.missingFraction v a ≤ 1 := by
        unfold OMA.S_mo_248757.missingFraction
        simp only
        have hfin : volume (convexHull ℝ (Set.range v)) ≠ ⊤ :=
          (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range v)).measure_lt_top.ne
        apply div_le_one_of_le₀
        · exact ENNReal.toReal_mono hfin (measure_mono Set.sdiff_subset)
        · exact ENNReal.toReal_nonneg
      have h2 : (1:ℝ) ≤ ∑ i, ∏ j, (if a j = i then (0:ℝ) else 1) := by
        have : ∏ j, (if a j = i then (0:ℝ) else 1) = 1 := by
          apply Finset.prod_eq_one
          intro j _
          simp [hi j]
        refine le_of_eq_of_le this.symm ?_
        exact Finset.single_le_sum (f := fun i => ∏ j, (if a j = i then (0:ℝ) else 1))
          (fun k _ => Finset.prod_nonneg (fun j _ => by split_ifs <;> norm_num)) (Finset.mem_univ i)
      linarith
    · push Not at h
      have hsub : Set.range v ⊆ convexHull ℝ (Set.range (v ∘ a)) := by
        rintro _ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := h i
        apply subset_convexHull
        exact ⟨j, by simp [hj]⟩
      have hK : convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range (v ∘ a)) :=
        convexHull_min hsub (convex_convexHull ℝ _)
      have h0 : OMA.S_mo_248757.missingFraction v a = 0 := by
        unfold OMA.S_mo_248757.missingFraction
        simp only
        rw [Set.sdiff_eq_empty.mpr hK]
        simp
      rw [h0]
      apply Finset.sum_nonneg
      intro k _
      apply Finset.prod_nonneg
      intro j _
      split_ifs <;> norm_num
  calc (∑ a : Fin n → Fin m, (∏ j, p (a j)) * OMA.S_mo_248757.missingFraction v a)
      ≤ ∑ a : Fin n → Fin m, (∏ j, p (a j)) * ∑ i, ∏ j, (if a j = i then (0:ℝ) else 1) := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left (hmf a)
        apply Finset.prod_nonneg
        intro j _
        exact (hp _).le
    _ = ∑ i, ∑ a : Fin n → Fin m, ∏ j, (if a j = i then (0:ℝ) else p (a j)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        split_ifs <;> simp
    _ = ∑ i, (1 - p i) ^ n := by
        apply Finset.sum_congr rfl
        intro i _
        have := Fintype.prod_sum (fun (_ : Fin n) (l : Fin m) => if l = i then (0:ℝ) else p l)
        rw [← this]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        rw [show (Finset.univ.filter fun x : Fin m => ¬x = i) = Finset.univ.erase i by
          ext x; simp]
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hsum]

