import OMAStatements.S_mo_198082

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have hstep : ∀ i : ℕ, f O - f (S i) ≤ (k : ℝ) * (f (S (i + 1)) - f (S i)) := by
    intro i
    have hsub : ∀ T : Finset X, f (S i ∪ T) - f (S i) ≤ ∑ x ∈ T, (f (insert x (S i)) - f (S i)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        by_cases haS : a ∈ S i ∪ s
        · have hunion : S i ∪ insert a s = S i ∪ s := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert] at haS ⊢
            constructor
            · rintro (h | rfl | h)
              · exact Or.inl h
              · exact haS
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
          rw [hunion]
          have hnonneg : 0 ≤ f (insert a (S i)) - f (S i) :=
            sub_nonneg.mpr (mf (Finset.subset_insert a (S i)))
          linarith
        · have hunion : S i ∪ insert a s = insert a (S i ∪ s) := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          rw [hunion]
          have hdr := dr (S i) (S i ∪ s) Finset.subset_union_left a haS
          linarith
    have hO_le : f O ≤ f (S i ∪ O) := mf Finset.subset_union_right
    have hsum_le : ∑ x ∈ O, (f (insert x (S i)) - f (S i)) ≤
        ∑ _x ∈ O, (f (S (i + 1)) - f (S i)) :=
      Finset.sum_le_sum fun x _ => best i x
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hgain_nn : 0 ≤ f (S (i + 1)) - f (S i) := by
      rw [step i]; exact sub_nonneg.mpr (mf (Finset.subset_insert _ _))
    have hcard : (O.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hc
    have hmul : (O.card : ℝ) * (f (S (i + 1)) - f (S i)) ≤ (k : ℝ) * (f (S (i + 1)) - f (S i)) :=
      mul_le_mul_of_nonneg_right hcard hgain_nn
    linarith [hsub O]
  have hmain : ∀ i : ℕ, f O - f (S i) ≤ (1 - 1 / (k : ℝ)) ^ i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hfactor_nn : 0 ≤ 1 - 1 / (k : ℝ) := by
        rw [sub_nonneg, div_le_one hk0]; exact hk1
      have h1 : f O - f (S (i + 1)) ≤ (1 - 1 / (k : ℝ)) * (f O - f (S i)) := by
        have hs := hstep i
        have hdiv : (f O - f (S i)) / (k : ℝ) ≤ f (S (i + 1)) - f (S i) :=
          (div_le_iff₀ hk0).mpr (by linarith)
        have : (1 - 1 / (k : ℝ)) * (f O - f (S i)) = (f O - f (S i)) - (f O - f (S i)) / (k : ℝ) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left ih hfactor_nn
      rw [pow_succ', mul_assoc]
      linarith
  refine ⟨hmain, fun h0 => ?_⟩
  have hk_step := hmain k
  rw [h0, sub_zero] at hk_step
  linarith
