import OMAStatements.S_mo_380427

namespace OMA.P_mo_380427

open OMA.S_mo_380427

private lemma mutate_skew {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n)
    (hB : IsSkewSymm B) : IsSkewSymm (mutate B k) := by
  intro i j
  unfold mutate
  by_cases h : i = k ∨ j = k
  · have h' : j = k ∨ i = k := h.symm
    simp only [h, h', ↓reduceIte]
    rw [hB i j]
  · have h' : ¬ (j = k ∨ i = k) := fun h1 => h h1.symm
    simp only [h, h', ↓reduceIte]
    rw [hB i j, hB k j, hB i k, Int.neg_neg, Int.neg_neg,
        Int.mul_comm (intPosPart (-B k j)) (intPosPart (-B i k)),
        Int.mul_comm (intPosPart (B k j)) (intPosPart (B i k))]
    omega

private lemma mutate_invol {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) :
    mutate (mutate B k) k = B := by
  funext i j
  unfold mutate
  by_cases h : i = k ∨ j = k
  · simp only [h, ↓reduceIte, Int.neg_neg]
  · simp only [h, ↓reduceIte, true_or, or_true, Int.neg_neg]
    omega

private lemma mutate_comm {n : Nat} (B : Fin n → Fin n → Int) (k1 k2 : Fin n)
    (hB : IsSkewSymm B) (h0 : B k1 k2 = 0) (hne : k1 ≠ k2) :
    mutate (mutate B k1) k2 = mutate (mutate B k2) k1 := by
  have h0' : B k2 k1 = 0 := by rw [hB k1 k2, h0]; rfl
  have hpos0 : intPosPart 0 = 0 := rfl
  have hneg0 : intPosPart (-0) = 0 := rfl
  -- Mutating at k1 preserves entries in row/col k2
  have h1_col : ∀ i, mutate B k1 i k2 = B i k2 := by
    intro i
    unfold mutate
    by_cases hi : i = k1
    · subst hi; simp [h0]
    · have h12 : ¬ (i = k1 ∨ k2 = k1) := by rintro (rfl | rfl); exact hi rfl; exact hne rfl
      simp only [h12, ↓reduceIte, h0, hpos0, hneg0, Int.mul_zero, Int.sub_self, Int.add_zero]
  have h1_row : ∀ j, mutate B k1 k2 j = B k2 j := by
    intro j
    unfold mutate
    by_cases hj : j = k1
    · subst hj; simp [h0']
    · have h21 : ¬ (k2 = k1 ∨ j = k1) := by rintro (rfl | rfl); exact hne rfl; exact hj rfl
      simp only [h21, ↓reduceIte, h0', hpos0, hneg0, Int.zero_mul, Int.sub_self, Int.add_zero]
  have h2_col : ∀ i, mutate B k2 i k1 = B i k1 := by
    intro i
    unfold mutate
    by_cases hi : i = k2
    · subst hi; simp [h0']
    · have h21 : ¬ (i = k2 ∨ k1 = k2) := by rintro (rfl | rfl); exact hi rfl; exact hne rfl
      simp only [h21, ↓reduceIte, h0', hpos0, hneg0, Int.mul_zero, Int.sub_self, Int.add_zero]
  have h2_row : ∀ j, mutate B k2 k1 j = B k1 j := by
    intro j
    unfold mutate
    by_cases hj : j = k2
    · subst hj; simp [h0]
    · have h12 : ¬ (k1 = k2 ∨ j = k2) := by rintro (rfl | rfl); exact hne rfl; exact hj rfl
      simp only [h12, ↓reduceIte, h0, hpos0, hneg0, Int.zero_mul, Int.sub_self, Int.add_zero]
  funext i j
  by_cases h1 : i = k1 ∨ j = k1
  · by_cases h2 : i = k2 ∨ j = k2
    · -- Both in {k1, k2}: entry is 0 on both sides
      have hBij : B i j = 0 := by
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne
        · exact h0
        · exact h0'
        · exact absurd rfl hne
      unfold mutate
      simp only [h1, h2, ↓reduceIte, hBij, Int.neg_zero]
    · -- i or j is k1, neither is k2
      have hk12 : intPosPart (B i k2) * intPosPart (B k2 j) - intPosPart (-B i k2) * intPosPart (-B k2 j) = 0 := by
        rcases h1 with rfl | rfl
        · simp [h0, hpos0]
        · simp [h0', hpos0]
      have hL : mutate (mutate B k1) k2 i j = mutate B k1 i j := by
        let M1 := mutate B k1
        change mutate M1 k2 i j = M1 i j
        unfold mutate; simp only [h2, ↓reduceIte]
        have hc : M1 i k2 = B i k2 := h1_col i
        have hr : M1 k2 j = B k2 j := h1_row j
        rw [hc, hr, hk12, Int.add_zero]
      have hR : mutate (mutate B k2) k1 i j = -mutate B k2 i j := by
        let M2 := mutate B k2
        change mutate M2 k1 i j = -M2 i j
        unfold mutate; simp only [h1, ↓reduceIte]
      rw [hL, hR]
      rcases h1 with rfl | rfl
      · rw [h2_row j]; unfold mutate; simp only [true_or, ↓reduceIte]
      · rw [h2_col i]; unfold mutate; simp only [or_true, ↓reduceIte]
  · by_cases h2 : i = k2 ∨ j = k2
    · -- i or j is k2, neither is k1
      have hk21 : intPosPart (B i k1) * intPosPart (B k1 j) - intPosPart (-B i k1) * intPosPart (-B k1 j) = 0 := by
        rcases h2 with rfl | rfl
        · simp [h0', hpos0]
        · simp [h0, hpos0]
      have hL : mutate (mutate B k1) k2 i j = -mutate B k1 i j := by
        let M1 := mutate B k1
        change mutate M1 k2 i j = -M1 i j
        unfold mutate; simp only [h2, ↓reduceIte]
      have hR : mutate (mutate B k2) k1 i j = mutate B k2 i j := by
        let M2 := mutate B k2
        change mutate M2 k1 i j = M2 i j
        unfold mutate; simp only [h1, ↓reduceIte]
        have hc : M2 i k1 = B i k1 := h2_col i
        have hr : M2 k1 j = B k1 j := h2_row j
        rw [hc, hr, hk21, Int.add_zero]
      rw [hL, hR]
      rcases h2 with rfl | rfl
      · rw [h1_row j]; unfold mutate; simp only [true_or, ↓reduceIte]
      · rw [h1_col i]; unfold mutate; simp only [or_true, ↓reduceIte]
    · -- Neither i nor j is in {k1, k2}
      have hL : mutate (mutate B k1) k2 i j =
          mutate B k1 i j + (intPosPart (B i k2) * intPosPart (B k2 j) -
            intPosPart (-B i k2) * intPosPart (-B k2 j)) := by
        let M1 := mutate B k1
        change mutate M1 k2 i j = _
        unfold mutate; simp only [h2, ↓reduceIte]
        have hc : M1 i k2 = B i k2 := h1_col i
        have hr : M1 k2 j = B k2 j := h1_row j
        rw [hc, hr]; rfl
      have hR : mutate (mutate B k2) k1 i j =
          mutate B k2 i j + (intPosPart (B i k1) * intPosPart (B k1 j) -
            intPosPart (-B i k1) * intPosPart (-B k1 j)) := by
        let M2 := mutate B k2
        change mutate M2 k1 i j = _
        unfold mutate; simp only [h1, ↓reduceIte]
        have hc : M2 i k1 = B i k1 := h2_col i
        have hr : M2 k1 j = B k1 j := h2_row j
        rw [hc, hr]; rfl
      rw [hL, hR]
      unfold mutate
      simp only [h1, h2, ↓reduceIte]
      omega

private lemma plucker3 (v1 v2 v3 v4 : Int × Int) :
    det2 v1 v3 * det2 v2 v4 = det2 v1 v2 * det2 v3 v4 + det2 v1 v4 * det2 v2 v3 := by
  rcases v1 with ⟨a1, b1⟩
  rcases v2 with ⟨a2, b2⟩
  rcases v3 with ⟨a3, b3⟩
  rcases v4 with ⟨a4, b4⟩
  unfold det2; dsimp only
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub,
      Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have p1 : (a1 * b3) * (a2 * b4) = (a1 * b4) * (a2 * b3) := by
    calc (a1 * b3) * (a2 * b4) = a1 * (b3 * (a2 * b4)) := Int.mul_assoc _ _ _
      _ = a1 * (b4 * (a2 * b3)) := by rw [← Int.mul_assoc b3 a2 b4, Int.mul_comm b3 a2, Int.mul_comm (a2 * b3) b4]
      _ = (a1 * b4) * (a2 * b3) := (Int.mul_assoc _ _ _).symm
  have p2 : (a1 * b3) * (b2 * a4) = (a1 * b2) * (a4 * b3) := by
    calc (a1 * b3) * (b2 * a4) = a1 * (b3 * (b2 * a4)) := Int.mul_assoc _ _ _
      _ = a1 * (b2 * (a4 * b3)) := by rw [← Int.mul_assoc b3 b2 a4, Int.mul_comm b3 b2, Int.mul_assoc b2 b3 a4, Int.mul_comm b3 a4]
      _ = (a1 * b2) * (a4 * b3) := (Int.mul_assoc _ _ _).symm
  have p3 : (b1 * a3) * (a2 * b4) = (b1 * a2) * (a3 * b4) := by
    calc (b1 * a3) * (a2 * b4) = b1 * (a3 * (a2 * b4)) := Int.mul_assoc _ _ _
      _ = b1 * (a2 * (a3 * b4)) := by rw [← Int.mul_assoc a3 a2 b4, Int.mul_comm a3 a2, Int.mul_assoc]
      _ = (b1 * a2) * (a3 * b4) := (Int.mul_assoc _ _ _).symm
  have p4 : (b1 * a3) * (b2 * a4) = (b1 * a4) * (b2 * a3) := by
    calc (b1 * a3) * (b2 * a4) = b1 * (a3 * (b2 * a4)) := Int.mul_assoc _ _ _
      _ = b1 * (a4 * (b2 * a3)) := by rw [← Int.mul_assoc a3 b2 a4, Int.mul_comm a3 b2, Int.mul_comm (b2 * a3) a4]
      _ = (b1 * a4) * (b2 * a3) := (Int.mul_assoc _ _ _).symm
  have p5 : (a1 * b2) * (a3 * b4) = (a1 * b4) * (b2 * a3) := by
    calc (a1 * b2) * (a3 * b4) = a1 * (b2 * (a3 * b4)) := Int.mul_assoc _ _ _
      _ = a1 * (b4 * (b2 * a3)) := by rw [← Int.mul_assoc b2 a3 b4, Int.mul_comm (b2 * a3) b4]
      _ = (a1 * b4) * (b2 * a3) := (Int.mul_assoc _ _ _).symm
  have p6 : (b1 * a2) * (b3 * a4) = (b1 * a4) * (a2 * b3) := by
    calc (b1 * a2) * (b3 * a4) = b1 * (a2 * (b3 * a4)) := Int.mul_assoc _ _ _
      _ = b1 * (a4 * (a2 * b3)) := by rw [← Int.mul_assoc a2 b3 a4, Int.mul_comm (a2 * b3) a4]
      _ = (b1 * a4) * (a2 * b3) := (Int.mul_assoc _ _ _).symm
  have p7 : (a1 * b2) * (b3 * a4) = (a1 * b2) * (a4 * b3) := by rw [Int.mul_comm b3 a4]
  rw [p1, p2, p3, p4, p5, p6, p7]
  omega

end OMA.P_mo_380427

open OMA.S_mo_380427 OMA.P_mo_380427 in
theorem OMA.solution : type_of% @OMA.S_mo_380427.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n B k hB
    exact ⟨mutate_skew B k hB, mutate_invol B k⟩
  · intro n B k1 k2 hB h0 hne
    exact mutate_comm B k1 k2 hB h0 hne
  · refine ⟨?_, ?_, plucker3⟩
    · intro i j; revert i j; decide
    · intro i j; revert i j; decide
  · refine ⟨?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩
    · intro i j; revert i j; decide
    · intro i j; revert i j; decide
    · funext i j; revert i j; decide
    · funext i j; revert i j; decide
    · intro i j; revert i j; decide
