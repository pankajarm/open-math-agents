import OMAStatements.S_arxiv_2307_06733
import Mathlib

theorem OMA.W200.opt06733 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : Fin n → ℝ) (hx : x ∈ OMA.S_arxiv_2307_06733.feasible A b)
    (hmin : ∀ y ∈ OMA.S_arxiv_2307_06733.feasible A b, dotProduct c x ≤ dotProduct c y)
    (k : ℝ) (hk : 0 ≤ k) :
    OMA.S_arxiv_2307_06733.optimalValue A b (k • c) = ((k * dotProduct c x : ℝ) : EReal) := by
  unfold OMA.S_arxiv_2307_06733.optimalValue
  apply IsLeast.csInf_eq
  refine ⟨⟨x, hx, by simp [smul_dotProduct]⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simp only [smul_dotProduct, smul_eq_mul, EReal.coe_le_coe_iff]
  exact mul_le_mul_of_nonneg_left (hmin y hy) hk

theorem OMA.W200.worst06733 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c x : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (hx : x ∈ OMA.S_arxiv_2307_06733.feasible A b)
    (hmin : ∀ y ∈ OMA.S_arxiv_2307_06733.feasible A b, dotProduct c x ≤ dotProduct c y)
    (α : ℝ) (hα : 0 ≤ α) :
    OMA.S_arxiv_2307_06733.worstValue A b c α =
      OMA.S_arxiv_2307_06733.optimalValue A b ((1 + α) • c) := by
  unfold OMA.S_arxiv_2307_06733.worstValue
  apply IsGreatest.csSup_eq
  refine ⟨⟨(1 + α) • c, fun i => ?_, rfl⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith [hc i]
  rintro _ ⟨d, hd, rfl⟩
  rw [OMA.W200.opt06733 A b c x hx hmin _ (by linarith)]
  calc OMA.S_arxiv_2307_06733.optimalValue A b d ≤ ((dotProduct d x : ℝ) : EReal) := by
        unfold OMA.S_arxiv_2307_06733.optimalValue
        exact sInf_le ⟨x, hx, rfl⟩
    _ ≤ _ := by
        rw [EReal.coe_le_coe_iff, ← smul_eq_mul, ← smul_dotProduct]
        unfold dotProduct
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (hx.2 i)
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith [(hd i).2]

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06733.main := by
  intro m n A b c x hc hx hmin
  have hw : ∀ α ≥ (0:ℝ), OMA.S_arxiv_2307_06733.worstValue A b c α =
      (((1 + α) * dotProduct c x : ℝ) : EReal) := fun α hα => by
    rw [OMA.W200.worst06733 A b c x hc hx hmin α hα,
      OMA.W200.opt06733 A b c x hx hmin _ (by linarith)]
  refine ⟨fun α hα => ⟨OMA.W200.worst06733 A b c x hc hx hmin α hα, hw α hα⟩, ?_⟩
  have hd : HasDerivWithinAt (fun α : ℝ => (1 + α) * dotProduct c x) (dotProduct c x)
      (Set.Ici 0) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add 1).mul_const (dotProduct c x)
    simpa using this.hasDerivWithinAt
  apply hd.congr
  · intro y hy
    rw [hw y hy, EReal.toReal_coe]
  · rw [hw 0 le_rfl, EReal.toReal_coe]
