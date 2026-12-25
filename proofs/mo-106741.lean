import OMAStatements.S_mo_106741

theorem OMA.solution : type_of% @OMA.S_mo_106741.main := by
  intro K L _ _ _ h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H H1 Q Q1
    have expand : ∀ t : K, ⁅Q + t • Q1, H + t • H1⁆
        = ⁅Q, H⁆ + t • (⁅Q, H1⁆ + ⁅Q1, H⁆) + (t * t) • ⁅Q1, H1⁆ := by
      intro t
      simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add, mul_smul]
      abel
    constructor
    · intro h
      have e0 := h 0
      have e1 := h 1
      have em := h (-1)
      rw [expand] at e0 e1 em
      simp only [zero_smul, add_zero, zero_mul] at e0
      rw [e0] at e1 em
      simp only [one_smul, zero_add, mul_one, one_mul, neg_mul, neg_neg, neg_smul] at e1 em
      have hc : (2 : K) • ⁅Q1, H1⁆ = 0 := by
        rw [two_smul]
        have := congrArg₂ (· + ·) e1 em
        simp only [add_zero] at this
        rw [← this]; abel
      have hC : ⁅Q1, H1⁆ = 0 := by
        have := congrArg (fun x => (2 : K)⁻¹ • x) hc
        simpa [smul_smul, inv_mul_cancel₀ h2] using this
      refine ⟨e0, ?_, hC⟩
      rw [hC, add_zero] at e1
      exact e1
    · rintro ⟨a, b, c⟩ t
      rw [expand, a, b, c]; simp
  · intro H H1 Q h
    have hh : ⁅H, Q⁆ = 0 := by rw [← lie_skew, h, neg_zero]
    rw [leibniz_lie H Q H1, hh, zero_lie, zero_add]
  · intro H H1 Q Q1 Q1' h
    rw [sub_lie]
    constructor
    · intro h'
      rw [← h'] at h
      have : ⁅Q1, H⁆ = ⁅Q1', H⁆ := add_left_cancel h
      rw [this, sub_self]
    · intro h'
      rw [sub_eq_zero] at h'
      rw [h']; exact h
  · intro H P Q hP hQ
    have hHP : ⁅H, P⁆ = 0 := by rw [← lie_skew, hP, neg_zero]
    have hHQ : ⁅H, Q⁆ = 0 := by rw [← lie_skew, hQ, neg_zero]
    rw [← lie_skew, leibniz_lie H P Q, hHP, hHQ]
    simp
