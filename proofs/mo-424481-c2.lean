import OMAStatements.S_mo_424481_c2
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

theorem OMA.solution : type_of% @OMA.S_mo_424481_c2.main := by
  classical
  intro R A _ _ _ _ p h₁ h₂ rs hd hr hl e D
  have bound (s : List A) (hs : ∀ r ∈ s, r ∈ IsLocalRing.maximalIdeal A)
      (f : (R ⧸ Ideal.span {(p : R)}) ≃+* (A ⧸ Ideal.ofList s)) :
      (h₁ : WithBot ℕ∞) ≤ D + s.length := by
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card s.toFinset (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, List.coe_toFinset]
      exact fun _ hx => hs _ hx)
    rw [List.coe_toFinset, hd] at h
    dsimp [D]
    rw [ringKrullDim_eq_of_ringEquiv f]
    exact h.trans (add_le_add_right (Nat.cast_le.mpr (List.toFinset_card_le _)) _)
  have upper : D ≤ h₁ := by
    dsimp [D]
    rw [ringKrullDim_eq_of_ringEquiv e, ← hd]
    exact ringKrullDim_quotient_le _
  have lower : (h₁ : WithBot ℕ∞) ≤ D + h₂ :=
    (bound rs hr e).trans (add_le_add_right (Nat.cast_le.mpr hl) _)
  refine ⟨upper, lower, ?_, ?_, ?_⟩
  · intro h
    rw [h, Nat.cast_zero, add_zero] at lower
    exact le_antisymm upper lower
  · intro hreg hlen
    dsimp [D]
    rw [ringKrullDim_eq_of_ringEquiv e, ← hlen,
      ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hreg, hd]
  · intro d he he' s hs f
    have hb := bound s hs f
    rw [he, he', ← Nat.cast_add] at hb
    exact Nat.le_of_add_le_add_left (Nat.cast_le.mp hb)
