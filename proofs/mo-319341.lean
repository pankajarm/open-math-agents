import OMAStatements.S_mo_319341
import Mathlib
-- Credit: @pankajarm

theorem OMA.x319341_pos (lam : ℕ → ℝ) (h : ∀ k : ℕ, 0 ≤ lam k) (k : ℕ) : 0 < 1 + lam k := by
  linarith [h k]

theorem OMA.x319341_inner (lam : ℕ → ℝ) (s : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    OMA.S_mo_319341.sobolevInner lam s u (OMA.S_mo_319341.spectralBasis lam s k) =
      (1 + lam k) ^ s * (u k * (1 + lam k) ^ (-s / 2)) := by
  unfold OMA.S_mo_319341.sobolevInner
  rw [tsum_eq_single k]
  · simp [OMA.S_mo_319341.spectralBasis]
  · intro m hm
    simp [OMA.S_mo_319341.spectralBasis, hm]

theorem OMA.x319341_coef (a s : ℝ) (ha : 0 < a) (x : ℝ) :
    a ^ s * (x * a ^ (-s / 2)) = a ^ (s / 2) * x := by
  have : a ^ s = a ^ (s / 2) * a ^ (s / 2) := by rw [← Real.rpow_add ha]; ring_nf
  have h2 : a ^ (s / 2) * a ^ (-s / 2) = 1 := by
    rw [← Real.rpow_add ha]; ring_nf; simp
  rw [this]
  calc a ^ (s / 2) * a ^ (s / 2) * (x * a ^ (-s / 2))
      = a ^ (s / 2) * x * (a ^ (s / 2) * a ^ (-s / 2)) := by ring
    _ = a ^ (s / 2) * x := by rw [h2, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_319341.main := by
  intro lam hlam
  have hpos := OMA.x319341_pos lam hlam
  refine ⟨?_, ?_, ?_⟩
  · intro s j k
    rw [OMA.x319341_inner, OMA.x319341_coef _ _ (hpos k)]
    unfold OMA.S_mo_319341.spectralBasis
    by_cases h : j = k
    · subst h
      simp only [if_true]
      rw [← Real.rpow_add (hpos j)]; ring_nf; simp
    · have h' : k ≠ j := fun e => h e.symm
      simp [h, h']
  · intro s u
    have hc : ∀ k : ℕ, OMA.S_mo_319341.sobolevInner lam s u
        (OMA.S_mo_319341.spectralBasis lam s k) = (1 + lam k) ^ (s / 2) * u k := by
      intro k; rw [OMA.x319341_inner, OMA.x319341_coef _ _ (hpos k)]
    refine ⟨hc, ?_, ?_⟩
    · simp only [hc]
      unfold OMA.S_mo_319341.sobolevInner
      apply tsum_congr
      intro k
      have : (1 + lam k) ^ s = (1 + lam k) ^ (s / 2) * (1 + lam k) ^ (s / 2) := by
        rw [← Real.rpow_add (hpos k)]; ring_nf
      rw [this]; ring
    · intro h
      funext k
      have := h k
      rw [hc] at this
      have hp : (1 + lam k) ^ (s / 2) ≠ 0 := (Real.rpow_pos_of_pos (hpos k) _).ne'
      simpa [hp] using this
  · intro s₁ s₂ k j
    unfold OMA.S_mo_319341.spectralBasis
    split_ifs
    · rw [← Real.rpow_add (hpos k)]; ring_nf
    · simp
