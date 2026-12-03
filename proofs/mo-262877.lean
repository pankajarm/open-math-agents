import OMAStatements.S_mo_262877
import Mathlib

theorem OMA.W256.smul_mem {R : Type} [Ring R] [Algebra ℂ R] (K : TwoSidedIdeal R)
    (c : ℂ) {x : R} (hx : x ∈ K) : c • x ∈ K := by
  rw [Algebra.smul_def]
  exact K.mul_mem_left _ _ hx

theorem OMA.solution : type_of% @OMA.S_mo_262877.main := by
  intro R _ _ _ _ K hK 𝒜 h𝒜 ε T hT
  obtain ⟨D, hD⟩ : ∃ D, D = T - star T := ⟨_, rfl⟩
  have hsT : star T = T - D := by rw [hD]; abel
  have hS : (1 / 2 : ℂ) • (T + star T) = T - (1 / 2 : ℂ) • D := by
    rw [hsT]; module
  have hSstar : star ((1 / 2 : ℂ) • (T + star T)) = (1 / 2 : ℂ) • (T + star T) := by
    rw [star_smul, star_add, star_star, add_comm]
    simp
  have hDa : ∀ a ∈ 𝒜, D * a ∈ K := fun a ha => by rw [hD]; exact (hT a ha).2.2
  have hstarD : star D = -D := by rw [hD, star_sub, star_star]; abel
  have haD : ∀ a ∈ 𝒜, a * D ∈ K := by
    intro a ha
    have h1 := hK _ (hDa (star a) (h𝒜 a ha))
    rw [star_mul, star_star, hstarD, mul_neg] at h1
    simpa using K.neg_mem h1
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨h1, h2, _⟩ := hT a ha
    refine ⟨?_, ?_, ?_⟩
    · rw [hS]
      have : (T - (1 / 2 : ℂ) • D) * a - ε a • (a * (T - (1 / 2 : ℂ) • D)) =
          (T * a - ε a • (a * T)) - (1 / 2 : ℂ) • (D * a) + (ε a * (1 / 2 : ℂ)) • (a * D) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
        module
      rw [this]
      exact K.add_mem (K.sub_mem h1 (OMA.W256.smul_mem K _ (hDa a ha)))
        (OMA.W256.smul_mem K _ (haD a ha))
    · rw [hS]
      have hTa : T * a = ε a • (a * T) + (T * a - ε a • (a * T)) := by abel
      have : ((T - (1 / 2 : ℂ) • D) * (T - (1 / 2 : ℂ) • D) - 1) * a =
          (T * T - 1) * a - (1 / 2 : ℂ) • (T * (D * a)) - (1 / 2 : ℂ) • (D * (T * a))
            + ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • (D * (D * a)) := by
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
          one_mul, smul_sub]
        module
      rw [this]
      have hDTa : D * (T * a) ∈ K := by
        rw [hTa, mul_add, mul_smul_comm, ← mul_assoc]
        exact K.add_mem (OMA.W256.smul_mem K _ (K.mul_mem_right _ _ (hDa a ha)))
          (K.mul_mem_left _ _ h1)
      exact K.add_mem (K.sub_mem (K.sub_mem h2
        (OMA.W256.smul_mem K _ (K.mul_mem_left _ _ (hDa a ha))))
        (OMA.W256.smul_mem K _ hDTa))
        (OMA.W256.smul_mem K _ (K.mul_mem_left _ _ (hDa a ha)))
    · rw [hSstar, sub_self, zero_mul]
      exact K.zero_mem
  · intro a ha
    rw [hS, sub_sub_cancel, smul_mul_assoc]
    exact OMA.W256.smul_mem K _ (hDa a ha)
  · intro γ _ hγs hγT
    have hγT' : γ * star T * γ = -star T := by
      have := congrArg star hγT
      rw [star_mul, star_mul, hγs, star_neg, ← mul_assoc] at this
      exact this
    rw [smul_add, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, hγT, hγT', smul_neg, smul_neg, neg_add]
