import OMAStatements.S_mo_292386
import Mathlib
theorem OMA.aux292386 {K V G : Type} [Field K] [AddCommGroup V] [Module K V] [Group G]
    (ρ : G →* (Module.End K V)ˣ) (hρ : Function.Injective ρ)
    (hc : ∀ g h, ∃ (c : K) (k : G), (↑(ρ g) : Module.End K V) + ↑(ρ h) = c • ↑(ρ k))
    (g : G) (g1 : g ≠ 1) (gg : g * g = 1) : ρ g = -1 := by
  obtain ⟨c, k, hk⟩ := hc g 1
  have hsq : (↑(ρ g) : Module.End K V) * ↑(ρ g) = 1 := by
    rw [← Units.val_mul, ← map_mul, gg, map_one, Units.val_one]
  by_cases h0 : c = 0
  · rw [h0, zero_smul, map_one, Units.val_one] at hk
    ext1
    simp only [Units.val_neg, Units.val_one]
    exact eq_neg_of_add_eq_zero_left hk
  · exfalso
    apply g1
    apply hρ
    rw [map_one]
    have hu : IsUnit ((↑(ρ g) : Module.End K V) + 1) := by
      have hk' : (↑(ρ g) : Module.End K V) + 1 = c • ↑(ρ k) := by
        rw [← hk, map_one, Units.val_one]
      rw [hk']
      refine ⟨⟨c • ↑(ρ k), c⁻¹ • ↑(ρ k)⁻¹, ?_, ?_⟩, rfl⟩
      · rw [smul_mul_smul_comm, mul_inv_cancel₀ h0, Units.mul_inv, one_smul]
      · rw [smul_mul_smul_comm, inv_mul_cancel₀ h0, Units.inv_mul, one_smul]
    have h2 : ((↑(ρ g) : Module.End K V) + 1) * (↑(ρ g) - 1) = 0 := by
      rw [add_mul, mul_sub, mul_sub, hsq]; simp
    have h3 : (↑(ρ g) : Module.End K V) - 1 = 0 := by
      have := congrArg (fun t => hu.unit⁻¹.val * t) h2
      simpa [← mul_assoc] using this
    ext1
    simpa [sub_eq_zero] using h3

theorem OMA.solution : type_of% @OMA.S_mo_292386.main := by
  intro K V G _ _ _ _ ρ hρ hc g h g1 h1 gg hh
  apply hρ
  rw [OMA.aux292386 ρ hρ hc g g1 gg, OMA.aux292386 ρ hρ hc h h1 hh]

