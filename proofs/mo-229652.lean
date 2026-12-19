import OMAStatements.S_mo_229652
import Mathlib
-- Credit: @pankajarm

noncomputable def topVN : VonNeumannAlgebra ℂ :=
  { (⊤ : StarSubalgebra ℂ (ℂ →L[ℂ] ℂ)) with
    centralizer_centralizer' := by
      have hc : (⊤ : StarSubalgebra ℂ (ℂ →L[ℂ] ℂ)).carrier = Set.univ := rfl
      ext x
      change x ∈ Set.centralizer (Set.centralizer (⊤ : StarSubalgebra ℂ (ℂ →L[ℂ] ℂ)).carrier) ↔ _
      rw [hc, Set.centralizer_univ]
      simp only [Set.mem_univ, iff_true]
      intro y hy
      exact (Set.mem_center_iff.mp hy).comm x }

theorem disproof_aux : ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (ξ ζ : H) (p q r : H →L[ℂ] H),
    OMA.S_mo_229652.IsSupport M ξ p → OMA.S_mo_229652.IsSupport M ζ q →
    OMA.S_mo_229652.IsSupport M (ξ + ζ) r →
    r * p = p ∧ r * q = q) := by
  intro h
  have hP : IsStarProjection (1 : ℂ →L[ℂ] ℂ) := IsStarProjection.one _
  have h1 : ∀ v : ℂ, v ≠ 0 → OMA.S_mo_229652.IsSupport topVN v 1 := by
    intro v hv
    refine ⟨one_mem _, hP, rfl, ?_⟩
    intro q _ _ hq
    rw [mul_one]
    apply ContinuousLinearMap.ext_ring
    have : q v = v := hq
    have hl : q v = v * q 1 := by
      rw [show v = v • (1 : ℂ) by simp, map_smul]; simp
    rw [hl] at this
    have : q 1 = 1 := by
      have := mul_left_cancel₀ hv (this.trans (mul_one v).symm)
      exact this
    simpa using this
  have h0 : OMA.S_mo_229652.IsSupport topVN ((1 : ℂ) + (-1)) 0 := by
    refine ⟨zero_mem _, IsStarProjection.zero _, by simp, ?_⟩
    intro q _ _ _; simp
  have := (h ℂ topVN 1 (-1) 1 1 0 (h1 1 one_ne_zero) (h1 (-1) (by norm_num)) h0).1
  rw [zero_mul] at this
  have h2 := congrArg (fun f : ℂ →L[ℂ] ℂ => f 1) this
  simp at h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229652.main) := disproof_aux
