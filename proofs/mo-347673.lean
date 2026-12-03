import OMAStatements.S_mo_347673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347673.main := by
  intro 𝕜 _ X _ _ _ hJ
  set J := NormedSpace.inclusionInDoubleDual 𝕜 X with hJdef
  have hnorm : ∀ x : X, ‖J x‖ = ‖x‖ := fun x =>
    (NormedSpace.inclusionInDoubleDualLi (E := X) 𝕜).norm_map x
  have hinj : Function.Injective J := (NormedSpace.inclusionInDoubleDualLi (E := X) 𝕜).injective
  let K : Set (WeakDual 𝕜 (StrongDual 𝕜 X)) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) 1
  have hK : IsCompact K := WeakDual.isCompact_closedBall (𝕜 := 𝕜) 0 1
  let ψ : WeakDual 𝕜 (StrongDual 𝕜 X) → WeakSpace 𝕜 X :=
    fun φ => toWeakSpace 𝕜 X (Function.surjInv hJ (WeakDual.toStrongDual φ))
  have hJψ : ∀ φ, J (Function.surjInv hJ (WeakDual.toStrongDual φ)) = WeakDual.toStrongDual φ :=
    fun φ => Function.surjInv_eq hJ _
  have hψ : Continuous ψ := by
    apply WeakBilin.continuous_of_continuous_eval
    intro f
    have : (fun φ => (topDualPairing 𝕜 X).flip (ψ φ) f) = fun φ : WeakDual 𝕜 (StrongDual 𝕜 X) => φ f := by
      funext φ
      have h1 := congrArg (fun g => g f) (hJψ φ)
      exact h1
    rw [this]
    exact WeakDual.eval_continuous f
  have himg : ψ '' K = toWeakSpace 𝕜 X '' Metric.closedBall (0 : X) 1 := by
    ext y
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      refine ⟨Function.surjInv hJ (WeakDual.toStrongDual φ), ?_, rfl⟩
      simp only [K, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hφ ⊢
      rw [← hnorm, hJψ]
      exact (dist_zero_right (WeakDual.toStrongDual φ : StrongDual 𝕜 (StrongDual 𝕜 X))).symm.trans_le hφ
    · rintro ⟨x, hx, rfl⟩
      refine ⟨WeakDual.toStrongDual.symm (J x), ?_, ?_⟩
      · simp only [K, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
          LinearEquiv.apply_symm_apply] at hx ⊢
        rw [← hnorm] at hx
        exact (dist_zero_right (J x : StrongDual 𝕜 (StrongDual 𝕜 X))).trans_le hx
      · simp only [ψ]
        congr 1
        apply hinj
        rw [hJψ]
        simp
  rw [← himg]
  exact hK.image hψ
