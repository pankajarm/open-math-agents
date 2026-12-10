import OMAStatements.S_mo_103121
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103121.main := by
  intro A _ _ ι b f x T hT L D C
  have LC : L ↔ C := by
    constructor
    · intro hL i j
      have := hL (b i) 1
      rw [mul_one] at this
      rw [this]
    · intro hC
      have key : ∀ h : A, T h = h * T 1 := by
        have : T.toLinearMap = ((ContinuousLinearMap.mul ℝ A).flip (T 1)).toLinearMap := by
          apply b.ext
          intro i
          have := b.repr.injective (Finsupp.ext (hC i))
          simpa using this
        intro h
        have := congrArg (fun g : A →ₗ[ℝ] A => g h) this
        simpa using this
      intro v w
      rw [key, key w, mul_assoc]
  have LD : L ↔ D := by
    constructor
    · intro hL
      refine ⟨T 1, ?_⟩
      have := hasFDerivAt_iff_isLittleO_nhds_zero.mp hT
      refine this.congr_left (fun h => ?_)
      have := hL h 1
      rw [mul_one] at this
      rw [this]
    · rintro ⟨c, hc⟩
      have h2 : HasFDerivAt f ((ContinuousLinearMap.mul ℝ A).flip c) x := by
        rw [hasFDerivAt_iff_isLittleO_nhds_zero]
        simpa using hc
      have hu := hT.unique h2
      intro v w
      rw [hu]
      simp [mul_assoc]
  exact ⟨LD, LC⟩

