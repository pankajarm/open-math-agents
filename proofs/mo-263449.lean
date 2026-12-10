import OMAStatements.S_mo_263449
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263449.main := by
  intro H _ _ _ hb R hR η hinj p
  obtain ⟨b⟩ := hb
  have one_apply : ∀ x : H, (1 : H →L[ℂ] H) x = x := fun x => rfl
  have hη : η ≠ 0 := by
    intro h0
    have h1 := @hinj ⟨1, R.one_mem⟩ ⟨0, zero_mem R⟩ (by simp [h0])
    have h2 : (1 : H →L[ℂ] H) = 0 := congrArg Subtype.val h1
    have h3 : (1 : H →L[ℂ] H) (b 0) = (0 : H →L[ℂ] H) (b 0) := by rw [h2]
    rw [one_apply] at h3
    have := b.orthonormal.1 0
    rw [h3] at this
    simp at this
  have hηn : ((‖η‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : ‖η‖ ≠ 0 := norm_ne_zero_iff.mpr hη
    exact_mod_cast pow_ne_zero 2 this
  have hp : ∀ x, p x = x - (inner ℂ η x / ((‖η‖ ^ 2 : ℝ) : ℂ)) • η := by
    intro x
    simp only [p, Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
    rfl
  have hpη : p η = 0 := by
    have : inner ℂ η η / ((‖η‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [div_eq_one_iff_eq hηn, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hp]
    rw [this, one_smul, sub_self]
  have hpfix : ∀ x, inner ℂ η x = 0 → p x = x := by
    intro x hx
    rw [hp, hx, zero_div, zero_smul, sub_zero]
  -- Lemma A
  have lemA : ∀ q ∈ R, IsStarProjection q → q ≠ 0 → ∀ w : H,
      (∀ x, ∃ c : ℂ, q x = c • w) → False := by
    intro q hq hqp hq0 w hw
    obtain ⟨a, ha, b', hb', hnc⟩ := hR.1 q hq hqp hq0
    apply hnc
    obtain ⟨d, hd⟩ := hw w
    obtain ⟨α, hα⟩ := hw (a w)
    obtain ⟨σ, hσ⟩ := hw (b' w)
    show q * a * q * (q * b' * q) = q * b' * q * (q * a * q)
    ext x
    obtain ⟨c, hc⟩ := hw x
    simp only [ContinuousLinearMap.mul_apply, hc, map_smul, hd, hα, hσ, smul_smul]
    congr 1
    ring
  have sub_mem1 : ∀ q ∈ R, (1 - q) ∈ R := fun q hq => sub_mem R.one_mem hq
  have hpsp : IsStarProjection p := isStarProjection_starProjection
  refine ⟨hpsp, ?_, ?_, ?_, ?_⟩
  · intro hpR
    apply lemA (1 - p) (sub_mem1 p hpR) hpsp.one_sub ?_ η
    · intro x
      refine ⟨inner ℂ η x / ((‖η‖ ^ 2 : ℝ) : ℂ), ?_⟩
      rw [sub_apply, one_apply, hp]
      abel
    · intro h0
      have : (1 - p) η = 0 := by rw [h0]; rfl
      rw [sub_apply, one_apply, hpη, sub_zero] at this
      exact hη this
  · intro q hq hqp hle
    by_contra hq1
    apply lemA (1 - q) (sub_mem1 q hq) hqp.one_sub (sub_ne_zero.mpr (Ne.symm hq1)) ((1 - q) η)
    intro x
    refine ⟨inner ℂ η x / ((‖η‖ ^ 2 : ℝ) : ℂ), ?_⟩
    have hx : x = p x + (inner ℂ η x / ((‖η‖ ^ 2 : ℝ) : ℂ)) • η := by rw [hp]; abel
    obtain ⟨y, hy⟩ := hle (LinearMap.mem_range_self (p : H →ₗ[ℂ] H) x)
    have hqq : q (q y) = q y := by
      have := congrArg (fun f : H →L[ℂ] H => f y) hqp.isIdempotentElem.eq
      simpa using this
    have hqpx : q (p x) = p x := by
      have hy' : q y = p x := hy
      rw [← hy', hqq]
    conv_lhs => rw [hx]
    rw [map_add, map_smul, sub_apply, one_apply, hqpx, sub_self, zero_add]
  · intro q hq hqp hq0
    by_contra hcon
    push Not at hcon
    have hqq : ∀ y, q (q y) = q y := by
      intro y
      have := congrArg (fun f : H →L[ℂ] H => f y) hqp.isIdempotentElem.eq
      simpa using this
    have key : ∀ z, q z = z → inner ℂ η z = 0 → z = 0 := by
      intro z hz hi
      by_contra hz0
      apply hcon z hz0 ⟨z, hpfix z hi⟩ ⟨z, hz⟩
    obtain ⟨y, hy⟩ : ∃ y, q y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq0 (ContinuousLinearMap.ext hall)
    have hiw : inner ℂ η (q y) ≠ 0 := fun h => hy (key _ (hqq y) h)
    apply lemA q hq hqp hq0 (q y)
    intro x
    refine ⟨(inner ℂ η (q y))⁻¹ * inner ℂ η (q x), ?_⟩
    have hv : inner ℂ η (q y) • q x - inner ℂ η (q x) • q y = 0 := by
      apply key
      · rw [map_sub, map_smul, map_smul, hqq, hqq]
      · rw [inner_sub_right, inner_smul_right, inner_smul_right]; ring
    rw [sub_eq_zero] at hv
    rw [← smul_smul, ← hv, smul_smul, inv_mul_cancel₀ hiw, one_smul]
  · intro q hq hqp hq0 hq1 hcomm
    have hqq : ∀ y, q (q y) = q y := by
      intro y
      have := congrArg (fun f : H →L[ℂ] H => f y) hqp.isIdempotentElem.eq
      simpa using this
    have h1 : p (q η) = 0 := by
      have := congrArg (fun f : H →L[ℂ] H => f η) hcomm.eq
      simp only [ContinuousLinearMap.mul_apply, hpη, map_zero] at this
      exact this
    set c := inner ℂ η (q η) / ((‖η‖ ^ 2 : ℝ) : ℂ) with hc
    have h2 : q η = c • η := by
      rw [hp] at h1
      exact sub_eq_zero.mp h1
    have h3 : (c * c - c) • η = 0 := by
      have := hqq η
      rw [h2, map_smul, h2, smul_smul] at this
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp h3 with h4 | h4
    · have h5 : c = 0 ∨ c = 1 := by
        have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h4
        rcases mul_eq_zero.mp this with h | h
        · left; exact h
        · right; exact sub_eq_zero.mp h
      rcases h5 with h5 | h5
      · apply hq0
        have := @hinj ⟨q, hq⟩ ⟨0, zero_mem R⟩ (by
          show q η = (0 : H →L[ℂ] H) η
          rw [h2, h5, zero_smul]; rfl)
        exact congrArg Subtype.val this
      · apply hq1
        have := @hinj ⟨1 - q, sub_mem1 q hq⟩ ⟨0, zero_mem R⟩ (by
          show (1 - q) η = (0 : H →L[ℂ] H) η
          rw [sub_apply, one_apply, h2, h5, one_smul, sub_self]; rfl)
        exact (sub_eq_zero.mp (congrArg Subtype.val this)).symm
    · exact hη h4

