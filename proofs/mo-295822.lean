import OMAStatements.S_mo_295822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295822.main := by
  intro K _ _ _ _ h3
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 3 := by
    rw [IsGalois.card_aut_eq_finrank]; exact h3
  haveI : Finite (K ≃ₐ[ℚ] K) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨σ, hσ⟩ : ∃ σ : K ≃ₐ[ℚ] K, σ ≠ 1 := by
    by_contra hc
    push_neg at hc
    have : Subsingleton (K ≃ₐ[ℚ] K) := ⟨fun a b => by rw [hc a, hc b]⟩
    have := Finite.card_le_one_iff_subsingleton.mpr this
    omega
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have hσ3 : σ ^ 3 = 1 := by rw [← hcard]; exact pow_card_eq_one'
  have hσ3v : ∀ v : K, σ (σ (σ v)) = v := by
    intro v
    have := congrArg (fun τ : K ≃ₐ[ℚ] K => τ v) hσ3
    simpa [pow_succ] using this
  -- a non-rational element
  obtain ⟨u, hu⟩ : ∃ u : K, ∀ q : ℚ, u ≠ algebraMap ℚ K q := by
    by_contra hc
    push_neg at hc
    have : (⊥ : Subalgebra ℚ K) = ⊤ := by
      ext u
      simp only [Algebra.mem_top, iff_true]
      obtain ⟨q, hq⟩ := hc u
      rw [hq]; exact Subalgebra.algebraMap_mem _ q
    rw [Subalgebra.bot_eq_top_iff_finrank_eq_one] at this
    omega
  let L : K →ₗ[ℚ] K := LinearMap.id + σ.toLinearMap
  have hL : ∀ v, L v = v + σ v := fun v => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : σ v = -v := by
      have : v + σ v = 0 := by rw [← hL]; exact hv
      linear_combination this
    have h2 : σ (σ (σ v)) = -v := by simp only [h1, map_neg, neg_neg]
    rw [hσ3v] at h2
    have : (2 : K) * v = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by norm_num)
    · exact h
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨v, hv⟩ := hsurj (u * σ u / 2)
  have hv' : v + σ v = u * σ u / 2 := by rw [← hL]; exact hv
  refine ⟨σ, hσ, ![1, σ u, σ v], ![1, u, v], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination 2 * hv'
  · rintro ⟨c, r, hr⟩
    have h0 := hr 0
    have h1 := hr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    have hr0 : r 0 ≠ 0 := by
      intro h; rw [h, map_zero, mul_zero] at h0; exact one_ne_zero h0
    apply hu (r 1 / r 0)
    have hc : c = (algebraMap ℚ K (r 0))⁻¹ := by
      exact eq_inv_of_mul_eq_one_left h0.symm
    have : σ u = algebraMap ℚ K (r 1 / r 0) := by
      rw [h1, hc, map_div₀]; ring
    have := congrArg σ.symm this
    simpa using this
  · rintro ⟨c, r, hr⟩
    have h0 := hr 0
    have h1 := hr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    have hr0 : r 0 ≠ 0 := by
      intro h; rw [h, map_zero, mul_zero] at h0; exact one_ne_zero h0
    apply hu (r 1 / r 0)
    have hc : c = (algebraMap ℚ K (r 0))⁻¹ := by
      exact eq_inv_of_mul_eq_one_left h0.symm
    rw [h1, hc, map_div₀]; ring
