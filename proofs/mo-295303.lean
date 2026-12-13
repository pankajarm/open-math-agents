import OMAStatements.S_mo_295303
import Mathlib
-- Credit: @pankajarm

theorem OMA.helper_295303_nocompl (p : ℕ) [Fact p.Prime] :
    ¬ ∃ K : Ideal ℤ_[p], IsCompl (Ideal.span {(p : ℤ_[p])}) K := by
  rintro ⟨K, hK⟩
  have hp0 : (p : ℤ_[p]) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hKbot : K = ⊥ := by
    rw [eq_bot_iff]
    intro k hk
    have h1 : (p : ℤ_[p]) * k ∈ Ideal.span {(p : ℤ_[p])} :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    have h2 : (p : ℤ_[p]) * k ∈ K := Ideal.mul_mem_left _ _ hk
    have h3 : (p : ℤ_[p]) * k ∈ Ideal.span {(p : ℤ_[p])} ⊓ K := ⟨h1, h2⟩
    rw [hK.inf_eq_bot] at h3
    have h4 : (p : ℤ_[p]) * k = 0 := h3
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h hp0
    · simp [h]
  have htop := hK.sup_eq_top
  rw [hKbot, sup_bot_eq, Ideal.span_singleton_eq_top] at htop
  exact PadicInt.p_nonunit htop

theorem OMA.solution : type_of% @OMA.S_mo_295303.main := by
  intro p _
  refine ⟨OMA.helper_295303_nocompl p, ?_⟩
  intro hs
  obtain ⟨K, hK⟩ := exists_isCompl (Ideal.span {(p : ℤ_[p])} : Submodule ℤ_[p] ℤ_[p])
  exact OMA.helper_295303_nocompl p ⟨K, hK⟩
