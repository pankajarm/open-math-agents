import OMAStatements.S_mo_168669
import Mathlib

theorem OMA.S168669_pos_eq :
    OMA.S_mo_168669.pos = Set.range (fun t : ℝ => (Real.cosh t, Real.sinh t)) := by
  ext ⟨x, y⟩
  simp only [OMA.S_mo_168669.pos, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Real.arsinh y, ?_, Real.sinh_arsinh y⟩
    rw [Real.cosh_arsinh]
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos h2]
    nlinarith
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨by nlinarith [Real.cosh_sq t], Real.cosh_pos t⟩

theorem OMA.S168669_neg_eq :
    OMA.S_mo_168669.neg = Set.range (fun t : ℝ => (-Real.cosh t, Real.sinh t)) := by
  ext ⟨x, y⟩
  simp only [OMA.S_mo_168669.neg, Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Real.arsinh y, ?_, Real.sinh_arsinh y⟩
    rw [Real.cosh_arsinh, neg_eq_iff_eq_neg]
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith)]
    nlinarith
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨by nlinarith [Real.cosh_sq t], by linarith [Real.cosh_pos t]⟩

theorem OMA.solution : type_of% @OMA.S_mo_168669.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [OMA.S168669_pos_eq]
    exact isConnected_range (by fun_prop)
  · rw [OMA.S168669_neg_eq]
    exact isConnected_range (by fun_prop)
  · rw [Set.disjoint_left]
    rintro p ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  · ext ⟨x, y⟩
    simp only [OMA.S_mo_168669.pos, OMA.S_mo_168669.neg, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy x 0 with hx | hx | hx
      · exact Or.inr ⟨h, hx⟩
      · subst hx; nlinarith
      · exact Or.inl ⟨h, hx⟩

