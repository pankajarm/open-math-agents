import OMAStatements.S_mo_432381_c2
import Mathlib

namespace W4_432381

open Polynomial

lemma eval_F (p : ℕ) [Fact p.Prime] (u a : ℤ_[p]) :
    aeval a ((X ^ p - C u : Polynomial ℤ_[p])) = a ^ p - u := by
  simp

lemma eval_dF (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) :
    aeval (1 : ℤ_[p]) (derivative (X ^ p - C u : Polynomial ℤ_[p])) = (p : ℤ_[p]) := by
  simp [derivative_X_pow]

lemma root (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) (hu : ‖u - 1‖ < ‖(p : ℤ_[p])‖ ^ 2) :
    ∃! z : ℤ_[p], z ^ p = u ∧ ‖z - 1‖ < ‖(p : ℤ_[p])‖ := by
  set F : Polynomial ℤ_[p] := X ^ p - C u with hF
  have hnorm : ‖aeval (1 : ℤ_[p]) F‖ < ‖aeval (1 : ℤ_[p]) (derivative F)‖ ^ 2 := by
    rw [hF, eval_F, eval_dF, one_pow, norm_sub_rev]
    exact hu
  obtain ⟨z, hz, hz1, _, huniq⟩ := hensels_lemma hnorm
  rw [hF, eval_dF] at hz1 huniq
  rw [hF, eval_F, sub_eq_zero] at hz
  refine ⟨z, ⟨hz, hz1⟩, ?_⟩
  rintro z' ⟨h1, h2⟩
  apply huniq z' _ h2
  rw [eval_F, h1, sub_self]

end W4_432381

theorem OMA.solution : type_of% @OMA.S_mo_432381_c2.main := by
  intro p _ u hu
  exact W4_432381.root p u hu
