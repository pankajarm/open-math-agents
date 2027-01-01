import OMAStatements.S_mo_290131_c2
import Mathlib

namespace TraceMult290131

/-- on a space of dimension at most one the trace is multiplicative. -/
lemma trace_mul_of_finrank_le_one (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (h : Module.finrank ℂ V ≤ 1) (f g : Module.End ℂ V) :
    LinearMap.trace ℂ V (f * g) = LinearMap.trace ℂ V f * LinearMap.trace ℂ V g := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · have hs : Subsingleton V := Module.finrank_zero_iff.mp h0
    have hf : f = 0 := by ext x; exact Subsingleton.elim _ _
    subst hf
    simp
  · let b := Module.finBasisOfFinrankEq ℂ V h1
    rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b,
      LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul]
    rw [Matrix.trace_fin_one, Matrix.trace_fin_one, Matrix.trace_fin_one, Matrix.mul_apply,
      Fin.sum_univ_one]

end TraceMult290131

theorem OMA.solution : type_of% @OMA.S_mo_290131_c2.main := by
  intro G _ V _ _ _ ρ
  constructor
  · intro h
    have h1 := h 1 1
    rw [mul_one, map_one, LinearMap.trace_one] at h1
    -- `d = d * d` in `ℂ` forces `d ∈ {0, 1}`
    have hd : ((Module.finrank ℂ V : ℕ) : ℂ) * (((Module.finrank ℂ V : ℕ) : ℂ) - 1) = 0 := by
      linear_combination -h1
    rcases mul_eq_zero.mp hd with h0 | h0
    · have : Module.finrank ℂ V = 0 := by exact_mod_cast h0
      omega
    · have : ((Module.finrank ℂ V : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by
        rw [Nat.cast_one]; linear_combination h0
      have : Module.finrank ℂ V = 1 := by exact_mod_cast this
      omega
  · intro h a b
    rw [map_mul]
    exact TraceMult290131.trace_mul_of_finrank_le_one V h _ _
