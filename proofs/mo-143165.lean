import OMAStatements.S_mo_143165
import Mathlib
-- Credit: @pankajarm

theorem OMA.S_mo_143165.coeff_theta (R : Type) [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (OMA.S_mo_143165.thetaOp R f) = (n : R) * PowerSeries.coeff n f := by
  unfold OMA.S_mo_143165.thetaOp
  rw [PowerSeries.coeff_mk]

theorem OMA.solution : type_of% @OMA.S_mo_143165.main := by
  refine ⟨fun R _ => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro f g
    ext n
    simp only [OMA.S_mo_143165.coeff_theta, map_add]
    ring
  · intro r f
    ext n
    simp only [OMA.S_mo_143165.coeff_theta, PowerSeries.coeff_smul, smul_eq_mul]
    ring
  · intro f g
    ext n
    rw [map_add, OMA.S_mo_143165.coeff_theta, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [OMA.S_mo_143165.coeff_theta, OMA.S_mo_143165.coeff_theta, ← hx]
    push_cast
    ring
  · intro n
    ext m
    rw [OMA.S_mo_143165.coeff_theta, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
    split_ifs with h
    · subst h; simp
    · simp
  · intro R _ _ _ f
    constructor
    · intro h
      refine ⟨PowerSeries.coeff 0 f, ?_⟩
      ext n
      rw [PowerSeries.coeff_C]
      split_ifs with hn
      · subst hn; rfl
      · have := congrArg (PowerSeries.coeff n) h
        rw [OMA.S_mo_143165.coeff_theta, map_zero] at this
        rcases mul_eq_zero.1 this with h1 | h1
        · exact absurd (by exact_mod_cast h1 : n = 0) hn
        · exact h1
    · rintro ⟨c, rfl⟩
      ext n
      rw [OMA.S_mo_143165.coeff_theta, PowerSeries.coeff_C, map_zero]
      split_ifs with hn
      · subst hn; simp
      · simp
