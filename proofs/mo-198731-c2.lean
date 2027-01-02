import OMAStatements.S_mo_198731_c2
import Mathlib

namespace NaiveDisk198731

open Filter Topology OMA.S_mo_198731_c2

lemma val_eps (k : Type) [Field k] (v : Valuation (DualNumber k) NNReal) :
    v DualNumber.eps = 0 := by
  have h : v DualNumber.eps ^ 2 = 0 := by
    rw [← map_pow, pow_two, DualNumber.eps_mul_eps, map_zero]
  exact pow_eq_zero_iff (by norm_num) |>.mp h

end NaiveDisk198731

open Filter Topology NaiveDisk198731 in
theorem OMA.solution : type_of% @OMA.S_mo_198731_c2.main := by
  refine ⟨?_, ?_⟩
  · intro A _ r hr
    ext f
    simp only [Set.mem_univ, iff_true]
    intro v hv
    have hpow : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n => by positivity) (fun n => ?_)
    calc v (PowerSeries.coeff n f) * r ^ n ≤ 1 * r ^ n := by gcongr; exact hv _
      _ = r ^ n := one_mul _
  · intro k _ r
    refine ⟨?_, ?_⟩
    · intro v _
      have : (fun n : ℕ => v (PowerSeries.coeff n
          (PowerSeries.mk (fun _ => (DualNumber.eps : DualNumber k)))) * r ^ n) = fun _ => 0 := by
        funext n
        rw [PowerSeries.coeff_mk, val_eps, zero_mul]
      rw [this]
      exact tendsto_const_nhds
    · rintro ⟨p, hp⟩
      have h := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
      rw [Polynomial.coeff_coe, PowerSeries.coeff_mk,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)] at h
      have h2 := congrArg TrivSqZeroExt.snd h
      simp at h2
