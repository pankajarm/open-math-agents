import OMAStatements.S_mo_268215
import Mathlib

namespace OMA_H_S

open PowerSeries

lemma D {R : Type} [CommRing R] (Z : PowerSeries R) :
    PowerSeries.mk (fun n => ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) Z) =
      PowerSeries.derivative R Z := by
  ext n
  rw [coeff_mk, coeff_derivative]
  push_cast; ring

end OMA_H_S

open PowerSeries OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_268215.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ _ Z N _
    have key : ∀ n, coeff n (Z * PowerSeries.mk (fun n => N (n + 1))) =
        ∑ k ∈ Finset.range (n + 1), coeff (n - k) Z * N (k + 1) := by
      intro n
      rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_mk, mul_comm]
    rw [PowerSeries.ext_iff]
    refine forall_congr' fun n => ?_
    rw [coeff_mk, key]
  · intro R _ _ Z N M h0 hN hM n
    have hu : IsUnit Z := by
      rw [isUnit_iff_constantCoeff, h0]; exact isUnit_one
    have := congrArg (coeff n) (hu.mul_left_cancel (hN.symm.trans hM))
    simpa using this
  · intro R _ _ Z1 Z2 N1 N2 h1 h2
    rw [D] at h1 h2 ⊢
    have e : PowerSeries.mk (fun n => N1 (n + 1) + N2 (n + 1)) =
        PowerSeries.mk (fun n => N1 (n + 1)) + PowerSeries.mk (fun n => N2 (n + 1)) := by
      ext n; simp
    rw [Derivation.leibniz, h1, h2, e, smul_eq_mul, smul_eq_mul]
    ring
  · intro R _ _ c
    ext n
    rw [coeff_mk, coeff_mk, coeff_mul]
    have : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff p.1 (PowerSeries.mk (fun m => c ^ m)) *
          coeff p.2 (PowerSeries.mk (fun n => c ^ (n + 1))) = c ^ (n + 1) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_mk, coeff_mk, ← pow_add, ← add_assoc, hp]
    rw [Finset.sum_congr rfl this]
    simp
  · intro R S _ _ _ _ μ Z N h
    have := congrArg (PowerSeries.map μ) h
    rw [map_mul] at this
    have e : PowerSeries.map μ (PowerSeries.mk (fun n => N (n + 1))) =
        PowerSeries.mk (fun n => μ (N (n + 1))) := by
      ext n; simp
    rw [e] at this
    rw [← this]
    ext n
    simp only [coeff_map, coeff_mk, map_mul, map_natCast]
