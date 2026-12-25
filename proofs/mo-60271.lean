import OMAStatements.S_mo_60271
import Mathlib
namespace OMA_H_O
open Polynomial OMA.S_mo_60271

theorem two (R : Type) [CommRing R] (a0 a1 a2 a3 a4 u0 u1 v0 v1 : R) :
      (mumfordV v0 v1) ^ 2 - mumfordF a0 a1 a2 a3 a4 =
        mumfordU u0 u1 * mumfordQ a2 a3 a4 u0 u1 v1 +
          (C (mumfordR1 a0 a1 a2 a3 a4 u0 u1 v0 v1) * X +
            C (mumfordR0 a0 a1 a2 a3 a4 u0 u1 v0 v1)) := by
  simp only [mumfordV, mumfordF, mumfordU, mumfordQ, mumfordR1, mumfordR0, map_add, map_sub,
    map_mul, map_neg, map_pow, map_ofNat]
  ring

theorem three (R : Type) [CommRing R] (a0 a1 a2 a3 a4 u0 u1 v0 v1 : R) :
      mumfordU u0 u1 ∣ ((mumfordV v0 v1) ^ 2 - mumfordF a0 a1 a2 a3 a4) ↔
        (mumfordR0 a0 a1 a2 a3 a4 u0 u1 v0 v1 = 0 ∧
         mumfordR1 a0 a1 a2 a3 a4 u0 u1 v0 v1 = 0) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [Subsingleton.elim _ (0 : R[X]), Subsingleton.elim _ (0 : R)]
  rw [two R a0 a1 a2 a3 a4 u0 u1 v0 v1, (dvd_add_right (dvd_mul_right _ _))]
  constructor
  · intro h
    have hd : degree (mumfordU u0 u1) = 2 := by
      have := degree_quadratic (R := R) (b := u1) (c := u0) one_ne_zero
      simpa [mumfordU] using this
    have hm : (mumfordU u0 u1).Monic := by
      unfold mumfordU; monicity!
    have h0 : C (mumfordR1 a0 a1 a2 a3 a4 u0 u1 v0 v1) * X + C (mumfordR0 a0 a1 a2 a3 a4 u0 u1 v0 v1) = 0 := by
      by_contra hne
      exact hm.not_dvd_of_degree_lt hne ((degree_linear_le).trans_lt (by rw [hd]; decide)) h
    have e0 := congrArg (coeff · 0) h0
    have e1 := congrArg (coeff · 1) h0
    simp at e0 e1
    exact ⟨e0, e1⟩
  · rintro ⟨h0, h1⟩
    rw [h0, h1]; simp

end OMA_H_O
open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_60271.main := by
  refine ⟨fun R _ u v f hu => (Polynomial.modByMonic_eq_zero_iff_dvd hu).symm, two, three, ?_⟩
  intro R _ a0 a1 a2 a3 a4 u0 u1 v0 v1 ⟨h0, h1⟩
  simp only [OMA.S_mo_60271.mumfordR0, OMA.S_mo_60271.mumfordR1] at h0 h1
  constructor
  · linear_combination -h0
  · linear_combination -h1
