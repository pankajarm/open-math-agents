import OMAStatements.S_mo_403015_c2
import Mathlib

namespace MO403015D

open Polynomial

lemma val {R : Type} [Semiring R] (φ : ℕ[X] →+* R) (p : ℕ[X]) :
    φ p = ∑ n ∈ p.support, (p.coeff n : R) * φ X ^ n := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_pow]
  congr 1
  have : (C (p.coeff n) : ℕ[X]) = ((p.coeff n : ℕ) : ℕ[X]) := by simp
  rw [this, map_natCast]

end MO403015D

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_403015_c2.main := by
  intro R _ r
  let φ : ℕ[X] →+* R := eval₂RingHom' (Nat.castRingHom R) r (fun a => Nat.cast_commute a r)
  have hX : φ X = r := by simp [φ]
  refine ⟨φ, ⟨hX, fun p => ?_⟩, ?_⟩
  · rw [MO403015D.val φ p, hX]
  · intro ψ hψ
    refine Polynomial.ringHom_ext (fun a => ?_) (by rw [hψ, hX])
    have : (C a : ℕ[X]) = ((a : ℕ) : ℕ[X]) := by simp
    rw [this, map_natCast, map_natCast]
