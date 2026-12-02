import OMAStatements.S_mo_504267
import Mathlib

theorem OMA.Snipe504267.natDeg (p : ℕ) (hp : p.Prime) :
    (Polynomial.X ^ 2 + 1 : Polynomial (ZMod p)).natDegree = 2 := by
  have := Fact.mk hp
  rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_pow_add_C

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_504267.main := by
  constructor
  · apply Set.Infinite.mono _ (Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 1) isUnit_one)
    rintro p ⟨hp, hp1⟩
    refine ⟨hp, ?_⟩
    have := Fact.mk hp
    have hmod : p % 4 = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' p 1 4).mp (by simpa using hp1)
      simpa using this
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    obtain ⟨r, hr⟩ := hsq
    intro hirr
    have hroot : IsRoot (X ^ 2 + 1 : (ZMod p)[X]) r := by
      simp [IsRoot, sq, ← hr]
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
    have h2 := OMA.Snipe504267.natDeg p hp
    rw [Polynomial.degree_eq_natDegree (Irreducible.ne_zero hirr), h2] at h1
    exact absurd h1 (by decide)
  · apply Set.Infinite.mono _ (Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 3)
      (by decide))
    rintro p ⟨hp, hp3⟩
    refine ⟨hp, ?_⟩
    have := Fact.mk hp
    have hmod : p % 4 = 3 := by
      have := (ZMod.natCast_eq_natCast_iff' p 3 4).mp (by simpa using hp3)
      simpa using this
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [OMA.Snipe504267.natDeg p hp]; decide
    · intro x hx
      have : IsSquare (-1 : ZMod p) := by
        refine ⟨x, ?_⟩
        simp [IsRoot] at hx
        linear_combination (-1 : ZMod p) * hx
      exact (ZMod.exists_sq_eq_neg_one_iff.mp this) hmod

