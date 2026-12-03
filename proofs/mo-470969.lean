import OMAStatements.S_mo_470969
import Mathlib

namespace OMA.W204

open OMA.S_mo_470969

lemma count_three (p : ℕ) [hp : Fact p.Prime] (h3 : p % 4 = 3) : count p = 1 := by
  unfold count
  rw [Finset.card_eq_one]
  refine ⟨(0, 0, 0), ?_⟩
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3'⟩
    have hy : y = 0 := by
      by_contra hy
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy (eq_neg_of_add_eq_zero_left h1) h3
    subst hy
    simp at h1 h3'
    exact ⟨h1, rfl, h3'⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp

lemma count_five : @count 5 ⟨by norm_num⟩ = 9 := by
  decide

end OMA.W204

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra hcon
  push Not at hcon
  have hS : Set.Infinite {p : ℕ | p.Prime ∧ (p : ZMod 4) = 3} :=
    Nat.infinite_setOfPred_prime_and_eq_mod (q := 4) (a := 3) (by decide)
  have hP : P = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (hS.image (Nat.cast_injective (R := ℚ)).injOn)
    rintro _ ⟨p, ⟨hp, hp3⟩, rfl⟩
    have h3 : p % 4 = 3 := by
      have := (ZMod.natCast_eq_natCast_iff' p 3 4).mp (by simpa using hp3)
      simpa using this
    have h := hcon p hp
    simp only [Set.mem_ofPred_eq, Polynomial.eval_one]
    rw [h]
    have : Fact p.Prime := ⟨hp⟩
    have := OMA.W204.count_three p h3
    exact_mod_cast this
  have h := hcon 5 (by norm_num)
  rw [hP, Polynomial.eval_one] at h
  have h5 := OMA.W204.count_five
  rw [h5] at h
  norm_num at h
