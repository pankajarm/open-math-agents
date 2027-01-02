import OMAStatements.S_oeis_a126362_c2
import Mathlib

/-!
Route. Part (i) is this edition's: sorting the smooth strings of length k+1 by their first digit
d, their number is entry d of `adjacency ^ k *ᵥ ones`. For k = 0 there is one string per digit;
a smooth string of length k+2 starting at d is d followed by a smooth string of length k+1 whose
first digit differs from d by at most one, which is one more factor of `adjacency`. Summing over
d gives `a (k+1)`; the empty string gives `a 0 = 1`. The cons/tail bijection follows our lane 2's
completing edition of A126364.

Part (ii) is the earlier edition's proof on upstream main (proofs/oeis-a126362.lean), copied
with the namespace changed. Credit: @Heart-galaxy for the earlier statement, and the authors of
that proof.
-/

namespace OMA.P_oeis_a126362_c2

open Finset Matrix PowerSeries OMA.S_oeis_a126362_c2

lemma smooth_cons {k : ℕ} (d : Fin 8) (w : Fin (k + 1) → Fin 8) :
    Smooth (Fin.cons d w : Fin (k + 2) → Fin 8) ↔
      ((d : ℕ) ≤ w 0 + 1 ∧ (w 0 : ℕ) ≤ d + 1) ∧ Smooth w := by
  constructor
  · intro h
    refine ⟨?_, fun i j hij => ?_⟩
    · have := h 0 1 (by simp)
      simpa using this
    · have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨h0, h⟩ i j hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have hj : j = 1 := by ext; simp at hij; simp [hij]
      subst hj
      simpa using h0
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp at hij
      · simp only [Fin.cons_succ]
        exact h i' j' (by simpa using hij)

lemma count_first (k : ℕ) (d : Fin 8) :
    ((Finset.univ.filter fun w : Fin (k + 1) → Fin 8 => Smooth w ∧ w 0 = d).card : ℤ) =
      (adjacency ^ k *ᵥ ones) d := by
  induction k generalizing d with
  | zero =>
    rw [pow_zero, one_mulVec]
    simp only [ones]
    rw [Nat.cast_eq_one, Finset.card_eq_one]
    refine ⟨fun _ => d, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩; funext i; rw [Fin.fin_one_eq_zero i, h]
    · rintro rfl; refine ⟨?_, rfl⟩
      intro i j hij; have := j.isLt; omega
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, Matrix.mulVec, dotProduct]
    have hmaps : ((Finset.univ.filter fun w : Fin (k + 2) → Fin 8 => Smooth w ∧ w 0 = d :
        Finset _) : Set (Fin (k + 2) → Fin 8)).MapsTo (fun w => w 1) (Finset.univ : Finset (Fin 8)) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← ih e]
    simp only [adjacency, Matrix.of_apply]
    split_ifs with hde
    · rw [one_mul, Nat.cast_inj]
      refine Finset.card_bij' (fun w _ => Fin.tail w) (fun w' _ => Fin.cons d w') ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        obtain ⟨⟨hs, h0⟩, h1⟩ := hw
        rw [← Fin.cons_self_tail w, h0, smooth_cons] at hs
        exact ⟨hs.2, by simpa [Fin.tail] using h1⟩
      · intro w' hw'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
        refine ⟨⟨(smooth_cons d w').mpr ⟨?_, hw'.1⟩, by simp⟩, ?_⟩
        · rw [hw'.2]; exact hde
        · simpa using hw'.2
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [← hw.1.2]; exact Fin.cons_self_tail w
      · intro w' _; exact Fin.tail_cons _ _
    · rw [zero_mul, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hwS h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwS
      obtain ⟨hs, h0⟩ := hwS
      rw [← Fin.cons_self_tail w, h0, smooth_cons] at hs
      apply hde
      have : Fin.tail w 0 = e := by simpa [Fin.tail] using h1
      rw [this] at hs
      exact hs.1

theorem N_eq (n : ℕ) : (N n : ℤ) = a n := by
  rcases n with _ | k
  · rw [N, a, Nat.cast_eq_one, Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · rintro rfl i; exact i.elim0
  · rw [N, a]
    have hmaps : ((Finset.univ.filter fun w : Fin (k + 1) → Fin 8 => Smooth w :
        Finset _) : Set (Fin (k + 1) → Fin 8)).MapsTo (fun w => w 0) (Finset.univ : Finset (Fin 8)) :=
      fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← count_first k d, Finset.filter_filter]

/-! The earlier edition's proof of its main, from upstream main, namespace changed. -/

lemma F : adjacency ^ 4 *ᵥ ones = (5 : ℤ) • (adjacency ^ 3 *ᵥ ones) - (6 : ℤ) • (adjacency ^ 2 *ᵥ ones) - adjacency *ᵥ ones + (2 : ℤ) • ones := by
  decide

lemma R (m : ℕ) : a (m + 5) = 5 * a (m + 4) - 6 * a (m + 3) - a (m + 2) + 2 * a (m + 1) := by
  simp only [a, pow_add adjacency m, ← mulVec_mulVec, F, mulVec_add, mulVec_sub, mulVec_smul]
  simp [sum_add_distrib, sum_sub_distrib, mul_sum]

theorem parent_part : (∀ n : ℕ, 4<n → a n=5*a (n-1)-6*a (n-2)-a (n-3)+2*a (n-4)) ∧
    denominator*generating=numerator := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact R m
  · ext (_ | _ | _ | _ | _ | m) <;>
      simp only [denominator, numerator, generating, add_mul, sub_mul, neg_mul, mul_assoc,
        map_add, map_sub, map_neg, coeff_C_mul] <;>
      simp (disch := omega) [coeff_X_pow_mul', coeff_succ_X_mul, coeff_X, coeff_X_pow,
        coeff_one, Nat.reduceSubDiff] <;> try decide
    linarith [R m]

end OMA.P_oeis_a126362_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a126362_c2.main :=
  ⟨OMA.P_oeis_a126362_c2.N_eq, OMA.P_oeis_a126362_c2.parent_part⟩
