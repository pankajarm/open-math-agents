import OMAStatements.S_mo_339079_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs

open OMA.S_mo_339079_c2

namespace FlagCharts

variable {R : Type} [CommRing R] {c : Chart R} {n : ℕ}

private lemma step (h : Edges n c) (k : ℕ) : graph n c k ⊆ graph n c (k+1) := by
  intro v hv
  refine ⟨hv.1, ?_⟩
  intro i hi hin
  rw [hv.2 i (by omega) hin, Finset.sum_range_succ, hv.2 k le_rfl (by omega),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h k i j (Finset.mem_range.mp hj) hi hin, add_mul, mul_assoc]

private lemma chains (hc : Blocks n c) :
    Edges n c ↔ ∀ k l, k ≤ l → l ≤ n → graph n c k ⊆ graph n c l := by
  constructor
  · intro h k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact fun _ _ hv => hv
    | succ m _ ih =>
      intro hm v hv
      exact step h m (ih (by omega) hv)
  · intro h k i j hj hki hin
    let v : ℕ → R := fun t => if t < k then (if j = t then 1 else 0) else c k t j
    have test (l r : ℕ) :
        ∑ t ∈ Finset.range k, c l r t * v t = c l r j := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
      · simp [v, hj]
      · intro t ht hne
        simp [v, Finset.mem_range.mp ht, Ne.symm hne]
    have vm : v ∈ graph n c k := by
      constructor
      · intro t ht
        dsimp [v]
        rw [if_neg (by omega), hc k t j (by omega)]
      · intro t ht _
        rw [test]
        exact if_neg (by omega)
    have eq := (h k (k+1) (by omega) (by omega) vm).2 i hki hin
    rw [Finset.sum_range_succ, test] at eq
    simpa only [v, if_neg (show ¬ i < k by omega), if_neg (lt_irrefl k)] using eq

private def triangle (b : ℕ → ℕ → R) : ℕ → ℕ → ℕ → ℕ → R
  | 0, _, i, j => b i j
  | m+1, k, i, j => triangle b m (k+1) i j + triangle b m (k+1) i k * b k j

private def make (n : ℕ) (b : ℕ → ℕ → R) : Chart R :=
  fun k i j => if j < k ∧ k ≤ i ∧ i < n then triangle b (i-k) k i j else 0

private lemma exists_chart (n : ℕ) (b : ℕ → ℕ → R) :
    Coordinates n b (make n b) := by
  have diag : ∀ i j, j < i → i < n → make n b i i j = b i j := by
    intro i j hj hi
    rw [make, if_pos ⟨hj, le_rfl, hi⟩, Nat.sub_self, triangle]
  refine ⟨fun k i j h => if_neg h, ?_, diag⟩
  intro k i j hj hki hi
  rw [diag k j hj (by omega)]
  unfold make
  rw [if_pos ⟨hj, hki.le, hi⟩, if_pos ⟨by omega, hki, hi⟩, if_pos ⟨by omega, hki, hi⟩,
    show i-k = i-(k+1)+1 by omega, triangle]

private lemma unique_chart {a : Chart R} {b : ℕ → ℕ → R}
    (ha : Coordinates n b a) (hc : Coordinates n b c) : a = c := by
  have agree : ∀ m k i j, i - k = m → j < k → k ≤ i → i < n → a k i j = c k i j := by
    intro m
    induction m with
    | zero =>
      intro k i j hm hj hk hi
      have hik : i = k := by omega
      subst i
      rw [ha.2.2 k j hj hi, hc.2.2 k j hj hi]
    | succ m ih =>
      intro k i j hm hj hk hi
      have h : k < i := by omega
      rw [ha.2.1 k i j hj h hi, hc.2.1 k i j hj h hi,
        ha.2.2 k j hj (by omega), hc.2.2 k j hj (by omega),
        ih (k+1) i j (by omega) (by omega) h hi,
        ih (k+1) i k (by omega) (by omega) h hi]
  funext k i j
  by_cases h : j < k ∧ k ≤ i ∧ i < n
  · exact agree (i-k) k i j rfl h.1 h.2.1 h.2.2
  · rw [ha.1 k i j h, hc.1 k i j h]

end FlagCharts

open FlagCharts

theorem OMA.solution : type_of% @OMA.S_mo_339079_c2.main := by
  intro R _ n hn
  refine ⟨fun _ hb => chains hb, ?_, ?_⟩
  · intro b
    exact ⟨make n b, exists_chart n b, fun _ hd => unique_chart hd (exists_chart n b)⟩
  · intro S _ f b c hc
    refine ⟨?_, ?_, ?_⟩
    · intro k i j h
      dsimp only
      rw [hc.1 k i j h, map_zero]
    · intro k i j hj hk hi
      dsimp only
      rw [hc.2.1 k i j hj hk hi, map_add, map_mul]
    · intro i j hj hi
      dsimp only
      rw [hc.2.2 i j hj hi]

