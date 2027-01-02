import OMAStatements.S_oeis_a345135_c2
import Mathlib

namespace Lane2A345135

open OMA.S_oeis_a345135_c2 Finset

theorem depthSum_eq : ∀ (t : BinTree) (d : ℕ), depthSum d t = depthSum 0 t + d * leaves t
  | .leaf, d => by simp [depthSum, leaves]
  | .node l r, d => by
    rw [depthSum, depthSum, depthSum_eq l (d + 1), depthSum_eq r (d + 1), depthSum_eq l 1,
      depthSum_eq r 1, leaves]
    ring

theorem sackin_node (l r : BinTree) :
    sackin (.node l r) = sackin l + sackin r + leaves l + leaves r := by
  simp only [sackin, depthSum]
  rw [depthSum_eq l 1, depthSum_eq r 1]
  ring

theorem sackin_leaf : sackin .leaf = 0 := rfl

theorem leaves_pos : ∀ t : BinTree, 1 ≤ leaves t
  | .leaf => le_refl 1
  | .node l r => by have := leaves_pos l; simp only [leaves]; omega

/-- Lower bound: `sackin t + 2^(k+1) ≥ (k+2) * leaves t` for every `k`. -/
theorem lower : ∀ (t : BinTree) (k : ℕ), (k + 2) * leaves t ≤ sackin t + 2 ^ (k + 1)
  | .leaf, k => by
    rw [sackin_leaf, leaves]
    have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    omega
  | .node l r, 0 => by
    have h1 := lower l 0
    have h2 := lower r 0
    have := leaves_pos l
    have := leaves_pos r
    rw [sackin_node, leaves]
    norm_num at h1 h2 ⊢
    omega
  | .node l r, k + 1 => by
    have h1 := lower l k
    have h2 := lower r k
    rw [sackin_node, leaves, pow_succ]
    nlinarith

/-- The complete-level trees: all leaves at depth `k` or `k + 1`. -/
def L : ℕ → Finset BinTree
  | 0 => Finset.cons BinTree.leaf {BinTree.node .leaf .leaf} (by simp)
  | k + 1 => (L k ×ˢ L k).map ⟨fun p => .node p.1 p.2, fun p q h => by
      cases p; cases q; simp only [BinTree.node.injEq] at h; rw [h.1, h.2]⟩

theorem mem_L_succ (k : ℕ) (t : BinTree) :
    t ∈ L (k + 1) ↔ ∃ l r, l ∈ L k ∧ r ∈ L k ∧ t = .node l r := by
  simp only [L, mem_map, mem_product, Function.Embedding.coeFn_mk, Prod.exists]
  constructor
  · rintro ⟨l, r, ⟨hl, hr⟩, rfl⟩; exact ⟨l, r, hl, hr, rfl⟩
  · rintro ⟨l, r, hl, hr, rfl⟩; exact ⟨l, r, ⟨hl, hr⟩, rfl⟩

/-- Level trees have the extremal Sackin index and leaf counts in `[2^k, 2^(k+1)]`. -/
theorem level_props : ∀ (k : ℕ) (t : BinTree), t ∈ L k →
    sackin t + 2 ^ (k + 1) = (k + 2) * leaves t ∧ 2 ^ k ≤ leaves t ∧ leaves t ≤ 2 ^ (k + 1)
  | 0, t, h => by
    simp only [L, mem_cons, mem_singleton] at h
    rcases h with rfl | rfl <;> simp [sackin_node, sackin_leaf, leaves]
  | k + 1, t, h => by
    obtain ⟨l, r, hl, hr, rfl⟩ := (mem_L_succ k t).1 h
    obtain ⟨a1, a2, a3⟩ := level_props k l hl
    obtain ⟨b1, b2, b3⟩ := level_props k r hr
    rw [sackin_node, leaves, pow_succ 2 (k + 1)]
    rw [pow_succ] at a1 b1 a3 b3 ⊢
    refine ⟨by nlinarith, by omega, by omega⟩

/-- Equality in the lower bound, with `leaves t` in range, forces a level tree. -/
theorem eq_level : ∀ (t : BinTree) (k : ℕ), 2 ^ k ≤ leaves t → leaves t ≤ 2 ^ (k + 1) →
    sackin t + 2 ^ (k + 1) = (k + 2) * leaves t → t ∈ L k
  | .leaf, k, h1, _, _ => by
    rw [leaves] at h1
    have : k = 0 := by
      by_contra hk
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    subst this
    simp [L]
  | .node l r, 0, _, h2, _ => by
    have := leaves_pos l
    have := leaves_pos r
    rw [leaves] at h2
    norm_num at h2
    have hl : leaves l = 1 := by omega
    have hr : leaves r = 1 := by omega
    have el : l = .leaf := by
      cases l with
      | leaf => rfl
      | node a b => have := leaves_pos a; have := leaves_pos b; simp only [leaves] at hl; omega
    have er : r = .leaf := by
      cases r with
      | leaf => rfl
      | node a b => have := leaves_pos a; have := leaves_pos b; simp only [leaves] at hr; omega
    subst el er
    simp [L]
  | .node l r, k + 1, h1, h2, h3 => by
    rw [mem_L_succ]
    refine ⟨l, r, ?_, ?_, rfl⟩
    · have bl := lower l k
      have br := lower r k
      have up := lower l (k + 1)
      rw [sackin_node, leaves] at h3
      rw [leaves] at h1 h2
      have hl : sackin l + 2 ^ (k + 1) = (k + 2) * leaves l := by
        simp only [pow_succ] at *; nlinarith
      refine eq_level l k ?_ ?_ hl
      · rcases k with _ | k
        · have := leaves_pos l; simpa using this
        · have low := lower l k
          by_contra hc
          simp only [pow_succ, not_le] at *
          nlinarith
      · by_contra hc
        simp only [pow_succ, not_le] at *
        nlinarith
    · have bl := lower l k
      have br := lower r k
      have up := lower r (k + 1)
      rw [sackin_node, leaves] at h3
      rw [leaves] at h1 h2
      have hr : sackin r + 2 ^ (k + 1) = (k + 2) * leaves r := by
        simp only [pow_succ] at *; nlinarith
      refine eq_level r k ?_ ?_ hr
      · rcases k with _ | k
        · have := leaves_pos r; simpa using this
        · have low := lower r k
          by_contra hc
          simp only [pow_succ, not_le] at *
          nlinarith
      · by_contra hc
        simp only [pow_succ, not_le] at *
        nlinarith

/-- The leaf-count generating polynomial of the level trees. -/
noncomputable def P (k : ℕ) : Polynomial ℕ := ∑ t ∈ L k, Polynomial.X ^ leaves t

theorem P_eq (k : ℕ) : P k = Polynomial.X ^ (2 ^ k) * (1 + Polynomial.X) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp [P, L, leaves]
    ring
  | succ k ih =>
    have h : P (k + 1) = P k ^ 2 := by
      simp only [P, L, sum_map, sq, sum_mul_sum, sum_product]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      show Polynomial.X ^ (leaves x + leaves y) = _
      rw [pow_add]
    rw [h, ih, pow_succ 2 k, pow_mul, pow_mul]
    ring

theorem card_level (k n : ℕ) (hn : 2 ^ k ≤ n) :
    ((L k).filter (fun t => leaves t = n)).card = (2 ^ k).choose (n - 2 ^ k) := by
  have h1 : (P k).coeff n = ((L k).filter (fun t => leaves t = n)).card := by
    rw [P, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    rw [sum_boole]
    simp [eq_comm]
  rw [← h1, P_eq, Polynomial.coeff_X_pow_mul', if_pos hn, Polynomial.coeff_one_add_X_pow]
  simp

theorem min_eq (n : ℕ) (hn : 1 ≤ n) :
    minSackinTrees n = ↑((L (Nat.log 2 n)).filter (fun t => leaves t = n)) := by
  set k := Nat.log 2 n
  have hk1 : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hk2 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hpos : 0 < ((L k).filter (fun t => leaves t = n)).card := by
    rw [card_level k n hk1]
    apply Nat.choose_pos
    rw [pow_succ] at hk2
    omega
  obtain ⟨t0, ht0⟩ := card_pos.1 hpos
  rw [mem_filter] at ht0
  obtain ⟨s0, -, -⟩ := level_props k t0 ht0.1
  ext t
  simp only [minSackinTrees, Set.mem_ofPred_eq, coe_filter]
  constructor
  · rintro ⟨hl, hmin⟩
    have h1 := hmin t0 ht0.2
    have h2 := lower t k
    rw [ht0.2] at s0
    rw [hl] at h2
    refine ⟨eq_level t k (by omega) (by omega) (by rw [hl]; omega), hl⟩
  · rintro ⟨ht, hl⟩
    refine ⟨hl, fun t' ht' => ?_⟩
    obtain ⟨s, -, -⟩ := level_props k t ht
    have := lower t' k
    rw [hl] at s
    rw [ht'] at this
    omega

theorem count (n : ℕ) (hn : 1 ≤ n) :
    (minSackinTrees n).Finite ∧ (minSackinTrees n).ncard = a n := by
  rw [min_eq n hn]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, card_level _ n (Nat.pow_log_le_self 2 (by omega)), a,
    if_neg (by omega)]

-- The proof of the parent conjunct below is the parent proof of oeis-a345135 now on upstream
-- main, unchanged apart from its namespace. It was filed in @Ixionnyu's batch PR 385017
-- (2026-12-28), after a site claim of 2026-12-23 (claim c202612230510252079230315).

open PowerSeries

theorem coeff_onePlusX_pow (N j : ℕ) : coeff j ((1 + X : PowerSeries ℤ) ^ N) = N.choose j := by
  simpa [← Polynomial.coeff_coe] using Polynomial.coeff_one_add_X_pow ℤ N j

theorem coeff_term (n m : ℕ) : coeff n (X ^ (2 ^ m) * ((1 + X) ^ (2 ^ m) - 1) : PowerSeries ℤ) =
    if 2 ^ m < n then ((2 ^ m).choose (n - 2 ^ m) : ℤ) else 0 := by
  rw [coeff_X_pow_mul']
  rcases lt_trichotomy n (2 ^ m) with h | rfl | h
  · simp [h.not_ge, h.not_gt]
  · simp
  · simp [h, h.le, coeff_onePlusX_pow, coeff_one, Nat.sub_ne_zero_of_lt h]


theorem parent_result : ∀ n : ℕ, (a n : ℤ) =
    coeff n (1 + X + ∑ m ∈ Finset.range (n + 1), X ^ (2 ^ m) * ((1 + X) ^ (2 ^ m) - 1) :
      PowerSeries ℤ) := by
  intro n
  rw [map_add, map_add, map_sum]
  simp only [coeff_term]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [a, coeff_one, coeff_X]
  · set M := Nat.log 2 (n - 1)
    have h1 : 2 ^ M ≤ n - 1 := Nat.pow_log_le_self 2 (by lia)
    have h2 : n - 1 < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by lia) _
    have hMn : M < n + 1 := by have : M < 2 ^ M := Nat.lt_two_pow_self; lia
    rw [sum_eq_single_of_mem M (mem_range.mpr hMn)]
    · rw [if_pos (by lia), coeff_one, if_neg (by lia), coeff_X, if_neg (by lia)]
      simp only [zero_add, a, if_neg (show n ≠ 0 by lia)]
      by_cases hp : n = 2 ^ (M + 1)
      · have hl : Nat.log 2 n = M + 1 := by rw [hp, Nat.log_pow (by lia)]
        rw [hl, ← hp, Nat.sub_self, Nat.choose_zero_right, show n - 2 ^ M = 2 ^ M by rw [hp, pow_succ]; lia, Nat.choose_self]
      · rw [Nat.log_eq_of_pow_le_of_lt_pow (by lia) (by lia : n < 2 ^ (M + 1))]
    · intro m _ hm
      split
      · rw [Nat.choose_eq_zero_of_lt, Nat.cast_zero]
        by_contra! h
        exact hm (Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)).symm
      · rfl

end Lane2A345135

theorem OMA.solution : type_of% @OMA.S_oeis_a345135_c2.main :=
  ⟨Lane2A345135.count, Lane2A345135.parent_result⟩
