import OMAStatements.S_oeis_a367621_c2
import Mathlib

/-!
# The down-up-down-up rule path in the base-3 comma-child graph

The lemmas lead_eq, pow_mod, pow_ge, ofDigits_two, ofDigits_zero, X_eq and Y_eq are copied
from the proof of the former edition on upstream main (proofs/oeis-a367621.lean, credited on the
site to @cole-dexter, PR #80536). Its segment chains are redone for the rule walk `ruleStep`,
checking at each step that the current term is not a branch point, or that it is one and the
flag gives the wanted choice.
-/

namespace OMA.P_oeis_a367621_c2

open OMA.S_oeis_a367621_c2

theorem lead_eq (k d y : ℕ) (hd : d = 1 ∨ d = 2) (h1 : d * 3 ^ k ≤ y)
    (h2 : y < (d + 1) * 3 ^ k) : y / 3 ^ Nat.log 3 y = d := by
  have hp : 0 < 3 ^ k := by positivity
  have hlog : Nat.log 3 y = k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rcases hd with rfl | rfl <;> omega
    · rw [pow_succ]; rcases hd with rfl | rfl <;> omega
  rw [hlog]
  apply le_antisymm
  · have := (Nat.div_lt_iff_lt_mul hp).2 h2
    omega
  · exact (Nat.le_div_iff_mul_le hp).2 h1

/-- The leading base-3 digit of a positive number is 1 or 2. -/
theorem lead_mem (y : ℕ) (hy : 0 < y) : y / 3 ^ Nat.log 3 y = 1 ∨ y / 3 ^ Nat.log 3 y = 2 := by
  have h1 := Nat.pow_log_le_self 3 hy.ne'
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) y
  have hp : 0 < 3 ^ Nat.log 3 y := by positivity
  rw [pow_succ] at h2
  have a1 : 1 ≤ y / 3 ^ Nat.log 3 y := (Nat.le_div_iff_mul_le hp).2 (by omega)
  have a2 : y / 3 ^ Nat.log 3 y < 3 := (Nat.div_lt_iff_lt_mul hp).2 (by linarith)
  omega

theorem children (x y : ℕ) (h : commaChild x y) :
    y = x + 3 * (x % 3) + 1 ∨ y = x + 3 * (x % 3) + 2 := by
  obtain ⟨hy, he⟩ := h
  rcases lead_mem y hy with h | h <;> rw [h] at he <;> omega

/-- A valid step of the rule walk. -/
def R (s t : ℕ × Bool) : Prop := t = ruleStep s ∧ commaChild s.1 t.1

abbrev W := Relation.ReflTransGen R

theorem child_of_lead (x y d : ℕ) (hy : y = x + 3 * (x % 3) + d) (hd : 0 < d)
    (hl : y / 3 ^ Nat.log 3 y = d) : commaChild x y := ⟨by omega, by rw [hl]; exact hy⟩

theorem not_child_of_lead (x y d : ℕ) (hy : y = x + 3 * (x % 3) + d)
    (hl : y / 3 ^ Nat.log 3 y ≠ d) : ¬ commaChild x y := by
  rintro ⟨_, he⟩
  omega

/-- A step to the lower candidate at a term that is not a branch point. -/
theorem wstepA (k x y : ℕ) (d : Bool) (hy : y = x + 3 * (x % 3) + 1) (h1 : 3 ^ k ≤ y)
    (h2 : y + 1 < 2 * 3 ^ k) : W (x, d) (y, d) := by
  have hlo : commaChild x (x + 3 * (x % 3) + 1) :=
    child_of_lead x _ 1 rfl one_pos (lead_eq k 1 _ (Or.inl rfl) (by omega) (by omega))
  have hhi : ¬ commaChild x (x + 3 * (x % 3) + 2) :=
    not_child_of_lead x _ 2 rfl (by rw [lead_eq k 1 _ (Or.inl rfl) (by omega) (by omega)]; omega)
  apply Relation.ReflTransGen.single
  have hs : ruleStep (x, d) = (y, d) := by
    unfold ruleStep
    simp only [hlo, hhi, and_false, if_false, if_true]
    rw [hy]
  refine ⟨hs.symm, ?_⟩
  simp only
  rw [hy]; exact hlo

/-- A step to the higher candidate at a term that is not a branch point. -/
theorem wstepB (k x y : ℕ) (d : Bool) (hy : y = x + 3 * (x % 3) + 2) (h1 : 2 * 3 ^ k < y)
    (h2 : y < 3 * 3 ^ k) : W (x, d) (y, d) := by
  have hhi : commaChild x (x + 3 * (x % 3) + 2) :=
    child_of_lead x _ 2 rfl two_pos (lead_eq k 2 _ (Or.inr rfl) (by omega) (by omega))
  have hlo : ¬ commaChild x (x + 3 * (x % 3) + 1) :=
    not_child_of_lead x _ 1 rfl (by rw [lead_eq k 2 _ (Or.inr rfl) (by omega) (by omega)]; omega)
  apply Relation.ReflTransGen.single
  have hs : ruleStep (x, d) = (y, d) := by
    unfold ruleStep
    simp only [hlo, hhi, false_and, if_false]
    rw [hy]
  refine ⟨hs.symm, ?_⟩
  simp only
  rw [hy]; exact hhi

theorem branch_both (k x : ℕ) (hx : x + 3 * (x % 3) + 2 = 2 * 3 ^ k) :
    commaChild x (x + 3 * (x % 3) + 1) ∧ commaChild x (x + 3 * (x % 3) + 2) := by
  have hp : 0 < 3 ^ k := by positivity
  exact ⟨child_of_lead x _ 1 rfl one_pos (lead_eq k 1 _ (Or.inl rfl) (by omega) (by omega)),
    child_of_lead x _ 2 rfl two_pos (lead_eq k 2 _ (Or.inr rfl) (by omega) (by omega))⟩

/-- At a branch point with flag down, the walk takes the lower child 1 2^k and flips. -/
theorem wdown (k x : ℕ) (hx : x + 3 * (x % 3) + 2 = 2 * 3 ^ k) :
    W (x, false) (2 * 3 ^ k - 1, true) := by
  have hb := branch_both k x hx
  apply Relation.ReflTransGen.single
  have hs : ruleStep (x, false) = (2 * 3 ^ k - 1, true) := by
    unfold ruleStep
    simp only [hb, and_self, if_true, Bool.false_eq_true, if_false]
    congr 1
    omega
  refine ⟨hs.symm, ?_⟩
  simp only
  rw [show 2 * 3 ^ k - 1 = x + 3 * (x % 3) + 1 by omega]; exact hb.1

/-- At a branch point with flag up, the walk takes the higher child 2 0^k and flips. -/
theorem wup (k x : ℕ) (hx : x + 3 * (x % 3) + 2 = 2 * 3 ^ k) :
    W (x, true) (2 * 3 ^ k, false) := by
  have hb := branch_both k x hx
  apply Relation.ReflTransGen.single
  have hs : ruleStep (x, true) = (2 * 3 ^ k, false) := by
    unfold ruleStep
    simp only [hb, and_self, if_true]
    rw [hx]
  refine ⟨hs.symm, ?_⟩
  simp only
  rw [← hx]; exact hb.2

theorem cycleA (k x : ℕ) (d : Bool) (h1 : 3 ^ k ≤ x) (h2 : x + 13 < 2 * 3 ^ k) :
    W (x, d) (x + 12, d) := by
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h | h
  · exact ((wstepA k x (x + 1) d (by omega) (by omega) (by omega)).trans
      (wstepA k (x + 1) (x + 5) d (by omega) (by omega) (by omega))).trans
      (wstepA k (x + 5) (x + 12) d (by omega) (by omega) (by omega))
  · exact ((wstepA k x (x + 4) d (by omega) (by omega) (by omega)).trans
      (wstepA k (x + 4) (x + 11) d (by omega) (by omega) (by omega))).trans
      (wstepA k (x + 11) (x + 12) d (by omega) (by omega) (by omega))
  · exact ((wstepA k x (x + 7) d (by omega) (by omega) (by omega)).trans
      (wstepA k (x + 7) (x + 8) d (by omega) (by omega) (by omega))).trans
      (wstepA k (x + 8) (x + 12) d (by omega) (by omega) (by omega))

theorem cycleB (k x : ℕ) (d : Bool) (h1 : 2 * 3 ^ k ≤ x) (h2 : x + 15 < 3 * 3 ^ k) :
    W (x, d) (x + 15, d) := by
  have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases this with h | h | h
  · exact ((wstepB k x (x + 2) d (by omega) (by omega) (by omega)).trans
      (wstepB k (x + 2) (x + 10) d (by omega) (by omega) (by omega))).trans
      (wstepB k (x + 10) (x + 15) d (by omega) (by omega) (by omega))
  · exact ((wstepB k x (x + 5) d (by omega) (by omega) (by omega)).trans
      (wstepB k (x + 5) (x + 7) d (by omega) (by omega) (by omega))).trans
      (wstepB k (x + 7) (x + 15) d (by omega) (by omega) (by omega))
  · exact ((wstepB k x (x + 8) d (by omega) (by omega) (by omega)).trans
      (wstepB k (x + 8) (x + 13) d (by omega) (by omega) (by omega))).trans
      (wstepB k (x + 13) (x + 15) d (by omega) (by omega) (by omega))

theorem iterA (k x y t : ℕ) (d : Bool) (hy : y = x + 12 * t) (h1 : 3 ^ k ≤ x)
    (h2 : y + 1 < 2 * 3 ^ k) : W (x, d) (y, d) := by
  subst hy
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    have := cycleA k (x + 12 * t) d (by omega) (by omega)
    exact (ih (by omega)).trans
      (by rw [show x + 12 * (t + 1) = x + 12 * t + 12 by ring]; exact this)

theorem iterB (k x y t : ℕ) (d : Bool) (hy : y = x + 15 * t) (h1 : 2 * 3 ^ k ≤ x)
    (h2 : y < 3 * 3 ^ k) : W (x, d) (y, d) := by
  subst hy
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih =>
    have := cycleB k (x + 15 * t) d (by omega) (by omega)
    exact (ih (by omega)).trans
      (by rw [show x + 15 * (t + 1) = x + 15 * t + 15 by ring]; exact this)

/-- From 2 0^(m+1) (= 6M, flag down) to 1 2^(m+4) (= 162M - 1, flag up). -/
theorem segYX (m M s : ℕ) (hM : 3 ^ m = M) (hs : M = 60 * s + 3) :
    W (6 * M, false) (162 * M - 1, true) := by
  have e1 : 3 ^ (m + 1) = 3 * M := by rw [pow_succ, hM]; ring
  have e2 : 3 ^ (m + 2) = 9 * M := by rw [pow_add, hM]; ring
  have e3 : 3 ^ (m + 3) = 27 * M := by rw [pow_add, hM]; ring
  have e4 : 3 ^ (m + 4) = 81 * M := by rw [pow_add, hM]; ring
  refine (iterB (m + 1) (6 * M) (9 * M - 9) (12 * s) false (by omega) (by omega)
    (by omega)).trans ?_
  refine (wstepB (m + 1) _ (9 * M - 7) false (by omega) (by omega) (by omega)).trans ?_
  refine (wstepA (m + 2) _ (9 * M) false (by omega) (by omega) (by omega)).trans ?_
  refine (iterA (m + 2) _ (18 * M - 3) (45 * s + 2) false (by omega) (by omega)
    (by omega)).trans ?_
  refine (wstepA (m + 2) _ (18 * M - 2) false (by omega) (by omega) (by omega)).trans ?_
  refine (wstepB (m + 2) _ (18 * M + 3) false (by omega) (by omega) (by omega)).trans ?_
  refine (iterB (m + 2) _ (27 * M - 9) (36 * s + 1) false (by omega) (by omega)
    (by omega)).trans ?_
  refine (wstepB (m + 2) _ (27 * M - 7) false (by omega) (by omega) (by omega)).trans ?_
  refine (wstepA (m + 3) _ (27 * M) false (by omega) (by omega) (by omega)).trans ?_
  refine (iterA (m + 3) _ (54 * M - 9) (135 * s + 6) false (by omega) (by omega)
    (by omega)).trans ?_
  refine (wstepA (m + 3) _ (54 * M - 8) false (by omega) (by omega) (by omega)).trans ?_
  refine (wstepA (m + 3) _ (54 * M - 4) false (by omega) (by omega) (by omega)).trans ?_
  refine (wstepB (m + 3) _ (54 * M + 4) false (by omega) (by omega) (by omega)).trans ?_
  refine (iterB (m + 3) _ (81 * M - 2) (108 * s + 5) false (by omega) (by omega)
    (by omega)).trans ?_
  refine (wstepA (m + 4) _ (81 * M + 2) false (by omega) (by omega) (by omega)).trans ?_
  refine (iterA (m + 4) _ (162 * M - 13) (405 * s + 19) false (by omega) (by omega)
    (by omega)).trans ?_
  refine (wstepA (m + 4) _ (162 * M - 6) false (by omega) (by omega) (by omega)).trans ?_
  refine (wstepA (m + 4) _ (162 * M - 5) false (by omega) (by omega) (by omega)).trans ?_
  have := wdown (m + 4) (162 * M - 5) (by omega)
  rw [e4, show 2 * (81 * M) - 1 = 162 * M - 1 by omega] at this
  exact this

/-- From 1 2^m (= 2M - 1, flag up) to 2 0^(m+1) (= 6M, flag down), for M = 3^m >= 243. -/
theorem segXY (m M s : ℕ) (hM : 3 ^ m = M) (hs : M = 60 * s + 3) (hs1 : 1 ≤ s) :
    W (2 * M - 1, true) (6 * M, false) := by
  have e1 : 3 ^ (m + 1) = 3 * M := by rw [pow_succ, hM]; ring
  refine (wstepB m _ (2 * M + 7) true (by omega) (by omega) (by omega)).trans ?_
  refine (iterB m _ (3 * M - 11) (4 * s - 1) true (by omega) (by omega) (by omega)).trans ?_
  refine (wstepB m _ (3 * M - 6) true (by omega) (by omega) (by omega)).trans ?_
  refine (wstepB m _ (3 * M - 4) true (by omega) (by omega) (by omega)).trans ?_
  refine (wstepA (m + 1) _ (3 * M + 3) true (by omega) (by omega) (by omega)).trans ?_
  refine (iterA (m + 1) _ (6 * M - 6) (15 * s) true (by omega) (by omega) (by omega)).trans ?_
  refine (wstepA (m + 1) _ (6 * M - 5) true (by omega) (by omega) (by omega)).trans ?_
  have := wup (m + 1) (6 * M - 5) (by omega)
  rw [e1, show 2 * (3 * M) = 6 * M by ring] at this
  exact this

theorem pow_mod (j : ℕ) : 3 ^ (1 + 4 * j) % 60 = 3 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 1 + 4 * (j + 1) = (1 + 4 * j) + 4 by ring, pow_add]
    omega

theorem pow_ge (j : ℕ) (hj : 1 ≤ j) : 243 ≤ 3 ^ (1 + 4 * j) := by
  calc 243 = 3 ^ (1 + 4 * 1) := by norm_num
    _ ≤ 3 ^ (1 + 4 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem ofDigits_two (n : ℕ) : Nat.ofDigits 3 (List.replicate n 2) + 1 = 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem ofDigits_zero (n : ℕ) : Nat.ofDigits 3 (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, Nat.ofDigits_cons, ih]

theorem X_eq (j : ℕ) : Nat.ofDigits 3 (List.replicate (1 + 4 * j) 2 ++ [1]) =
    2 * 3 ^ (1 + 4 * j) - 1 := by
  rw [Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_singleton]
  have := ofDigits_two (1 + 4 * j)
  omega

theorem Y_eq (j : ℕ) : Nat.ofDigits 3 (List.replicate (2 + 4 * j) 0 ++ [2]) =
    2 * 3 ^ (2 + 4 * j) := by
  rw [Nat.ofDigits_append, List.length_replicate, Nat.ofDigits_singleton, ofDigits_zero]
  ring

/-- The milestones of the walk, in base 3: 1, then 1 2^{1+4j} (flag up), 2 0^{2+4j} (flag down). -/
def bs : ℕ → ℕ × Bool
  | 0 => (1, false)
  | i + 1 => if i % 2 = 0 then (2 * 3 ^ (1 + 4 * (i / 2)) - 1, true)
      else (2 * 3 ^ (2 + 4 * (i / 2)), false)

theorem bs_odd (j : ℕ) : bs (2 * j + 1) = (2 * 3 ^ (1 + 4 * j) - 1, true) := by
  simp only [bs]
  rw [if_pos (by omega)]
  congr 4
  omega

theorem bs_even (j : ℕ) : bs (2 * j + 2) = (2 * 3 ^ (2 + 4 * j), false) := by
  simp only [bs]
  rw [if_neg (by omega)]
  congr 4
  omega

theorem hchain (i : ℕ) : W (bs i) (bs (i + 1)) ∧ (bs i).1 < (bs (i + 1)).1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · -- 1 -> 5
      rw [show 2 * 0 + 1 = 2 * 0 + 1 from rfl, bs_odd]
      have : bs (2 * 0) = (1, false) := rfl
      rw [this]
      have h := wdown 1 1 (by norm_num)
      norm_num at h ⊢
      exact h
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, bs_even,
        show 2 * j + 2 + 1 = 2 * (j + 1) + 1 by ring, bs_odd]
      have hm := pow_mod j
      set M := 3 ^ (1 + 4 * j) with hM
      have e1 : 3 ^ (2 + 4 * j) = 3 * M := by
        rw [hM, show 2 + 4 * j = (1 + 4 * j) + 1 by ring, pow_succ]; ring
      have e2 : 3 ^ (1 + 4 * (j + 1)) = 81 * M := by
        rw [hM, show 1 + 4 * (j + 1) = (1 + 4 * j) + 4 by ring, pow_add]; ring
      rw [e1, e2]
      have hpos : 0 < M := by positivity
      refine ⟨?_, by simp only; omega⟩
      have := segYX (1 + 4 * j) M (M / 60) hM.symm (by omega)
      rw [show 2 * (3 * M) = 6 * M by ring, show 2 * (81 * M) - 1 = 162 * M - 1 by omega]
      exact this
  · rw [bs_odd, show 2 * j + 1 + 1 = 2 * j + 2 by ring, bs_even]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · norm_num
      -- 5 -> 12 -> 13 -> 18
      have h := ((wstepA 2 5 12 true (by norm_num) (by norm_num) (by norm_num)).trans
        (wstepA 2 12 13 true (by norm_num) (by norm_num) (by norm_num))).trans
        (wup 2 13 (by norm_num))
      norm_num at h
      exact h
    · have hm := pow_mod j
      have hg := pow_ge j hj
      set M := 3 ^ (1 + 4 * j) with hM
      have e1 : 3 ^ (2 + 4 * j) = 3 * M := by
        rw [hM, show 2 + 4 * j = (1 + 4 * j) + 1 by ring, pow_succ]; ring
      rw [e1]
      refine ⟨?_, by simp only; omega⟩
      have := segXY (1 + 4 * j) M (M / 60) hM.symm (by omega) (by omega)
      rw [show 2 * (3 * M) = 6 * M by ring]
      exact this

/-- A valid walk segment is an iterate of `ruleStep` whose every step is a comma-child step. -/
theorem W_iter {s t : ℕ × Bool} (h : W s t) :
    ∃ m, ruleStep^[m] s = t ∧
      ∀ i < m, commaChild (ruleStep^[i] s).1 (ruleStep (ruleStep^[i] s)).1 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | head hsu _ ih =>
    obtain ⟨m, hm, hv⟩ := ih
    obtain ⟨hu, hc⟩ := hsu
    refine ⟨m + 1, by rw [Function.iterate_succ_apply, ← hu, hm], ?_⟩
    intro i hi
    rcases i with _ | i
    · simpa [← hu] using hc
    · rw [Function.iterate_succ_apply, ← hu]
      exact hv i (by omega)

theorem milestones : ∃ pos : ℕ → ℕ, StrictMono pos ∧
    (∀ i, ruleStep^[pos i] (1, false) = bs i) ∧
    ∀ i, ∀ k < pos i, commaChild (ruleStep^[k] (1, false)).1
      (ruleStep (ruleStep^[k] (1, false))).1 := by
  have hW : ∀ i, ∃ m, 0 < m ∧ ruleStep^[m] (bs i) = bs (i + 1) ∧
      ∀ k < m, commaChild (ruleStep^[k] (bs i)).1 (ruleStep (ruleStep^[k] (bs i))).1 := by
    intro i
    obtain ⟨hw, hlt⟩ := hchain i
    obtain ⟨m, hm, hv⟩ := W_iter hw
    refine ⟨m, ?_, hm, hv⟩
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp only [Function.iterate_zero, id_eq] at hm
      rw [hm] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact h
  choose m hm0 hm hv using hW
  let pos : ℕ → ℕ := fun i => ∑ k ∈ Finset.range i, m k
  have hps : ∀ i, pos (i + 1) = m i + pos i := by
    intro i; simp only [pos, Finset.sum_range_succ]; ring
  have hpos : ∀ i, ruleStep^[pos i] (1, false) = bs i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hps, Function.iterate_add_apply, ih, hm]
  refine ⟨pos, strictMono_nat_of_lt_succ (fun i => by rw [hps]; have := hm0 i; omega),
    hpos, ?_⟩
  intro i
  induction i with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ i ih =>
    intro k hk
    rw [hps] at hk
    rcases lt_or_ge k (pos i) with h | h
    · exact ih k h
    · obtain ⟨r, rfl⟩ : ∃ r, k = r + pos i := ⟨k - pos i, by omega⟩
      rw [Function.iterate_add_apply, hpos]
      exact hv i r (by omega)

end OMA.P_oeis_a367621_c2

open OMA.S_oeis_a367621_c2 OMA.P_oeis_a367621_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a367621_c2.main := by
  obtain ⟨pos, hmono, hpos, hval⟩ := milestones
  have hpath : ∀ n, commaChild (rulePath n) (rulePath (n + 1)) := by
    intro n
    have h := hval (n + 1) n (lt_of_lt_of_le (Nat.lt_succ_self n) (hmono.id_le (n + 1)))
    unfold rulePath
    rw [Function.iterate_succ_apply']
    exact h
  have hvis : ∀ j : ℕ, pos (2 * j + 1) < pos (2 * j + 2) ∧ pos (2 * j + 2) < pos (2 * (j + 1) + 1) ∧
      rulePath (pos (2 * j + 1)) = Nat.ofDigits 3 (List.replicate (1 + 4 * j) 2 ++ [1]) ∧
      rulePath (pos (2 * j + 2)) = Nat.ofDigits 3 (List.replicate (2 + 4 * j) 0 ++ [2]) := by
    intro j
    refine ⟨hmono (by omega), hmono (by omega), ?_, ?_⟩
    · unfold rulePath; rw [hpos, bs_odd, X_eq]
    · unfold rulePath; rw [hpos, bs_even, Y_eq]
  refine ⟨⟨rulePath, rfl, hpath, fun j => ⟨pos (2 * j + 1), pos (2 * j + 2), (hvis j).1,
    (hvis j).2.2.1, (hvis j).2.2.2⟩⟩, children, hpath,
    fun j => pos (2 * j + 1), fun j => pos (2 * j + 2), hvis⟩
