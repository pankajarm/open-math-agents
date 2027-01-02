import OMAStatements.S_mo_293674_c2
import Mathlib

/-!
Proof of mo-293674-c2.

Establishes Gonnet's exact asymptotic E_n / (log n / log log n) -> 1 for the expected
maximum fiber size of a uniform random self-map Fin n -> Fin n, and deduces all remaining
conjuncts (E_n / log n -> 0, E_n / sqrt(n) -> 0, and both positive-limit negations).

Upper bound:
- Union bound over bins gives P(macc >= m) <= n / m! (adapting the fiber-counting setup
  on upstream main by @xor2k, commit b0bda1c5a1 / site submission 39346, shortening the
  first credited proof by @faddat in PR 207503).
- Splitting macc into < m, [m, 3m), and >= 3m yields
  expected n <= m + 3 m n / m! + n^2 / (3m)!.
- Bounding m^m / m! <= exp(m) from a single term of Real.sum_le_exp_of_nonneg gives
  expected n <= (1 + eps) * log n / log log n for all large n.

Lower bound (second-moment / Paley-Zygmund method):
- Let X(f) be the number of bins with exact fiber size m.
- Exact first and second moments p_1 = C(n, m) (n-1)^(n-m) / n^n and
  p_2 = C(n, m) C(n-m, m) (n-2)^(n-2m) / n^n satisfy p_2 <= (n / (n-1))^(2m) p_1^2.
- Cauchy-Schwarz gives P(macc >= m) >= 1 / (1 / mu + (n / (n-1))^(2m)), where
  mu = n p_1 >= n / (2 e^2 m^m) -> infinity at m = floor((1 - eps/2) log n / log log n),
  while (n / (n-1))^(2m) -> 1, giving expected n >= (1 - eps) * log n / log log n.
-/

namespace OMA.S_mo_293674_c2_Proof

open Filter Finset OMA.S_mo_293674_c2

/-! ### Elementary numeric inequalities -/

private lemma factorial_le_pow (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (m + 1) (ih.trans (Nat.pow_le_pow_left (by omega) m))

private lemma pow_div_factorial_le_exp (m : ℕ) :
    (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hsingle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
  exact hsingle.trans hsum

private lemma choose_mul_factorial_le_pow (n m : ℕ) :
    n.choose m * m.factorial ≤ n ^ m := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n m

private lemma sub_pow_le_choose_mul_factorial (n m : ℕ) (hm : m ≤ n) :
    (n - m) ^ m ≤ n.choose m * m.factorial := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have haux : ∀ k : ℕ, k ≤ m → (n - m) ^ k ≤ n.descFactorial k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (n - k)]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  exact haux m le_rfl

private lemma bernoulli_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma one_sub_inv_pow_ge_exp_neg_two {n m : ℕ} (hn : 2 ≤ n) :
    Real.exp (-2) ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - m) := by
  have hn1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hlog : -2 ≤ ((n - m : ℕ) : ℝ) * Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
    have hinv : Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) =
        -Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      rw [Real.log_div hn1pos.ne' hnpos.ne', Real.log_div hnpos.ne' hn1pos.ne']
      ring
    rw [hinv]
    have hle : Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hnpos hn1pos)
      have h2 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 = 1 / ((n - 1 : ℕ) : ℝ) := by
        have hne : (n : ℝ) - 1 ≠ 0 := by linarith
        rw [hcast]; field_simp [hne]; ring
      linarith
    have hnm : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
    have hratio : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hn1pos, hcast]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hprod : ((n - m : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ 2 := by
      calc ((n - m : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ))
          ≤ ((n - m : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        _ ≤ (n : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hnm (by positivity)
        _ = (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by ring
        _ ≤ 2 := hratio
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_nat_mul, Real.exp_log (div_pos hn1pos hnpos)] at hexp

/-! ### Exact combinatorial counts for fiber sizes -/

private lemma macc_le {n : ℕ} (f : Fin n → Fin n) : macc f ≤ n := by
  unfold macc
  apply Finset.sup_le
  intro j _
  unfold fiberSize
  calc (Finset.univ.filter (fun i ↦ f i = j)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := by simp

private lemma card_pi_fixed_subset (n : ℕ) (S : Finset (Fin n)) (j : Fin n) :
    (Fintype.piFinset (fun i : Fin n => if i ∈ S then ({j} : Finset (Fin n)) else Finset.univ)).card =
      n ^ (n - S.card) := by
  classical
  rw [Fintype.card_piFinset]
  have h : ∀ i : Fin n, (if i ∈ S then ({j} : Finset (Fin n)) else Finset.univ).card =
      if i ∈ S then 1 else n := fun i => by split_ifs <;> simp
  simp only [h]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h2 : (Finset.univ.filter (fun i : Fin n => i ∉ S)) = Sᶜ := by ext; simp
  rw [h2, Finset.card_compl, Fintype.card_fin]

private lemma card_bad_le (n m : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => m ≤ macc f)).card ≤
      n * (n.choose m * n ^ (n - m)) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.zero_le, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.choose_zero_right, one_mul, Nat.sub_zero]
    exact Nat.le_mul_of_pos_left _ hn
  have hsub : ((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => m ≤ macc f)) ⊆
      (Finset.univ : Finset (Fin n)).biUnion (fun j =>
        ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion (fun S =>
          Fintype.piFinset (fun i : Fin n => if i ∈ S then {j} else Finset.univ))) := by
    intro f hf
    have hle : m ≤ macc f := (Finset.mem_filter.mp hf).2
    have hlt_ex : ∃ j : Fin n, m ≤ fiberSize f j := by
      by_contra hall
      push Not at hall
      have hsup : macc f ≤ m - 1 := by
        unfold macc
        apply Finset.sup_le
        intro j _
        have := hall j
        omega
      omega
    obtain ⟨j, hj⟩ := hlt_ex
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hj
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · rw [Finset.mem_singleton]
      exact (Finset.mem_filter.mp (hSsub hi)).2
    · exact Finset.mem_univ _
  calc ((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => m ≤ macc f)).card
      ≤ ((Finset.univ : Finset (Fin n)).biUnion (fun j =>
          ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion (fun S =>
            Fintype.piFinset (fun i : Fin n => if i ∈ S then {j} else Finset.univ)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin n, (((Finset.univ : Finset (Fin n)).powersetCard m).biUnion (fun S =>
          Fintype.piFinset (fun i : Fin n => if i ∈ S then {j} else Finset.univ))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j : Fin n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          (Fintype.piFinset (fun i : Fin n => if i ∈ S then {j} else Finset.univ)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ = ∑ _j : Fin n, ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, n ^ (n - m) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S hS => ?_
        rw [card_pi_fixed_subset, (Finset.mem_powersetCard.mp hS).2]
    _ = n * (n.choose m * n ^ (n - m)) := by
        simp [Finset.card_powersetCard]

private lemma prob_macc_ge_le (n m : ℕ) (hn : 1 ≤ n) :
    (((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => m ≤ macc f)).card : ℝ) /
        (n : ℝ) ^ n ≤ (n : ℝ) / (m.factorial : ℝ) := by
  by_cases hmn : m ≤ n
  · have h1 := card_bad_le n m hn
    have h2 : (n.choose m : ℝ) * (m.factorial : ℝ) ≤ (n : ℝ) ^ m := by
      exact_mod_cast choose_mul_factorial_le_pow n m
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmfpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hcard : (((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => m ≤ macc f)).card : ℝ) ≤
        (n : ℝ) * ((n.choose m : ℝ) * (n : ℝ) ^ (n - m)) := by exact_mod_cast h1
    have hpow : (n : ℝ) ^ n = (n : ℝ) ^ m * (n : ℝ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hmn]
    rw [div_le_div_iff₀ (by positivity) hmfpos]
    calc (((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => m ≤ macc f)).card : ℝ) *
          (m.factorial : ℝ)
        ≤ (n : ℝ) * ((n.choose m : ℝ) * (n : ℝ) ^ (n - m)) * (m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hcard hmfpos.le
      _ = (n : ℝ) * (((n.choose m : ℝ) * (m.factorial : ℝ)) * (n : ℝ) ^ (n - m)) := by ring
      _ ≤ (n : ℝ) * ((n : ℝ) ^ m * (n : ℝ) ^ (n - m)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hnpos.le
      _ = (n : ℝ) * (n : ℝ) ^ n := by rw [hpow]
  · have hemp : ((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => m ≤ macc f)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f _
      have := macc_le f
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private lemma expected_upper_three_split (n m : ℕ) (hn : 1 ≤ n) :
    expected n ≤ (m : ℝ) + 3 * (m : ℝ) * ((n : ℝ) / (m.factorial : ℝ)) +
      (n : ℝ) * ((n : ℝ) / ((3 * m).factorial : ℝ)) := by
  classical
  have hnpos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  let A : Finset (Fin n → Fin n) := Finset.univ.filter (fun f => m ≤ macc f)
  let B : Finset (Fin n → Fin n) := Finset.univ.filter (fun f => 3 * m ≤ macc f)
  have hpt : ∀ f : Fin n → Fin n,
      (macc f : ℝ) ≤ (m : ℝ) + (if m ≤ macc f then 3 * (m : ℝ) else 0) +
        (if 3 * m ≤ macc f then (n : ℝ) else 0) := by
    intro f
    have hle := macc_le f
    split_ifs with h1 h2
    · have : (macc f : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    · have : (macc f : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : macc f ≤ 3 * m)
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    · omega
    · have : (macc f : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : macc f ≤ m)
      linarith
  have hsum : ∑ f : Fin n → Fin n, (macc f : ℝ) ≤
      (n : ℝ) ^ n * (m : ℝ) + 3 * (m : ℝ) * (A.card : ℝ) + (n : ℝ) * (B.card : ℝ) := by
    calc ∑ f : Fin n → Fin n, (macc f : ℝ)
        ≤ ∑ f : Fin n → Fin n, ((m : ℝ) + (if m ≤ macc f then 3 * (m : ℝ) else 0) +
            (if 3 * m ≤ macc f then (n : ℝ) else 0)) := Finset.sum_le_sum fun f _ => hpt f
      _ = (∑ _f : Fin n → Fin n, (m : ℝ)) +
          (∑ f : Fin n → Fin n, if m ≤ macc f then 3 * (m : ℝ) else 0) +
          (∑ f : Fin n → Fin n, if 3 * m ≤ macc f then (n : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (n : ℝ) ^ n * (m : ℝ) + 3 * (m : ℝ) * (A.card : ℝ) + (n : ℝ) * (B.card : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_ite, A, B]
          push_cast
          ring
  unfold expected
  calc (∑ f : Fin n → Fin n, (macc f : ℝ)) / (n : ℝ) ^ n
      ≤ ((n : ℝ) ^ n * (m : ℝ) + 3 * (m : ℝ) * (A.card : ℝ) + (n : ℝ) * (B.card : ℝ)) /
          (n : ℝ) ^ n := div_le_div_of_nonneg_right hsum hnpos.le
    _ = (m : ℝ) + 3 * (m : ℝ) * ((A.card : ℝ) / (n : ℝ) ^ n) +
          (n : ℝ) * ((B.card : ℝ) / (n : ℝ) ^ n) := by field_simp [hnpos.ne']
    _ ≤ (m : ℝ) + 3 * (m : ℝ) * ((n : ℝ) / (m.factorial : ℝ)) +
          (n : ℝ) * ((n : ℝ) / ((3 * m).factorial : ℝ)) := by
        have hA := prob_macc_ge_le n m hn
        have hB := prob_macc_ge_le n (3 * m) hn
        have h1 : 3 * (m : ℝ) * ((A.card : ℝ) / (n : ℝ) ^ n) ≤
            3 * (m : ℝ) * ((n : ℝ) / (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
        have h2 : (n : ℝ) * ((B.card : ℝ) / (n : ℝ) ^ n) ≤
            (n : ℝ) * ((n : ℝ) / ((3 * m).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
        linarith

private lemma card_fiber_eq (n m : ℕ) (j : Fin n) :
    ((Finset.univ : Finset (Fin n → Fin n)).filter (fun f => fiberSize f j = m)).card =
      n.choose m * (n - 1) ^ (n - m) := by
  classical
  have hbi : (Finset.univ : Finset (Fin n → Fin n)).filter (fun f => fiberSize f j = m) =
      ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion (fun S =>
        Fintype.piFinset (fun i : Fin n => if i ∈ S then {j} else Finset.univ.erase j)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ, Fintype.mem_piFinset]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter (fun i => f i = j), hcard, fun i => ?_⟩
      by_cases hi : f i = j
      · simp [hi]
      · simp [hi]
    · rintro ⟨S, hScard, hpi⟩
      have hfib : Finset.univ.filter (fun i => f i = j) = S := by
        ext i
        have hi := hpi i
        by_cases hmem : i ∈ S
        · simp only [if_pos hmem, Finset.mem_singleton] at hi
          simp [hmem, hi]
        · simp only [if_neg hmem, Finset.mem_erase, Finset.mem_univ, and_true] at hi
          simp [hmem, hi]
      unfold fiberSize
      rw [hfib, hScard]
  have hdisj : Set.PairwiseDisjoint (((Finset.univ : Finset (Fin n)).powersetCard m) : Set (Finset (Fin n)))
      (fun S => Fintype.piFinset (fun i : Fin n => if i ∈ S then {j} else Finset.univ.erase j)) := by
    intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [Fintype.mem_piFinset] at hf1 hf2
    apply hne
    ext i
    have h1 := hf1 i
    have h2 := hf2 i
    by_cases hm1 : i ∈ S₁ <;> by_cases hm2 : i ∈ S₂
    · simp [hm1, hm2]
    · simp only [if_pos hm1, Finset.mem_singleton] at h1
      simp only [if_neg hm2, Finset.mem_erase] at h2
      exact absurd h1 h2.1
    · simp only [if_neg hm1, Finset.mem_erase] at h1
      simp only [if_pos hm2, Finset.mem_singleton] at h2
      exact absurd h2 h1.1
    · simp [hm1, hm2]
  rw [hbi, Finset.card_biUnion hdisj]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      (Fintype.piFinset (fun i : Fin n => if i ∈ S then {j} else Finset.univ.erase j)).card =
        (n - 1) ^ (n - m) := by
    intro S hS
    rw [Fintype.card_piFinset]
    have hcard_i : ∀ i : Fin n, (if i ∈ S then ({j} : Finset (Fin n)) else Finset.univ.erase j).card =
        if i ∈ S then 1 else n - 1 := fun i => by
      split_ifs
      · simp
      · simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp only [hcard_i, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hcompl : (Finset.univ.filter (fun i : Fin n => i ∉ S)) = Sᶜ := by ext; simp
    rw [hcompl, Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma card_fiber_pair_eq (n m : ℕ) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    ((Finset.univ : Finset (Fin n → Fin n)).filter
        (fun f => fiberSize f j₁ = m ∧ fiberSize f j₂ = m)).card =
      n.choose m * (n - m).choose m * (n - 2) ^ (n - 2 * m) := by
  classical
  let P : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion fun S₁ =>
      (S₁ᶜ.powersetCard m).image fun S₂ => (S₁, S₂)
  let box : Finset (Fin n) × Finset (Fin n) → Finset (Fin n → Fin n) := fun p =>
    Fintype.piFinset (fun i : Fin n =>
      if i ∈ p.1 then {j₁} else if i ∈ p.2 then {j₂} else (Finset.univ.erase j₁).erase j₂)
  have hbi : (Finset.univ : Finset (Fin n → Fin n)).filter
      (fun f => fiberSize f j₁ = m ∧ fiberSize f j₂ = m) = P.biUnion box := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, P,
      Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, box, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hc1, hc2⟩
      let S₁ := Finset.univ.filter (fun i => f i = j₁)
      let S₂ := Finset.univ.filter (fun i => f i = j₂)
      refine ⟨(S₁, S₂), ⟨S₁, hc1, S₂, ⟨?_, hc2⟩, rfl⟩, ?_⟩
      · intro i hi
        rw [Finset.mem_compl]
        intro hi1
        exact hne ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi).2)
      · intro i
        by_cases h1 : f i = j₁
        · have hm1 : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
          simp [hm1, h1]
        · have hm1 : i ∉ S₁ := fun h => h1 (Finset.mem_filter.mp h).2
          by_cases h2 : f i = j₂
          · have hm2 : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩
            simp [hm1, hm2, h2]
          · have hm2 : i ∉ S₂ := fun h => h2 (Finset.mem_filter.mp h).2
            simp [hm1, hm2, h1, h2]
    · rintro ⟨⟨S₁, S₂⟩, ⟨S₁', hc1, S₂', ⟨hsub2, hc2⟩, heqp⟩, hpi⟩
      have h1eq : S₁ = S₁' := (congrArg Prod.fst heqp).symm
      have h2eq : S₂ = S₂' := (congrArg Prod.snd heqp).symm
      subst h1eq; subst h2eq
      have hfib1 : Finset.univ.filter (fun i => f i = j₁) = S₁ := by
        ext i
        have hi := hpi i
        by_cases hm1 : i ∈ S₁
        · simp only [if_pos hm1, Finset.mem_singleton] at hi; simp [hm1, hi]
        · simp only [if_neg hm1] at hi
          by_cases hm2 : i ∈ S₂
          · simp only [if_pos hm2, Finset.mem_singleton] at hi; simp [hm1, hi, hne.symm]
          · simp only [if_neg hm2, Finset.mem_erase, Finset.mem_univ, and_true] at hi
            simp [hm1, hi.2]
      have hfib2 : Finset.univ.filter (fun i => f i = j₂) = S₂ := by
        ext i
        have hi := hpi i
        by_cases hm1 : i ∈ S₁
        · have hm2 : i ∉ S₂ := fun h => (Finset.mem_compl.mp (hsub2 h)) hm1
          simp only [if_pos hm1, Finset.mem_singleton] at hi; simp [hm2, hi, hne]
        · simp only [if_neg hm1] at hi
          by_cases hm2 : i ∈ S₂
          · simp only [if_pos hm2, Finset.mem_singleton] at hi; simp [hm2, hi]
          · simp only [if_neg hm2, Finset.mem_erase, Finset.mem_univ, and_true] at hi
            simp [hm2, hi.1]
      unfold fiberSize
      rw [hfib1, hfib2]
      exact ⟨hc1, hc2⟩
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin n) × Finset (Fin n))) box := by
    intro p₁ hp₁ p₂ hp₂ hpne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    have get_fib : ∀ p ∈ P, f ∈ box p →
        Finset.univ.filter (fun i => f i = j₁) = p.1 ∧
        Finset.univ.filter (fun i => f i = j₂) = p.2 := by
      intro p hp hfp
      simp only [P, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image] at hp
      obtain ⟨S₁, _, S₂, ⟨hsub2, _⟩, rfl⟩ := hp
      rw [Fintype.mem_piFinset] at hfp
      constructor <;> ext i
      · have hi := hfp i
        by_cases hm1 : i ∈ S₁
        · simp only [if_pos hm1, Finset.mem_singleton] at hi; simp [hm1, hi]
        · simp only [if_neg hm1] at hi
          by_cases hm2 : i ∈ S₂
          · simp only [if_pos hm2, Finset.mem_singleton] at hi; simp [hm1, hi, hne.symm]
          · simp only [if_neg hm2, Finset.mem_erase, Finset.mem_univ, and_true] at hi
            simp [hm1, hi.2]
      · have hi := hfp i
        by_cases hm1 : i ∈ S₁
        · have hm2 : i ∉ S₂ := fun h => (Finset.mem_compl.mp (hsub2 h)) hm1
          simp only [if_pos hm1, Finset.mem_singleton] at hi; simp [hm2, hi, hne]
        · simp only [if_neg hm1] at hi
          by_cases hm2 : i ∈ S₂
          · simp only [if_pos hm2, Finset.mem_singleton] at hi; simp [hm2, hi]
          · simp only [if_neg hm2, Finset.mem_erase, Finset.mem_univ, and_true] at hi
            simp [hm2, hi.1]
    have g1 := get_fib p₁ hp₁ hf1
    have g2 := get_fib p₂ hp₂ hf2
    exact hpne (Prod.ext (g1.1.symm.trans g2.1) (g1.2.symm.trans g2.2))
  rw [hbi, Finset.card_biUnion hdisj]
  have hbox_card : ∀ p ∈ P, (box p).card = (n - 2) ^ (n - 2 * m) := by
    intro p hp
    simp only [P, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_image] at hp
    obtain ⟨S₁, ⟨_, hc1⟩, S₂, ⟨hsub2, hc2⟩, rfl⟩ := hp
    dsimp only [box]
    rw [Fintype.card_piFinset]
    have hcard_i : ∀ i : Fin n,
        (if i ∈ S₁ then ({j₁} : Finset (Fin n)) else
          if i ∈ S₂ then {j₂} else (Finset.univ.erase j₁).erase j₂).card =
        if i ∈ S₁ ∪ S₂ then 1 else n - 2 := fun i => by
      by_cases hm1 : i ∈ S₁
      · simp [hm1]
      · by_cases hm2 : i ∈ S₂
        · simp [hm1, hm2]
        · have hnot : i ∉ S₁ ∪ S₂ := by simp [hm1, hm2]
          rw [if_neg hm1, if_neg hm2, if_neg hnot]
          have hj2 : j₂ ∈ (Finset.univ : Finset (Fin n)).erase j₁ :=
            Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩
          rw [Finset.card_erase_of_mem hj2, Finset.card_erase_of_mem (Finset.mem_univ j₁),
            Finset.card_univ, Fintype.card_fin]
          omega
    simp only [hcard_i, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hdisj12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 =>
      (Finset.mem_compl.mp (hsub2 h2)) h1
    have hcompl : (Finset.univ.filter (fun i : Fin n => i ∉ S₁ ∪ S₂)) = (S₁ ∪ S₂)ᶜ := by ext; simp
    rw [hcompl, Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj12,
      hc1, hc2, two_mul]
  rw [Finset.sum_congr rfl hbox_card, Finset.sum_const, smul_eq_mul]
  have hP_card : P.card = n.choose m * (n - m).choose m := by
    dsimp only [P]
    rw [Finset.card_biUnion]
    · have hterm : ∀ S₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ((S₁ᶜ.powersetCard m).image fun S₂ => (S₁, S₂)).card = (n - m).choose m := by
        intro S₁ hS₁
        rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
          Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hS₁).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro S₁ _ S₁' _ hne'
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp2
      exact hne' (congrArg Prod.fst heq).symm
  rw [hP_card]

/-! ### Second-moment lower bound on expected n -/

private lemma paley_zygmund_lower (n m : ℕ) (hn : 2 ≤ n) (hm1 : 1 ≤ m) (h2m : 2 * m ≤ n) :
    let p₁ : ℝ := ((n.choose m : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - m)) / (n : ℝ) ^ n
    let μ : ℝ := (n : ℝ) * p₁
    (m : ℝ) / (1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m)) ≤ expected n := by
  classical
  intro p₁ μ
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnnpos : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have hp1_pos : 0 < p₁ := by
    dsimp only [p₁]
    have hch : 0 < n.choose m := Nat.choose_pos (by omega)
    positivity
  have hμ_pos : 0 < μ := mul_pos hnpos hp1_pos
  let X : (Fin n → Fin n) → ℕ := fun f => (Finset.univ.filter (fun j : Fin n => fiberSize f j = m)).card
  let S : Finset (Fin n → Fin n) := Finset.univ.filter (fun f => 0 < X f)
  have hsumX : ∑ f : Fin n → Fin n, (X f : ℝ) = (n : ℝ) ^ n * μ := by
    have h1 : ∀ f : Fin n → Fin n,
        (X f : ℝ) = ∑ j : Fin n, if fiberSize f j = m then (1 : ℝ) else 0 := fun f => by
      simp [X]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin n,
        (∑ f : Fin n → Fin n, if fiberSize f j = m then (1 : ℝ) else 0) =
          (n.choose m : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - m) := fun j => by
      simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_fiber_eq n m j
    simp_rw [h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [μ, p₁]
    field_simp [hnnpos.ne']
  let p₂ : ℝ := ((n.choose m : ℝ) * ((n - m).choose m : ℝ) * ((n - 2 : ℕ) : ℝ) ^ (n - 2 * m)) /
    (n : ℝ) ^ n
  have hsumX2 : ∑ f : Fin n → Fin n, (X f : ℝ) ^ 2 =
      (n : ℝ) ^ n * (μ + (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p₂) := by
    have h1 : ∀ f : Fin n → Fin n,
        (X f : ℝ) ^ 2 = (∑ j : Fin n, if fiberSize f j = m then (1 : ℝ) else 0) +
          ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
            if fiberSize f j₁ = m ∧ fiberSize f j₂ = m then (1 : ℝ) else 0 := fun f => by
      have hX : (X f : ℝ) = ∑ j : Fin n, if fiberSize f j = m then (1 : ℝ) else 0 := by simp [X]
      rw [hX, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hsplit : ∀ j₁ : Fin n,
          (∑ j₂ : Fin n, (if fiberSize f j₁ = m then (1 : ℝ) else 0) *
            (if fiberSize f j₂ = m then (1 : ℝ) else 0)) =
          (if fiberSize f j₁ = m then (1 : ℝ) else 0) +
          ∑ j₂ ∈ Finset.univ.erase j₁,
            if fiberSize f j₁ = m ∧ fiberSize f j₂ = m then (1 : ℝ) else 0 := fun j₁ => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        congr 1
        · split_ifs <;> norm_num
        · refine Finset.sum_congr rfl fun j₂ _ => ?_
          by_cases h1 : fiberSize f j₁ = m <;> by_cases h2 : fiberSize f j₂ = m <;> simp [h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib]
    simp_rw [h1]
    rw [Finset.sum_add_distrib]
    have hdiag : (∑ f : Fin n → Fin n, ∑ j : Fin n, if fiberSize f j = m then (1 : ℝ) else 0) =
        (n : ℝ) ^ n * μ := by
      have : ∀ f : Fin n → Fin n,
          (∑ j : Fin n, if fiberSize f j = m then (1 : ℝ) else 0) = (X f : ℝ) := fun f => by simp [X]
      simp_rw [this]
      exact hsumX
    have hoff : (∑ f : Fin n → Fin n, ∑ j₁ : Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
          if fiberSize f j₁ = m ∧ fiberSize f j₂ = m then (1 : ℝ) else 0) =
        (n : ℝ) ^ n * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * p₂) := by
      rw [Finset.sum_comm]
      have hinner : ∀ j₁ : Fin n,
          (∑ f : Fin n → Fin n, ∑ j₂ ∈ Finset.univ.erase j₁,
            if fiberSize f j₁ = m ∧ fiberSize f j₂ = m then (1 : ℝ) else 0) =
          ((n - 1 : ℕ) : ℝ) * ((n.choose m : ℝ) * ((n - m).choose m : ℝ) *
            ((n - 2 : ℕ) : ℝ) ^ (n - 2 * m)) := fun j₁ => by
        rw [Finset.sum_comm]
        have hpair : ∀ j₂ ∈ Finset.univ.erase j₁,
            (∑ f : Fin n → Fin n,
              if fiberSize f j₁ = m ∧ fiberSize f j₂ = m then (1 : ℝ) else 0) =
            (n.choose m : ℝ) * ((n - m).choose m : ℝ) * ((n - 2 : ℕ) : ℝ) ^ (n - 2 * m) := by
          intro j₂ hj₂
          have hne : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
          simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_fiber_pair_eq n m hne
        rw [Finset.sum_congr rfl hpair, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [p₂]
      field_simp [hnnpos.ne']
    rw [hdiag, hoff]
    ring
  have hp2_le : p₂ ≤ ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) * p₁ ^ 2 := by
    dsimp only [p₂, p₁]
    have hch_le : ((n - m).choose m : ℝ) ≤ (n.choose m : ℝ) := by
      exact_mod_cast Nat.choose_le_choose m (Nat.sub_le n m)
    have hquad : (n : ℝ) * ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; simp
      rw [h1, h2]; nlinarith
    have hpow_le : ((n : ℝ) * ((n - 2 : ℕ) : ℝ)) ^ (n - 2 * m) ≤
        (((n - 1 : ℕ) : ℝ) ^ 2) ^ (n - 2 * m) :=
      pow_le_pow_left₀ (by positivity) hquad (n - 2 * m)
    have hexp1 : (n : ℝ) ^ n = (n : ℝ) ^ (n - 2 * m) * (n : ℝ) ^ (2 * m) := by
      rw [← pow_add, Nat.sub_add_cancel h2m]
    have hexp2 : ((n - 1 : ℕ) : ℝ) ^ (2 * (n - m)) =
        (((n - 1 : ℕ) : ℝ) ^ 2) ^ (n - 2 * m) * ((n - 1 : ℕ) : ℝ) ^ (2 * m) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hnum_le : ((n - 2 : ℕ) : ℝ) ^ (n - 2 * m) * (n : ℝ) ^ n ≤
        ((n - 1 : ℕ) : ℝ) ^ (2 * (n - m)) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) := by
      rw [hexp1, hexp2, div_pow]
      have hcancel : (((n - 1 : ℕ) : ℝ) ^ 2) ^ (n - 2 * m) * ((n - 1 : ℕ) : ℝ) ^ (2 * m) *
          ((n : ℝ) ^ (2 * m) / ((n - 1 : ℕ) : ℝ) ^ (2 * m)) =
          (((n - 1 : ℕ) : ℝ) ^ 2) ^ (n - 2 * m) * (n : ℝ) ^ (2 * m) := by
        field_simp [hn1pos.ne']
      rw [hcancel, ← mul_assoc, mul_comm (((n - 2 : ℕ) : ℝ) ^ (n - 2 * m)), ← mul_pow]
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    rw [div_pow ((n.choose m : ℝ) * _), mul_div_assoc', div_le_div_iff₀ hnnpos (by positivity)]
    have hsq1 : (((n.choose m : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - m)) ^ 2) =
        (n.choose m : ℝ) * (n.choose m : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (2 * (n - m)) := by
      rw [mul_pow, ← pow_mul, mul_comm (n - m) 2, sq]
    rw [hsq1]
    calc (n.choose m : ℝ) * ((n - m).choose m : ℝ) * ((n - 2 : ℕ) : ℝ) ^ (n - 2 * m) *
          ((n : ℝ) ^ n) ^ 2
        = ((n.choose m : ℝ) * ((n - m).choose m : ℝ)) *
          (((n - 2 : ℕ) : ℝ) ^ (n - 2 * m) * (n : ℝ) ^ n) * (n : ℝ) ^ n := by ring
      _ ≤ ((n.choose m : ℝ) * (n.choose m : ℝ)) *
          (((n - 1 : ℕ) : ℝ) ^ (2 * (n - m)) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m)) *
          (n : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hnum_le (by positivity) (by positivity))
            (by positivity)
          exact mul_le_mul_of_nonneg_left hch_le (by positivity)
      _ = ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) *
          ((n.choose m : ℝ) * (n.choose m : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (2 * (n - m))) *
          (n : ℝ) ^ n := by ring
  have hsumX_S : ∑ f ∈ S, (X f : ℝ) = (n : ℝ) ^ n * μ := by
    rw [← hsumX]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
    have h0 : X f = 0 := by
      have : ¬ (0 < X f) := fun h => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, h⟩)
      omega
    simp [h0]
  have hsumX2_S : ∑ f ∈ S, (X f : ℝ) ^ 2 ≤ ∑ f : Fin n → Fin n, (X f : ℝ) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hcs : ((n : ℝ) ^ n * μ) ^ 2 ≤ (S.card : ℝ) * (∑ f : Fin n → Fin n, (X f : ℝ) ^ 2) := by
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun f => (X f : ℝ))
    rw [hsumX_S] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsumX2_S (Nat.cast_nonneg _))
  have hdenom_pos : 0 < 1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) := by positivity
  have hEX2_le : μ + (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p₂ ≤
      μ ^ 2 * (1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m)) := by
    have hn1le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have h1 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p₂ ≤
        (n : ℝ) * (n : ℝ) * (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) * p₁ ^ 2) := by
      have hp2_nn : 0 ≤ p₂ := by dsimp only [p₂]; positivity
      calc (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p₂
          ≤ (n : ℝ) * (n : ℝ) * p₂ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1le hnpos.le) hp2_nn
        _ ≤ (n : ℝ) * (n : ℝ) * (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) * p₁ ^ 2) :=
            mul_le_mul_of_nonneg_left hp2_le (by positivity)
    have h2 : (n : ℝ) * (n : ℝ) * (((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) * p₁ ^ 2) =
        μ ^ 2 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) := by
      dsimp only [μ]; ring
    have h3 : μ ^ 2 * (1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m)) =
        μ + μ ^ 2 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) := by
      field_simp [hμ_pos.ne']
    linarith
  have hprobS : 1 / (1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m)) ≤
      (S.card : ℝ) / (n : ℝ) ^ n := by
    rw [div_le_div_iff₀ hdenom_pos hnnpos, one_mul]
    have hstep : ((n : ℝ) ^ n) ^ 2 * μ ^ 2 ≤
        (S.card : ℝ) * (n : ℝ) ^ n * (μ ^ 2 * (1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m))) := by
      rw [hsumX2] at hcs
      calc ((n : ℝ) ^ n) ^ 2 * μ ^ 2 = ((n : ℝ) ^ n * μ) ^ 2 := by ring
        _ ≤ (S.card : ℝ) * ((n : ℝ) ^ n * (μ + (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p₂)) := hcs
        _ = (S.card : ℝ) * (n : ℝ) ^ n * (μ + (n : ℝ) * ((n - 1 : ℕ) : ℝ) * p₂) := by ring
        _ ≤ (S.card : ℝ) * (n : ℝ) ^ n *
            (μ ^ 2 * (1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m))) :=
          mul_le_mul_of_nonneg_left hEX2_le (by positivity)
    have hpos_cancel : 0 < (n : ℝ) ^ n * μ ^ 2 := by positivity
    nlinarith
  have hexp_ge : (m : ℝ) * ((S.card : ℝ) / (n : ℝ) ^ n) ≤ expected n := by
    unfold expected
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hnnpos.le
    calc (m : ℝ) * (S.card : ℝ) = ∑ _f ∈ S, (m : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ S, (macc f : ℝ) := by
          refine Finset.sum_le_sum fun f hf => ?_
          have hpos : 0 < X f := (Finset.mem_filter.mp hf).2
          obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
          have hfj : fiberSize f j = m := (Finset.mem_filter.mp hj).2
          have hle : m ≤ macc f := hfj ▸ Finset.le_sup (f := fiberSize f) (Finset.mem_univ j)
          exact_mod_cast hle
      _ ≤ ∑ f : Fin n → Fin n, (macc f : ℝ) := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  calc (m : ℝ) / (1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m))
      = (m : ℝ) * (1 / (1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m))) := by ring
    _ ≤ (m : ℝ) * ((S.card : ℝ) / (n : ℝ) ^ n) := mul_le_mul_of_nonneg_left hprobS (Nat.cast_nonneg _)
    _ ≤ expected n := hexp_ge

private lemma mu_lower_bound (n m : ℕ) (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hsq : 2 * m ^ 2 ≤ n) :
    (n : ℝ) / (2 * Real.exp 2 * (m : ℝ) ^ m) ≤
      (n : ℝ) * (((n.choose m : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - m)) / (n : ℝ) ^ n) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmle : m ≤ n := by nlinarith
  have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hchoose_lb : ((n - m : ℕ) : ℝ) ^ m ≤ (n.choose m : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast sub_pow_le_choose_mul_factorial n m hmle
  have hsub_cast : ((n - m : ℕ) : ℝ) / (n : ℝ) = 1 - (m : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hmle]; field_simp [hnpos.ne']
  have hbern : (1 : ℝ) / 2 ≤ (((n - m : ℕ) : ℝ) / (n : ℝ)) ^ m := by
    rw [hsub_cast]
    have hx0 : 0 ≤ (m : ℝ) / (n : ℝ) := by positivity
    have hx1 : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hmle)
    have hb := bernoulli_sub hx0 hx1 m
    have hsqR : 2 * (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hsq
    have hmx : (m : ℝ) * ((m : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
      rw [mul_div_assoc', ← sq, div_le_iff₀ hnpos]; linarith
    linarith
  have hfac_le : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast factorial_le_pow m
  have hch_div : (1 : ℝ) / (2 * (m : ℝ) ^ m) ≤ (n.choose m : ℝ) / (n : ℝ) ^ m := by
    have h1 : (1 / 2 : ℝ) / (m.factorial : ℝ) ≤ (n.choose m : ℝ) / (n : ℝ) ^ m := by
      rw [div_le_div_iff₀ hmf_pos (by positivity)]
      have h2 : (1 / 2 : ℝ) * (n : ℝ) ^ m ≤ ((n - m : ℕ) : ℝ) ^ m := by
        rw [div_pow] at hbern
        rwa [le_div_iff₀ (by positivity)] at hbern
      exact h2.trans hchoose_lb
    have h2 : (1 : ℝ) / (2 * (m : ℝ) ^ m) ≤ (1 / 2 : ℝ) / (m.factorial : ℝ) := by
      rw [show (1 / 2 : ℝ) / (m.factorial : ℝ) = 1 / (2 * (m.factorial : ℝ)) by ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h2.trans h1
  have hexp_ge := one_sub_inv_pow_ge_exp_neg_two (n := n) (m := m) hn
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ m * (n : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hmle]
  have hprod : ((n.choose m : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - m)) / (n : ℝ) ^ n =
      ((n.choose m : ℝ) / (n : ℝ) ^ m) * ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - m)) := by
    rw [hpow, div_pow]; ring
  rw [hprod]
  have hstep : (1 : ℝ) / (2 * Real.exp 2 * (m : ℝ) ^ m) ≤
      ((n.choose m : ℝ) / (n : ℝ) ^ m) * ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - m)) := by
    have hrew : (1 : ℝ) / (2 * Real.exp 2 * (m : ℝ) ^ m) =
        ((1 : ℝ) / (2 * (m : ℝ) ^ m)) * Real.exp (-2) := by
      rw [Real.exp_neg]; field_simp
    rw [hrew]
    exact mul_le_mul hch_div hexp_ge (Real.exp_pos _).le (by positivity)
  calc (n : ℝ) / (2 * Real.exp 2 * (m : ℝ) ^ m)
      = (n : ℝ) * ((1 : ℝ) / (2 * Real.exp 2 * (m : ℝ) ^ m)) := by ring
    _ ≤ (n : ℝ) * (((n.choose m : ℝ) / (n : ℝ) ^ m) * ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n - m))) :=
        mul_le_mul_of_nonneg_left hstep hnpos.le

/-! ### Asymptotic analysis: E_n / (log n / log log n) -> 1 -/

private lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private lemma tendsto_log_div_self : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
  simpa using h

private lemma tendsto_log_sq_div_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 2 one_ne_zero
  have h' : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (nhds 0) := by simpa using h
  exact h'.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_div_sqrt_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max b 0 ^ 2), fun n hn => by
      have hle : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hsq := Real.sqrt_le_sqrt hle
      rw [Real.sqrt_sq (le_max_right b 0)] at hsq
      exact (le_max_left b 0).trans hsq⟩
  have h2 := (tendsto_log_div_self.comp h1).const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.log (Real.sqrt (n : ℝ)) = Real.log (n : ℝ) / 2 := Real.log_sqrt hnpos.le
  dsimp only [Function.comp_def]
  rw [hlog]
  ring

private lemma eventually_le_of_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0))
    (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, u n ≤ c := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu c hc
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h.le

private lemma tendsto_log_div_log_log_atTop :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := by
  have h0 := tendsto_log_div_self.comp tendsto_log_nat
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp tendsto_log_nat) 1)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp tendsto_log_log_nat) 1)
  have hMpos : 0 < max M 1 := by positivity
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp h0 (1 / max M 1) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), fun n hn => ?_⟩
  have hL1 : 1 ≤ Real.log (n : ℝ) := hN₀ n (le_trans (le_max_left _ _) hn)
  have hLL1 : 1 ≤ Real.log (Real.log (n : ℝ)) :=
    hN₁ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
  have hLpos : 0 < Real.log (n : ℝ) := by linarith
  have hLLpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hlt : dist (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) 0 < 1 / max M 1 :=
    hN₂ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  rw [Real.dist_eq, sub_zero] at hlt
  rw [abs_of_pos (div_pos hLLpos hLpos)] at hlt
  have hinv : max M 1 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hLLpos]
    rw [div_lt_div_iff₀ hLpos hMpos] at hlt
    linarith
  exact (le_max_left M 1).trans hinv

private lemma tendsto_expected_upper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      expected n / (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) < 1 + ε := by
  set δ : ℝ := min (ε / 2) 1
  have hδpos : 0 < δ := lt_min (by linarith) one_pos
  have hδle : δ ≤ ε / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set η : ℝ := δ / (4 * (1 + δ))
  have hηpos : 0 < η := by positivity
  have hLL_big : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.log (Real.log (n : ℝ)) :=
    (Filter.tendsto_atTop.mp tendsto_log_log_nat) 4
  have hL_big : ∀ᶠ n : ℕ in atTop, 16 ≤ Real.log (n : ℝ) :=
    (Filter.tendsto_atTop.mp tendsto_log_nat) 16
  have hLLL_small : ∀ᶠ n : ℕ in atTop,
      Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) ≤ η / 2 :=
    eventually_le_of_tendsto_zero (tendsto_log_div_self.comp tendsto_log_log_nat) (η / 2) (by positivity)
  have h1LL_small : ∀ᶠ n : ℕ in atTop, 1 / Real.log (Real.log (n : ℝ)) ≤ η / 2 := by
    have h := eventually_le_of_tendsto_zero (tendsto_inv_atTop_zero.comp tendsto_log_log_nat)
      (η / 2) (by positivity)
    filter_upwards [h] with n hn
    simpa [one_div] using hn
  have h_ratio_big : ∀ᶠ n : ℕ in atTop,
      8 / ε ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
    (Filter.tendsto_atTop.mp tendsto_log_div_log_log_atTop) (8 / ε)
  have h_err1 : ∀ᶠ n : ℕ in atTop,
      12 * Real.log (n : ℝ) * Real.exp (-(δ / 4) * Real.log (n : ℝ)) ≤ 1 := by
    have hexp_lim : Tendsto (fun n : ℕ => 12 * Real.log (n : ℝ) * Real.exp (-(δ / 4) * Real.log (n : ℝ)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => (48 / δ) * (Real.log x / x)) atTop (nhds 0) := by
        simpa using tendsto_log_div_self.const_mul (48 / δ)
      have h2 : Tendsto (fun n : ℕ => Real.exp ((δ / 4) * Real.log (n : ℝ))) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_log_nat.const_mul_atTop (by positivity))
      have h3 := h1.comp h2
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n _
      dsimp only [Function.comp_def]
      rw [Real.log_exp, show -(δ / 4) * Real.log (n : ℝ) = -((δ / 4) * Real.log (n : ℝ)) by ring,
        Real.exp_neg]
      have hδne : δ ≠ 0 := hδpos.ne'
      field_simp [hδne]
      ring
    exact eventually_le_of_tendsto_zero hexp_lim 1 one_pos
  filter_upwards [Filter.eventually_ge_atTop 3, hLL_big, hL_big, hLLL_small, h1LL_small,
    h_ratio_big, h_err1] with n hn3 hLL4 hL16 hLLL h1LL hrat herr1
  set L := Real.log (n : ℝ)
  set LL := Real.log L
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith
  have hLLpos : 0 < LL := by linarith
  have hbase_pos : 0 < L / LL := div_pos hLpos hLLpos
  set m : ℕ := Nat.ceil ((1 + δ) * (L / LL))
  have hm_ge : (1 + δ) * (L / LL) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < (1 + δ) * (L / LL) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_ge
  have hm_ge_base : L / LL ≤ (m : ℝ) := by nlinarith
  have hlogm_ge : (1 - η) * LL ≤ Real.log (m : ℝ) - 1 := by
    have h1 : Real.log (L / LL) ≤ Real.log (m : ℝ) := Real.log_le_log hbase_pos hm_ge_base
    rw [Real.log_div hLpos.ne' hLLpos.ne'] at h1
    have h2 : Real.log LL ≤ (η / 2) * LL := by
      rwa [div_le_iff₀ hLLpos] at hLLL
    have h3 : 1 ≤ (η / 2) * LL := by
      rwa [div_le_iff₀ hLLpos] at h1LL
    linarith
  have hm_prod : (1 + δ / 4) * L ≤ (m : ℝ) * (Real.log (m : ℝ) - 1) := by
    have h1 : (1 + δ) * (1 - η) ≥ 1 + δ / 4 := by
      have hne : (1 + δ) ≠ 0 := by linarith
      dsimp only [η]
      field_simp [hne]
      linarith
    have h2 : (1 + δ) * (L / LL) * ((1 - η) * LL) = (1 + δ) * (1 - η) * L := by
      field_simp [hLLpos.ne']
    have h1m : 0 ≤ (1 - η) * LL := by
      have : η < 1 := by
        dsimp only [η]
        rw [div_lt_one (by linarith)]
        linarith
      nlinarith
    calc (1 + δ / 4) * L ≤ (1 + δ) * (1 - η) * L := by nlinarith
      _ = (1 + δ) * (L / LL) * ((1 - η) * LL) := h2.symm
      _ ≤ (m : ℝ) * (Real.log (m : ℝ) - 1) :=
          mul_le_mul hm_ge hlogm_ge h1m hm_pos.le
  have hfac_lb : ∀ k : ℕ, 1 ≤ k →
      Real.exp ((k : ℝ) * (Real.log (k : ℝ) - 1)) ≤ (k.factorial : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1 := pow_div_factorial_le_exp k
    have h2 : Real.exp ((k : ℝ) * (Real.log (k : ℝ) - 1)) = (k : ℝ) ^ k / Real.exp (k : ℝ) := by
      rw [mul_sub, mul_one, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hkpos]
    rw [h2, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at h1
    linarith
  have hm1 : 1 ≤ m := by
    have h1m : 1 ≤ (m : ℝ) := by
      have h1b : 1 ≤ L / LL := by
        rw [le_div_iff₀ hLLpos, one_mul]
        linarith [Real.log_le_sub_one_of_pos hLpos]
      linarith
    exact_mod_cast h1m
  have hterm1 : 3 * (m : ℝ) * ((n : ℝ) / (m.factorial : ℝ)) ≤ 1 := by
    have hmf : Real.exp ((1 + δ / 4) * L) ≤ (m.factorial : ℝ) :=
      (Real.exp_le_exp.mpr hm_prod).trans (hfac_lb m hm1)
    have hn_eq : (n : ℝ) = Real.exp L := (Real.exp_log hnpos).symm
    have hdiv : (n : ℝ) / (m.factorial : ℝ) ≤ Real.exp (-(δ / 4) * L) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))]
      calc (n : ℝ) = Real.exp L := hn_eq
        _ = Real.exp (-(δ / 4) * L) * Real.exp ((1 + δ / 4) * L) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(δ / 4) * L) * (m.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hmf (Real.exp_pos _).le
    have h3m_le : 3 * (m : ℝ) ≤ 12 * L := by
      have h1 : (1 + δ) * (L / LL) ≤ 2 * (L / 4) := by
        have : L / LL ≤ L / 4 := div_le_div_of_nonneg_left hLpos.le (by norm_num) hLL4
        nlinarith
      linarith
    calc 3 * (m : ℝ) * ((n : ℝ) / (m.factorial : ℝ))
        ≤ (12 * L) * Real.exp (-(δ / 4) * L) :=
          mul_le_mul h3m_le hdiv (by positivity) (by positivity)
      _ ≤ 1 := herr1
  have hterm2 : (n : ℝ) * ((n : ℝ) / ((3 * m).factorial : ℝ)) ≤ 1 := by
    have h3m_prod : 3 * L ≤ ((3 * m : ℕ) : ℝ) * (Real.log ((3 * m : ℕ) : ℝ) - 1) := by
      have hcast3m : ((3 * m : ℕ) : ℝ) = 3 * (m : ℝ) := by push_cast; ring
      rw [hcast3m]
      have hlog3m : Real.log (m : ℝ) ≤ Real.log (3 * (m : ℝ)) :=
        Real.log_le_log hm_pos (by linarith)
      have hLle : L ≤ (m : ℝ) * (Real.log (m : ℝ) - 1) := by nlinarith
      nlinarith
    have h3mf : (n : ℝ) ^ 3 ≤ ((3 * m).factorial : ℝ) := by
      calc (n : ℝ) ^ 3 = Real.exp (3 * L) := by
            rw [show (3 : ℝ) * L = ((3 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul,
              Real.exp_log hnpos]
        _ ≤ Real.exp (((3 * m : ℕ) : ℝ) * (Real.log ((3 * m : ℕ) : ℝ) - 1)) :=
            Real.exp_le_exp.mpr h3m_prod
        _ ≤ ((3 * m).factorial : ℝ) := hfac_lb (3 * m) (by omega)
    have h3mf_pos : (0 : ℝ) < ((3 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [mul_div_assoc', div_le_one h3mf_pos]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hupper := expected_upper_three_split n m (by omega)
  have hexp_lt : expected n < (1 + ε) * (L / LL) := by
    have h3lt : (3 : ℝ) < (ε / 2) * (L / LL) := by
      have : (4 : ℝ) ≤ (ε / 2) * (L / LL) := by
        rw [show (4 : ℝ) = (ε / 2) * (8 / ε) by field_simp [hε.ne']; ring]
        exact mul_le_mul_of_nonneg_left hrat (by positivity)
      linarith
    nlinarith
  rwa [div_lt_iff₀ hbase_pos]

private lemma tendsto_expected_lower (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
      1 - ε < expected n / (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  set δ : ℝ := ε / 4 with hδ_def
  have hδpos : 0 < δ := by positivity
  have hδ_lt : 2 * δ < 1 := by rw [hδ_def]; linarith
  have hL_big : ∀ᶠ n : ℕ in atTop, 16 ≤ Real.log (n : ℝ) :=
    (Filter.tendsto_atTop.mp tendsto_log_nat) 16
  have hLL_big : ∀ᶠ n : ℕ in atTop, 4 ≤ Real.log (Real.log (n : ℝ)) :=
    (Filter.tendsto_atTop.mp tendsto_log_log_nat) 4
  have hrat_big : ∀ᶠ n : ℕ in atTop,
      8 / ε ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
    (Filter.tendsto_atTop.mp tendsto_log_div_log_log_atTop) (8 / ε)
  have hsq_small : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 4 :=
    eventually_le_of_tendsto_zero tendsto_log_sq_div_nat (1 / 4) (by norm_num)
  have hmu_big : ∀ᶠ n : ℕ in atTop,
      Real.log (2 * Real.exp 2 / δ) / δ ≤ Real.log (n : ℝ) :=
    (Filter.tendsto_atTop.mp tendsto_log_nat) _
  have hratio_small : ∀ᶠ n : ℕ in atTop,
      4 * Real.log (n : ℝ) / (n : ℝ) ≤ Real.log (1 + δ) := by
    have hlim : Tendsto (fun n : ℕ => 4 * Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have h := (tendsto_log_div_self.comp tendsto_natCast_atTop_atTop).const_mul 4
      rw [mul_zero] at h
      exact h.congr fun n => by dsimp only [Function.comp_def]; ring
    exact eventually_le_of_tendsto_zero hlim (Real.log (1 + δ)) (Real.log_pos (by linarith))
  filter_upwards [Filter.eventually_ge_atTop 4, hL_big, hLL_big, hrat_big, hsq_small,
    hmu_big, hratio_small] with n hn4 hL16 hLL4 hrat hsq hmu_ev hratio_ev
  set L := Real.log (n : ℝ)
  set LL := Real.log L
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : 0 < L := by linarith
  have hLLpos : 0 < LL := by linarith
  have hbase_pos : 0 < L / LL := div_pos hLpos hLLpos
  have h1mδ : 0 ≤ 1 - δ := by linarith
  set m : ℕ := ⌊(1 - δ) * (L / LL)⌋₊
  have hm_le : (m : ℝ) ≤ (1 - δ) * (L / LL) := Nat.floor_le (by positivity)
  have hm_gt : (1 - δ) * (L / LL) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one ((1 - δ) * (L / LL))
    linarith
  have hm_ge2 : 2 ≤ m := by
    have h1 : (2 : ℝ) ≤ (1 - δ) * (L / LL) := by
      have h8 : (8 : ℝ) ≤ L / LL := by
        have : (8 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε0]; linarith
        linarith
      nlinarith
    exact Nat.le_floor h1
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_le_L : (m : ℝ) ≤ L := by
    have : L / LL ≤ L := by rw [div_le_iff₀ hLLpos]; nlinarith
    nlinarith
  have h2m2 : 2 * m ^ 2 ≤ n := by
    have h1 : (m : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hm_pos.le hm_le_L 2
    have h2 : L ^ 2 ≤ (n : ℝ) / 4 := by
      have hsq' : L ^ 2 ≤ 1 / 4 * (n : ℝ) := (div_le_iff₀ hnpos).mp hsq
      linarith
    have h3 : 2 * (m : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
    exact_mod_cast h3
  have h2m : 2 * m ≤ n := by nlinarith
  let p₁ : ℝ := ((n.choose m : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - m)) / (n : ℝ) ^ n
  let μ : ℝ := (n : ℝ) * p₁
  have hμ_lb : (1 : ℝ) / δ ≤ μ := by
    have h1 := mu_lower_bound n m (by omega) hm1 h2m2
    have hlogm : Real.log (m : ℝ) ≤ LL := Real.log_le_log hm_pos hm_le_L
    have hmlogm : (m : ℝ) * Real.log (m : ℝ) ≤ (1 - δ) * L := by
      calc (m : ℝ) * Real.log (m : ℝ)
          ≤ (m : ℝ) * LL := mul_le_mul_of_nonneg_left hlogm hm_pos.le
        _ ≤ ((1 - δ) * (L / LL)) * LL := mul_le_mul_of_nonneg_right hm_le hLLpos.le
        _ = (1 - δ) * L := by field_simp [hLLpos.ne']
    have hnm_lb : Real.exp (δ * L) ≤ (n : ℝ) / (m : ℝ) ^ m := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp (δ * L) * (m : ℝ) ^ m
          = Real.exp (δ * L + (m : ℝ) * Real.log (m : ℝ)) := by
            rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hm_pos]
        _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
        _ = (n : ℝ) := Real.exp_log hnpos
    have hexp_ge : 2 * Real.exp 2 / δ ≤ Real.exp (δ * L) := by
      have harg : Real.log (2 * Real.exp 2 / δ) ≤ δ * L := by
        have hmu' : Real.log (2 * Real.exp 2 / δ) ≤ L * δ := (div_le_iff₀ hδpos).mp hmu_ev
        linarith
      calc 2 * Real.exp 2 / δ = Real.exp (Real.log (2 * Real.exp 2 / δ)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (δ * L) := Real.exp_le_exp.mpr harg
    have h2 : (1 : ℝ) / δ ≤ (n : ℝ) / (2 * Real.exp 2 * (m : ℝ) ^ m) := by
      rw [show (n : ℝ) / (2 * Real.exp 2 * (m : ℝ) ^ m) =
          ((n : ℝ) / (m : ℝ) ^ m) / (2 * Real.exp 2) by ring]
      rw [le_div_iff₀ (by positivity)]
      calc (1 : ℝ) / δ * (2 * Real.exp 2) = 2 * Real.exp 2 / δ := by ring
        _ ≤ Real.exp (δ * L) := hexp_ge
        _ ≤ (n : ℝ) / (m : ℝ) ^ m := hnm_lb
    exact h2.trans h1
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_lb
  have h1_div_μ : 1 / μ ≤ δ := by
    rw [div_le_iff₀ hμ_pos]
    rw [div_le_iff₀ hδpos] at hμ_lb
    linarith
  have hpow_le : ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) ≤ 1 + δ := by
    have hn1pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hbase : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((n - 1 : ℕ) : ℝ)) := by
      have hne : (n : ℝ) - 1 ≠ 0 := by linarith
      have h1 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 / ((n - 1 : ℕ) : ℝ) + 1 := by
        rw [hcast]; field_simp [hne]; ring
      rw [h1]
      exact Real.add_one_le_exp _
    have hexp_arg : ((2 * m : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) ≤ Real.log (1 + δ) := by
      have h2m_le : ((2 * m : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
      have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [hcast]
        have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      calc ((2 * m : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ))
          ≤ (2 * L) * (1 / ((n : ℝ) / 2)) :=
            mul_le_mul h2m_le (one_div_le_one_div_of_le (by positivity) hn1_ge) (by positivity) (by positivity)
        _ = 4 * L / (n : ℝ) := by ring
        _ ≤ Real.log (1 + δ) := hratio_ev
    calc ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m)
        ≤ (Real.exp (1 / ((n - 1 : ℕ) : ℝ))) ^ (2 * m) :=
          pow_le_pow_left₀ (by positivity) hbase (2 * m)
      _ = Real.exp (((2 * m : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log (1 + δ)) := Real.exp_le_exp.mpr hexp_arg
      _ = 1 + δ := Real.exp_log (by linarith)
  have hpz := paley_zygmund_lower n m (by omega) hm1 h2m
  have hdenom_le : 1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) ≤ 1 + 2 * δ := by linarith
  have hdenom_pos : 0 < 1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m) := by positivity
  have hm_div : (1 - ε) * (L / LL) < (m : ℝ) / (1 + 2 * δ) := by
    rw [lt_div_iff₀ (by linarith)]
    have h1lt : (1 : ℝ) < δ * (L / LL) := by
      have : (2 : ℝ) ≤ δ * (L / LL) := by
        rw [show (2 : ℝ) = δ * (8 / ε) by dsimp only [δ]; field_simp [hε0.ne']; ring]
        exact mul_le_mul_of_nonneg_left hrat hδpos.le
      linarith
    have hm_gt2 : (1 - 2 * δ) * (L / LL) < (m : ℝ) := by linarith
    have hcoef : (1 - ε) * (1 + 2 * δ) ≤ 1 - 2 * δ := by
      dsimp only [δ]; nlinarith
    nlinarith
  have hexp_gt : (1 - ε) * (L / LL) < expected n := by
    calc (1 - ε) * (L / LL) < (m : ℝ) / (1 + 2 * δ) := hm_div
      _ ≤ (m : ℝ) / (1 / μ + ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * m)) :=
          div_le_div_of_nonneg_left hm_pos.le hdenom_pos hdenom_le
      _ ≤ expected n := hpz
  rwa [lt_div_iff₀ hbase_pos]

private lemma tendsto_expected_gonnet :
    Tendsto (fun n : ℕ ↦ expected n / (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hboth := (tendsto_expected_upper ε' hε'0).and (tendsto_expected_lower ε' hε'0 hε'1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hboth
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hup, hlo⟩ := hN n hn
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_expected_div_log :
    Tendsto (fun n : ℕ ↦ expected n / Real.log (n : ℝ)) atTop (nhds 0) := by
  have h1 := tendsto_expected_gonnet
  have h2 : Tendsto (fun n : ℕ ↦ (Real.log (Real.log (n : ℝ)))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_log_nat
  have hprod := h1.mul h2
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [(Filter.tendsto_atTop.mp tendsto_log_log_nat) 1,
    (Filter.tendsto_atTop.mp tendsto_log_nat) 1] with n hLL hL
  have hLLne : Real.log (Real.log (n : ℝ)) ≠ 0 := by linarith
  have hLne : Real.log (n : ℝ) ≠ 0 := by linarith
  field_simp [hLLne, hLne]

private lemma tendsto_expected_div_sqrt :
    Tendsto (fun n : ℕ ↦ expected n / Real.sqrt (n : ℝ)) atTop (nhds 0) := by
  have hprod := tendsto_expected_div_log.mul tendsto_log_div_sqrt_nat
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hLpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  field_simp [hLpos.ne']

private lemma no_pos_limit_of_tendsto_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    ¬ ∃ L : ℝ, 0 < L ∧ Tendsto u atTop (nhds L) := by
  rintro ⟨L, hLpos, hL⟩
  have h0 : L = 0 := tendsto_nhds_unique hL hu
  linarith

theorem main_proved : type_of% @OMA.S_mo_293674_c2.main :=
  ⟨no_pos_limit_of_tendsto_zero tendsto_expected_div_log,
    tendsto_expected_gonnet,
    ⟨tendsto_expected_div_log,
      tendsto_expected_div_sqrt,
      no_pos_limit_of_tendsto_zero tendsto_expected_div_sqrt⟩⟩

end OMA.S_mo_293674_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_293674_c2.main :=
  OMA.S_mo_293674_c2_Proof.main_proved
