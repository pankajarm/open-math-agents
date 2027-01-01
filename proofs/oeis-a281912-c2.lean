import OMAStatements.S_oeis_a281912_c2
import Mathlib

/-!
Route. Part (i) is this edition's. Appending a ball of color x to a sequence w adds one repeated
ball exactly when x already occurs in w, so the number of colors used plus the number of
repeated balls is the length. Let R j k count the sequences of length k with j repeated balls.
Splitting off the last ball gives R 0 (k+1) = R 0 k * (n - k) and
R 1 (k+1) = R 1 k * (n + 1 - k) + R 0 k * k, hence R 0 k = n.descFactorial k and
R 1 k = binomial(k, 2) * n.descFactorial (k - 1). A sequence with one repeated ball uses k - 1 of
the n colors, so k ≤ n + 1, and the count is the sum of R 1 k for k ≤ n + 1, which is the entry's
formula.

Part (ii) is the earlier edition's proof on upstream main (proofs/oeis-a281912.lean), copied with
the namespace changed. Credit: @ivillar for the earlier statement, and the authors of that proof.
-/

namespace OMA.P_oeis_a281912_c2
open Finset Nat OMA.S_oeis_a281912_c2

/-! The earlier edition's lemmas, copied. -/

def kC (n : ℕ) : ℚ := ∑ p ∈ antidiagonal n, ((p.1 + 1 : ℕ) : ℚ) / p.2 !

def kD (n : ℕ) : ℚ := ∑ p ∈ antidiagonal n, 1 / (p.2 ! : ℚ)

theorem kB (n : ℕ) : a n = n ! * ∑ k ∈ range (n + 1), ((k + 1).choose 2 : ℚ) / (n - k)! := by
  rw [sum_range_succ', a, show Icc 2 (n + 1) = Ico 2 (n + 2) from rfl, sum_Ico_eq_sum_range]
  congr 1
  simp
  exact sum_congr rfl fun k _ => by rw [show n + 1 - (2 + k) = n - (k + 1) by omega, add_comm 2]

theorem kE (n : ℕ) : e n = n ! * kD n := by
  rw [e, kD, ← Nat.sum_antidiagonal_swap]
  simp only [Prod.snd_swap]
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => 1 / (i ! : ℚ)), mul_sum]
  simp [div_eq_mul_inv]

theorem kF (n : ℕ) : n ! * kC n = n * (n ! * kD n) + 1 := by
  induction n with
  | zero => simp [kC, kD]
  | succ n ih =>
    simp only [kC, kD, Nat.sum_antidiagonal_succ, Nat.cast_succ, add_div, sum_add_distrib, factorial_succ] at *
    push_cast
    field_simp
    linear_combination (n + 1) * ih

theorem part2 (n : ℕ) : a (n + 1) = (n + 1) * (a n + e (n + 1) - e n) := by
  rw [kB, kB, kE, kE, ← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((i + 1).choose 2 : ℚ) / j !), ← Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ((i + 1).choose 2 : ℚ) / j !)]
  have := kF n
  simp only [kC, kD, Nat.sum_antidiagonal_succ, Nat.choose_succ_succ (_ + 1) 1, Nat.choose_one_right, Nat.cast_add, add_div, sum_add_distrib, factorial_succ, zero_add, Nat.choose_eq_zero_of_lt one_lt_two] at *
  push_cast at *
  field_simp
  linear_combination (n + 1) * this

/-! The ball sequences. -/

lemma repeats_snoc {k n : ℕ} (w : Fin k → Fin n) (x : Fin n) :
    repeats (Fin.snoc w x : Fin (k + 1) → Fin n) = repeats w + if x ∈ univ.image w then 1 else 0 := by
  unfold repeats
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    congr 1
    apply propext
    simp only [Fin.snoc_castSucc]
    constructor
    · rintro ⟨j, hj, h⟩
      have hjk : (j : ℕ) < k := lt_of_lt_of_le hj (Nat.le_of_lt_succ (by simp))
      refine ⟨⟨j, hjk⟩, ?_, ?_⟩
      · exact Fin.mk_lt_of_lt_val (by simpa [Fin.lt_def] using hj)
      · have : j = Fin.castSucc ⟨j, hjk⟩ := rfl
        rw [this, Fin.snoc_castSucc] at h
        exact h
    · rintro ⟨j, hj, h⟩
      exact ⟨Fin.castSucc j, Fin.castSucc_lt_castSucc_iff.mpr hj, by rw [Fin.snoc_castSucc]; exact h⟩
  · simp only [Fin.snoc_last, mem_image, mem_univ, true_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨j, hj, h⟩
      have hjk : (j : ℕ) < k := by simpa [Fin.lt_def] using hj
      refine ⟨⟨j, hjk⟩, ?_⟩
      have : j = Fin.castSucc ⟨j, hjk⟩ := rfl
      rw [this, Fin.snoc_castSucc] at h
      exact h
    · rintro ⟨j, h⟩
      exact ⟨Fin.castSucc j, Fin.castSucc_lt_last j, by rw [Fin.snoc_castSucc]; exact h⟩

lemma image_snoc {k n : ℕ} (w : Fin k → Fin n) (x : Fin n) :
    univ.image (Fin.snoc w x : Fin (k + 1) → Fin n) = insert x (univ.image w) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert, Fin.exists_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last]
  tauto

lemma card_image_add {n : ℕ} : ∀ {k : ℕ} (w : Fin k → Fin n), #(univ.image w) + repeats w = k
  | 0, w => by simp [repeats]
  | k + 1, w => by
    rw [← Fin.snoc_init_self w, image_snoc, repeats_snoc]
    have ih := card_image_add (Fin.init w)
    by_cases hx : w (Fin.last k) ∈ univ.image (Fin.init w)
    · rw [insert_eq_of_mem hx, if_pos hx]; omega
    · rw [card_insert_of_notMem hx, if_neg hx]; omega

/-- Sequences of length k with j repeated balls. -/
def R (n j k : ℕ) : ℕ := #(univ.filter fun w : Fin k → Fin n => repeats w = j)

lemma R_succ (n j k : ℕ) :
    R n j (k + 1) = ∑ w : Fin k → Fin n, #(univ.filter fun x : Fin n => repeats (Fin.snoc w x : Fin (k + 1) → Fin n) = j) := by
  have : R n j (k + 1) = #(univ.filter fun q : (Fin k → Fin n) × Fin n =>
      repeats (Fin.snoc q.1 q.2 : Fin (k + 1) → Fin n) = j) := by
    refine card_bij' (fun v _ => (Fin.init v, v (Fin.last k))) (fun q _ => Fin.snoc q.1 q.2) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [Fin.snoc_init_self]; exact hv
    · intro q hq
      simpa using hq
    · intro v _; exact Fin.snoc_init_self v
    · intro q _; simp
  rw [this, card_filter, Fintype.sum_prod_type]
  simp only [card_filter]

lemma count_x_not {k n : ℕ} (w : Fin k → Fin n) :
    #(univ.filter fun x : Fin n => x ∉ univ.image w) = n - #(univ.image w) := by
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), Finset.card_univ,
    Fintype.card_fin]

lemma count_x_in {k n : ℕ} (w : Fin k → Fin n) :
    #(univ.filter fun x : Fin n => x ∈ univ.image w) = #(univ.image w) := by
  rw [filter_mem_eq_inter, univ_inter]

lemma R0_succ (n k : ℕ) : R n 0 (k + 1) = R n 0 k * (n - k) := by
  rw [R_succ]
  have : ∀ w : Fin k → Fin n, #(univ.filter fun x : Fin n => repeats (Fin.snoc w x : Fin (k + 1) → Fin n) = 0) =
      if repeats w = 0 then n - k else 0 := by
    intro w
    have hw := card_image_add w
    simp only [repeats_snoc]
    split_ifs with h
    · rw [show n - k = n - #(univ.image w) by omega, ← count_x_not w]
      congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
      split_ifs <;> simp_all
    · rw [Finset.card_eq_zero, filter_eq_empty_iff]
      intro x _ hx; omega
  simp only [this]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  rfl

lemma R1_succ (n k : ℕ) : R n 1 (k + 1) = R n 1 k * (n + 1 - k) + R n 0 k * k := by
  rw [R_succ]
  have : ∀ w : Fin k → Fin n, #(univ.filter fun x : Fin n => repeats (Fin.snoc w x : Fin (k + 1) → Fin n) = 1) =
      (if repeats w = 1 then n + 1 - k else 0) + (if repeats w = 0 then k else 0) := by
    intro w
    have hw := card_image_add w
    simp only [repeats_snoc]
    by_cases h1 : repeats w = 1
    · rw [if_pos h1, if_neg (by omega), add_zero, show n + 1 - k = n - #(univ.image w) by omega,
        ← count_x_not w]
      congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
      split_ifs <;> simp_all
    · by_cases h0 : repeats w = 0
      · rw [if_neg h1, if_pos h0, zero_add]
        refine Eq.trans ?_ (show #(univ.image w) = k by omega)
        rw [← count_x_in w]
        congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
        split_ifs <;> simp_all
      · rw [if_neg h1, if_neg h0, add_zero, Finset.card_eq_zero, filter_eq_empty_iff]
        intro x _; split_ifs <;> omega
  simp only [this]
  rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul, sum_ite,
    sum_const_zero, add_zero, sum_const, smul_eq_mul]
  rfl

lemma R_zero (n j : ℕ) : R n j 0 = if j = 0 then 1 else 0 := by
  unfold R
  have h : ∀ w : Fin 0 → Fin n, repeats w = 0 := fun w => by simp [repeats]
  split_ifs with hj
  · subst hj; simp [h]
  · rw [Finset.card_eq_zero, filter_eq_empty_iff]; intro w _; rw [h]; exact Ne.symm hj

lemma R0_eq (n : ℕ) : ∀ k, R n 0 k = n.descFactorial k
  | 0 => by rw [R_zero]; simp
  | k + 1 => by rw [R0_succ, R0_eq n k, Nat.descFactorial_succ]; ring

lemma R1_eq (n : ℕ) : ∀ k, R n 1 (k + 1) = (k + 1).choose 2 * n.descFactorial k
  | 0 => by rw [R1_succ, R_zero, R_zero]; simp
  | k + 1 => by
    rw [R1_succ, R1_eq n k, R0_eq, Nat.descFactorial_succ n k, show n + 1 - (k + 1) = n - k by omega,
      Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    ring

lemma count_eq (n : ℕ) : count n = ∑ k ∈ range (n + 2), R n 1 k := by
  have hset : {s : Σ k : ℕ, Fin k → Fin n | repeats s.2 = 1} =
      ↑((range (n + 2)).sigma fun k => univ.filter fun w : Fin k → Fin n => repeats w = 1) := by
    ext ⟨k, w⟩
    simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio, coe_filter,
      mem_univ, true_and]
    constructor
    · intro h
      refine ⟨?_, h⟩
      have h' : repeats w = 1 := h
      have := card_image_add w
      have : #(univ.image w) ≤ n := by
        calc #(univ.image w) ≤ #(univ : Finset (Fin n)) := card_le_univ _
        _ = n := by simp
      omega
    · exact fun h => h.2
  rw [OMA.S_oeis_a281912_c2.count, hset, Set.ncard_coe_finset, Finset.card_sigma]
  rfl

theorem count_eq_a (n : ℕ) : (count n : ℚ) = a n := by
  rw [count_eq, kB, sum_range_succ', R_zero, if_neg (by omega), add_zero, mul_sum]
  push_cast
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [R1_eq]
  have h := Nat.factorial_mul_descFactorial hkn
  have hpos : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  have hq : (n.descFactorial k : ℚ) = (n.factorial : ℚ) / ((n - k).factorial : ℚ) := by
    rw [eq_div_iff hpos, mul_comm]; exact_mod_cast h
  push_cast
  rw [hq]
  ring

theorem parent_part : (∀ n : ℕ, 1 ≤ n → a n = 2 * A 1 n / ((n : ℚ) + 1)) ∧
    (∀ n : ℕ, 2 ≤ n → a n = (n : ℚ) * (a (n - 1) + e n - e (n - 1))) := by
  constructor
  · intro n _
    simp only [OMA.P_oeis_a281912_c2.kB, OMA.S_oeis_a281912_c2.A, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm 1 n, add_comm 1 j, Nat.stirlingSecond_succ_self_left, Nat.factorial_succ n]
    simp [Nat.factorial]
    field_simp
  · rintro (_ | k) hn
    · omega
    simpa using OMA.P_oeis_a281912_c2.part2 k

end OMA.P_oeis_a281912_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a281912_c2.main :=
  ⟨OMA.P_oeis_a281912_c2.count_eq_a, OMA.P_oeis_a281912_c2.parent_part⟩
