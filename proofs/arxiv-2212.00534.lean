import OMAStatements.S_arxiv_2212_00534
import Mathlib

namespace OMA.W233
open Finset OMA.S_arxiv_2212_00534

def B : ℕ → ℤ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | m+1, d => B m (d-1) + B m (d+1)

lemma B_neg : ∀ (m : ℕ) (d : ℤ), d < -(m:ℤ) → B m d = 0 := by
  intro m
  induction m with
  | zero => intro d h; simp [B]; omega
  | succ m ih => intro d h; simp only [B]; rw [ih, ih] <;> push_cast at h <;> omega

lemma B_symm : ∀ (m : ℕ) (d : ℤ), B m (-d) = B m d := by
  intro m
  induction m with
  | zero => intro d; simp [B]
  | succ m ih =>
    intro d; simp only [B]
    rw [show -d - 1 = -(d+1) by ring, show -d + 1 = -(d-1) by ring, ih, ih, add_comm]

lemma B_choose : ∀ m j : ℕ, B m (2 * (j:ℤ) - m) = m.choose j := by
  intro m
  induction m with
  | zero => intro j; cases j <;> simp [B]; omega
  | succ m ih =>
    intro j
    simp only [B]
    cases j with
    | zero =>
      rw [B_neg _ _ (by push_cast; omega), zero_add, Nat.choose_zero_right]
      have h1 := ih 0
      rw [Nat.choose_zero_right] at h1
      convert h1 using 2; push_cast; ring
    | succ j =>
      rw [Nat.choose_succ_succ, ← ih j, ← ih (j+1)]
      congr 1 <;> congr 1 <;> push_cast <;> ring

def D (x : ℤ) (c : ℕ) : ℤ :=
  if 1 ≤ x then x + c - 1 + (if c % 2 = 0 then 1 else 0) else c - x + (if c % 2 = 1 then 1 else 0)

def crossX {m : ℕ} (x : ℤ) (s : Fin m → Bool) : ℕ :=
  ((range m).filter fun t =>
    (x + walkPos s t = 0 ∧ x + walkPos s (t + 1) = 1) ∨
      (x + walkPos s t = 1 ∧ x + walkPos s (t + 1) = 0)).card

def N (m : ℕ) (x : ℤ) (c : ℕ) : ℕ :=
  (univ.filter fun s : Fin m → Bool => x + walkPos s m = 0 ∧ c ≤ crossX x s).card

lemma wp_zero {m : ℕ} (s : Fin m → Bool) : walkPos s 0 = 0 := by
  simp [walkPos]

lemma wp_cons {m : ℕ} (b : Bool) (s : Fin m → Bool) (t : ℕ) :
    walkPos (Fin.cons b s : Fin (m+1) → Bool) (t+1) = (if b then 1 else -1) + walkPos s t := by
  unfold walkPos
  rw [Fin.sum_univ_succ]
  simp

lemma cross_cons {m : ℕ} (x : ℤ) (b : Bool) (s : Fin m → Bool) :
    crossX x (Fin.cons b s : Fin (m+1) → Bool) =
      (if (b = true ∧ x = 0) ∨ (b = false ∧ x = 1) then 1 else 0) +
        crossX (x + if b then 1 else -1) s := by
  unfold crossX
  rw [card_filter, card_filter, sum_range_succ', add_comm]
  congr 1
  · simp only [wp_zero, wp_cons, zero_add]
    cases b <;> simp <;> split_ifs <;> omega
  · apply sum_congr rfl
    intro t _
    simp only [wp_cons]
    congr 1
    apply propext
    constructor <;> intro h <;> omega

lemma N_succ (m : ℕ) (x : ℤ) (c : ℕ) :
    N (m+1) x c = N m (x+1) (if x = 0 then c - 1 else c) + N m (x-1) (if x = 1 then c - 1 else c) := by
  unfold N
  rw [card_filter, card_filter, card_filter]
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  dsimp only [Fin.consEquiv, Equiv.coe_fn_mk]
  simp only [wp_cons, cross_cons, if_true, Bool.false_eq_true, if_false, ← sub_eq_add_neg]
  congr 1
  · apply sum_congr rfl; intro s _
    congr 1; apply propext
    split_ifs <;> simp_all <;> omega
  · apply sum_congr rfl; intro s _
    congr 1; apply propext
    split_ifs <;> simp_all <;> omega

lemma N_eq : ∀ (m : ℕ) (x : ℤ) (c : ℕ), N m x c = B m (D x c) := by
  intro m
  induction m with
  | zero =>
    intro x c
    unfold N crossX
    simp only [B, D]
    rw [card_eq_sum_ones, sum_filter]
    simp [wp_zero]
    split_ifs <;> omega
  | succ m ih =>
    intro x c
    rw [N_succ, ih, ih]
    simp only [B]
    by_cases hx : x = 0
    · subst hx
      rcases Nat.eq_zero_or_pos c with hc | hc
      · subst hc; simp [D]; rw [show (-1 : ℤ) = -(1) by rfl, B_symm]
      · congr 1 <;> congr 1 <;> simp only [D] <;> split_ifs <;> omega
    · by_cases hx1 : x = 1
      · subst hx1
        rw [add_comm]; congr 1 <;> congr 1 <;> simp only [D] <;> split_ifs <;> omega
      · by_cases hx2 : 2 ≤ x
        · rw [add_comm]; congr 1 <;> congr 1 <;> simp only [D] <;> split_ifs <;> omega
        · congr 1 <;> congr 1 <;> simp only [D] <;> split_ifs <;> omega

end OMA.W233

namespace OMA.W233
open Finset

lemma upper (n : ℕ) : ∀ k, (2*n).choose (n+k) ≤ 2^k * (2*n-k).choose n
  | 0 => by simp
  | k+1 => by
    rcases le_or_gt n k with h | h
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    · have ih := upper n k
      have e1 := Nat.choose_succ_right_eq (2*n) (n+k)
      have e2 := Nat.choose_mul_succ_eq (2*n-k-1) n
      have hM : 2*n-k-1+1 = 2*n-k := by omega
      rw [hM, show 2*n-k-n = n-k by omega] at e2
      rw [show 2*n-(k+1) = 2*n-k-1 by omega, show n + (k+1) = n+k+1 by ring]
      refine Nat.le_of_mul_le_mul_right (c := n+k+1) ?_ (by omega)
      rw [e1, show 2*n-(n+k) = n-k by omega]
      have h4 : 2*n-k ≤ 2*(n+k+1) := by omega
      calc (2*n).choose (n+k) * (n-k) ≤ 2^k*(2*n-k).choose n*(n-k) := Nat.mul_le_mul_right _ ih
        _ = 2^k * (2*n-k-1).choose n * (2*n-k) := by rw [mul_assoc, ← e2]; ring
        _ ≤ 2^k * (2*n-k-1).choose n * (2*(n+k+1)) := Nat.mul_le_mul_left _ h4
        _ = 2^(k+1) * (2*n-k-1).choose n * (n+k+1) := by ring

lemma unimod (N j : ℕ) (hj : N ≤ 2*j) : ∀ t, N.choose (j+t) ≤ N.choose j
  | 0 => le_refl _
  | t+1 => by
    refine le_trans ?_ (unimod N j hj t)
    have e := Nat.choose_succ_right_eq N (j+t)
    refine Nat.le_of_mul_le_mul_right (c := j+t+1) ?_ (by omega)
    rw [show j + (t+1) = j+t+1 by ring, e]
    exact Nat.mul_le_mul_left _ (by omega)

lemma halfsum (k : ℕ) : 4^k ≤ 2 * ∑ j ∈ range (k+1), (2*k).choose (k+j) := by
  have htot : ∑ i ∈ range (2*k+1), (2*k).choose i = 2^(2*k) := Nat.sum_range_choose (2*k)
  rw [show 2*k+1 = k + (k+1) by ring, Finset.sum_range_add] at htot
  have hlow : ∑ i ∈ range k, (2*k).choose i ≤ ∑ j ∈ range (k+1), (2*k).choose (k+j) := by
    rw [← Finset.sum_range_reflect, Finset.sum_range_succ']
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Nat.choose_symm (by omega)]
    apply le_of_eq; congr 1; omega
  rw [show (4:ℕ)^k = 2^(2*k) by rw [pow_mul]; norm_num]
  omega

lemma lower (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    2^(2*k-1) * (2*n-2*k).choose n ≤ (2*n).choose (n+k) := by
  rcases lt_or_ge n (2*k) with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have hv := Nat.add_choose_eq (2*k) (2*n-2*k) (n+k)
    rw [show 2*k + (2*n-2*k) = 2*n by omega,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
    rw [hv, show (n+k).succ = k + (n+1) by omega, Finset.sum_range_add]
    refine le_trans ?_ (Nat.le_add_left _ _)
    have hsub : range (k+1) ⊆ range (n+1) := Finset.range_subset_range.mpr (by omega)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    have hterm : ∀ j ∈ range (k+1), (2*k).choose (k+j) * (2*n-2*k).choose n ≤
        (2*k).choose (k+j) * (2*n-2*k).choose (n+k-(k+j)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      apply Nat.mul_le_mul_left
      have := unimod (2*n-2*k) (n-j) (by omega) j
      rw [show n-j+j = n by omega] at this
      rw [show n+k-(k+j) = n-j by omega]
      exact this
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [← Finset.sum_mul]
    apply Nat.mul_le_mul_right
    have := halfsum k
    obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
    rw [show 2*(k'+1)-1 = 2*k'+1 by omega]
    rw [show (4:ℕ)^(k'+1) = 2 * 2^(2*k'+1) by rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring] at this
    omega

end OMA.W233

namespace OMA.W233
open Finset OMA.S_arxiv_2212_00534

lemma count (n c : ℕ) :
    (univ.filter fun s : Fin (2*n) → Bool => walkPos s (2*n) = 0 ∧ c ≤ crossings s).card =
      B (2*n) (D 0 c) := by
  rw [← N_eq]
  unfold N crossX crossings
  simp only [zero_add]

lemma condProb_eq (n k : ℕ) :
    condProb n k = ((2*n).choose (n+k) : ℚ) / ((2*n).choose n : ℚ) := by
  unfold condProb
  have h0 : (univ.filter fun s : Fin (2*n) → Bool => walkPos s (2*n) = 0) =
      (univ.filter fun s : Fin (2*n) → Bool => walkPos s (2*n) = 0 ∧ 0 ≤ crossings s) := by
    ext s; simp
  rw [h0, count, count]
  have d1 : D 0 (2*k) = 2*((n+k : ℕ):ℤ) - ((2*n : ℕ):ℤ) := by
    simp only [D]; split_ifs <;> push_cast <;> omega
  have d0 : D 0 0 = 2*((n : ℕ):ℤ) - ((2*n : ℕ):ℤ) := by
    unfold D; simp
  rw [d1, d0, B_choose, B_choose]

end OMA.W233

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_00534.main := by
  intro n k hn hk
  rw [OMA.W233.condProb_eq]
  have hpos : (0:ℚ) < ((2*n).choose n : ℚ) := by exact_mod_cast Nat.choose_pos (by omega)
  constructor
  · rw [div_le_div_iff_of_pos_right hpos]
    exact_mod_cast OMA.W233.lower n k hn hk
  · rw [div_le_div_iff_of_pos_right hpos]
    exact_mod_cast OMA.W233.upper n k
