import OMAStatements.S_mo_367997_c2
import Mathlib

namespace MO367997C2

open Filter Topology OMA.S_mo_367997_c2

lemma pc_le (n : ℕ) : Nat.primeCounting n ≤ n - 1 := by
  have hs : Nat.primesLE n ⊆ Finset.Icc 2 n := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    simp only [Finset.mem_Icc]
    exact ⟨hp.2.two_le, hp.1⟩
  have := Finset.card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting] at this
  simp at this
  omega

lemma pc_le4 (n : ℕ) (hn : 4 ≤ n) : Nat.primeCounting n ≤ n - 2 := by
  have hs : Nat.primesLE n ⊆ (Finset.Icc 2 n).erase 4 := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    simp only [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨?_, hp.2.two_le, hp.1⟩
    rintro rfl
    exact absurd hp.2 (by decide)
  have := Finset.card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting, Finset.card_erase_of_mem (by simp; omega)] at this
  simp at this
  omega

lemma pc_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ Nat.primeCounting n := by
  rw [Nat.one_le_iff_ne_zero, Ne, Nat.primeCounting_eq_zero_iff]; omega

lemma pc_two (n : ℕ) (hn : 3 ≤ n) : 2 ≤ Nat.primeCounting n := by
  have h3 : Nat.primeCounting 3 = 2 := by decide
  have := Nat.monotone_primeCounting hn
  omega

lemma a_le (i n : ℕ) (h : n ≤ max i 1) : a i n = 1 := by
  rw [a, dif_pos h]

lemma a_gt (i n : ℕ) (h : ¬ n ≤ max i 1) :
    a i n = a i (Nat.primeCounting n) + a i (n - Nat.primeCounting n) := by
  rw [a, dif_neg h]

lemma sum23 (n : ℕ) (hn : 2 ≤ n) : a 2 n + a 3 n = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h3 : n ≤ 3
    · interval_cases n
      · rw [a_le 2 2 (by norm_num), a_le 3 2 (by norm_num)]
      · have hp : Nat.primeCounting 3 = 2 := by decide
        rw [a_gt 2 3 (by norm_num), hp, a_le 2 2 (by norm_num), a_le 2 1 (by norm_num),
          a_le 3 3 (by norm_num)]
    · have h1 := pc_le4 n (by omega)
      have h2 := pc_two n (by omega)
      rw [a_gt 2 n (by omega), a_gt 3 n (by omega)]
      have e1 := ih (Nat.primeCounting n) (by omega) h2
      have e2 := ih (n - Nat.primeCounting n) (by omega) (by omega)
      omega

lemma bounds (i n : ℕ) (hi : 1 ≤ i) (hn : 1 ≤ n) : n ≤ i * a i n ∧ a i n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ max i 1
    · rw [a_le i n h]
      constructor
      · have : max i 1 = i := max_eq_left hi
        rw [this] at h; omega
      · exact hn
    · rw [a_gt i n h]
      have h1 := pc_le n
      have h2 := pc_pos n (by omega)
      obtain ⟨b1, c1⟩ := ih (Nat.primeCounting n) (by omega) h2
      obtain ⟨b2, c2⟩ := ih (n - Nat.primeCounting n) (by omega) (by omega)
      constructor
      · rw [Nat.mul_add]; omega
      · omega

lemma ratio (n : ℕ) (hn : 2 ≤ n) : (a 3 n : ℝ) / n = 1 - (a 2 n : ℝ) / n := by
  have h := sum23 n hn
  have hpos : (n : ℝ) ≠ 0 := by positivity
  have : (a 3 n : ℝ) = n - a 2 n := by
    have : ((a 2 n + a 3 n : ℕ) : ℝ) = n := by rw [h]
    push_cast at this; linarith
  rw [this]; field_simp

end MO367997C2

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_367997_c2.main := by
  refine ⟨MO367997C2.sum23, ?_, MO367997C2.bounds⟩
  intro L
  have hev : (fun n : ℕ => 1 - (OMA.S_mo_367997_c2.a 2 n : ℝ) / n) =ᶠ[atTop]
      (fun n : ℕ => (OMA.S_mo_367997_c2.a 3 n : ℝ) / n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (MO367997C2.ratio n hn).symm
  constructor
  · intro h
    exact ((h.const_sub 1)).congr' hev
  · intro h
    have h2 := (h.congr' hev.symm).const_sub 1
    simp only [sub_sub_cancel] at h2
    refine h2.congr ?_
    intro n; ring
