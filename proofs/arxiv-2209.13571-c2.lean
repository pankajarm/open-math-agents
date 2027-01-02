import OMAStatements.S_arxiv_2209_13571_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2209_13571_c2 Finset

namespace StarBound

variable {q : ℕ}

private lemma grows (hq : 5 ≤ q) {i j : ℕ} (h : i < j) :
    4 * q^i < q^j := by
  have hp : 0 < q := by omega
  have ht := Nat.mul_lt_mul_of_pos_right (show 4 < q by omega) (pow_pos hp i)
  have hu : q^(i+1) ≤ q^j := Nat.pow_le_pow_right hp h
  rw [pow_succ, Nat.mul_comm] at hu
  exact lt_of_lt_of_le ht hu

private lemma pairstep (hq : 5 ≤ q) (a b c e : ℕ)
    (h : q^a + q^b = q^c + q^e) :
    a = c ∧ b = e ∨ a = e ∧ b = c := by
  have hm : ∀ i j : ℕ, i = j ∨ 4*q^i < q^j ∨ 4*q^j < q^i := by
    intro i j
    rcases lt_trichotomy i j with hij | hij | hij
    · exact Or.inr (Or.inl (grows hq hij))
    · exact Or.inl hij
    · exact Or.inr (Or.inr (grows hq hij))
  have hac := hm a c
  have hae := hm a e
  have hbc := hm b c
  have hbe := hm b e
  grind

private lemma oneThree (hq : 5 ≤ q) (a b c e : ℕ) :
    q^a ≠ q^b + q^c + q^e := by
  intro h
  have hp : 0 < q := by omega
  have hb := pow_pos hp b
  have hc := pow_pos hp c
  have he := pow_pos hp e
  have hf : ∀ i : ℕ, q^i < q^a → 4*q^i < q^a := by
    intro i hi
    apply grows hq
    by_contra! hh
    exact (not_lt_of_ge (Nat.pow_le_pow_right hp hh)) hi
  have h1 := hf b (by omega)
  have h2 := hf c (by omega)
  have h3 := hf e (by omega)
  omega

private lemma pairHit (hq : 5 ≤ q) (a b c e : ℕ) :
    hit (q^a + q^b) (q^c + q^e) =
      (if a = c ∧ b = e ∨ a = e ∧ b = c then 1 else 0) := by
  unfold hit
  have hh : q^a + q^b = q^c + q^e ↔ a = c ∧ b = e ∨ a = e ∧ b = c := by
    refine ⟨pairstep hq a b c e, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Nat.add_comm _ _
  simp only [hh]

set_option maxHeartbeats 700000 in
private lemma contribution (hq : 5 ≤ q) (a b c e : ℕ) (d : ℕ → ℝ) :
    d a * d b * d c * d e * cosine4 (q^a) (q^b) (q^c) (q^e) =
    (if e = c then if b = a then (d a)^2 * (d c)^2 / 4 else 0 else 0) +
    (if e = b then if c = a then (d a)^2 * (d b)^2 / 4 else 0 else 0) +
    (if e = a then if c = b then (d a)^2 * (d b)^2 / 4 else 0 else 0) -
    (if e = a then if c = a then if b = a then 3/8 * d a ^ 4 else 0 else 0 else 0) := by
  have hp : 0 < q := by omega
  have h0 : q^a+q^b+q^c+q^e ≠ 0 := by have := pow_pos hp a; omega
  simp only [cosine4, pairHit hq]
  simp only [hit, h0, oneThree hq, if_false]
  grind

private lemma fourthSum (hq : 5 ≤ q) (ℓ : ℕ) (d : ℕ → ℝ) :
    fourth q ℓ d =
      3 * ((∑ a ∈ range (ℓ+1), d a ^ 2)/2)^2 - 3/8 * (∑ a ∈ range (ℓ+1), d a ^ 4) := by
  let s := range (ℓ+1)
  let S := ∑ a ∈ s, d a ^ 2
  have hr : fourth q ℓ d =
      ∑ a ∈ s, (3/4 * (d a)^2 * S - 3/8 * d a^4) := by
    unfold fourth
    refine sum_congr rfl ?_
    intro a ha
    change a ∈ s at ha
    have inner (b : ℕ) (hb : b ∈ s) :
        (∑ c ∈ s, ∑ e ∈ s, d a*d b*d c*d e * cosine4 (q^a) (q^b) (q^c) (q^e)) =
        (if b = a then d a ^ 2 * S/4 else 0) +
        (d a)^2 * (d b)^2/2 - (if b = a then 3/8*d a^4 else 0) := by
      have fixed (c : ℕ) (hc : c ∈ s) :
          (∑ e ∈ s, d a*d b*d c*d e * cosine4 (q^a) (q^b) (q^c) (q^e)) =
          (if b = a then d a ^ 2 * d c ^ 2 / 4 else 0) +
          (if c = a then d a ^ 2 * d b ^ 2 / 4 else 0) +
          (if c = b then d a ^ 2 * d b ^ 2 / 4 else 0) -
          (if c = a then if b = a then 3/8*d a ^ 4 else 0 else 0) := by
        simp only [contribution hq, sum_add_distrib, sum_sub_distrib,
          sum_ite_eq', if_pos ha, if_pos hb, if_pos hc]
      rw [sum_congr rfl fixed]
      simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', if_pos ha, if_pos hb]
      by_cases h : b = a
      · simp only [if_pos h, div_eq_mul_inv, ← sum_mul, ← mul_sum, S]
        ring
      · simp [h]
        ring
    rw [sum_congr (show range (ℓ+1) = s from rfl) inner]
    simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', if_pos ha,
      div_eq_mul_inv, ← sum_mul, ← mul_sum, S]
    ring
  rw [hr, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
  unfold S s
  ring

end StarBound

open StarBound

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571_c2.main := by
  intro q ℓ J δ hq hδ hJ
  let d := weight q ℓ J
  have hp : 0 < q := by omega
  have hs : second q ℓ d = (∑ a ∈ range (ℓ+1), d a ^ 2)/2 := by
    unfold second
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl ?_
    intro a ha
    rw [sum_eq_single_of_mem a ha]
    · have hn : q^a + q^a ≠ 0 := by have := pow_pos hp a; omega
      simp only [hit, if_neg hn, if_true]
      ring
    · intro b _ hba
      have hn : q^a + q^b ≠ 0 := by have := pow_pos hp a; omega
      have hne : q^a ≠ q^b := (pow_right_strictMono₀ (show 1 < q by omega)).injective.ne hba.symm
      simp only [hit, if_neg hn, if_neg hne]
      ring
  have hf := fourthSum hq ℓ d
  rw [← hs] at hf
  refine ⟨hs, ?_, hf, ?_⟩
  · have hl : (∑ _a ∈ range (ℓ+1), δ^2) ≤ (∑ a ∈ range (ℓ+1), d a ^ 2) := by
      apply sum_le_sum
      intro a _
      have h : δ ≤ d a := by
        dsimp [d, weight]
        linarith [hJ (ℓ-a) (Nat.sub_le _ _)]
      exact pow_le_pow_left₀ hδ h _
    simp at hl
    rw [hs]
    exact div_le_div_of_nonneg_right hl (by norm_num)
  · rw [hf]
    have hn : 0 ≤ ∑ a ∈ range (ℓ+1), d a ^ 4 :=
      sum_nonneg fun a _ => by nlinarith [sq_nonneg ((d a)^2)]
    exact sub_le_self _ (mul_nonneg (by norm_num) hn)
