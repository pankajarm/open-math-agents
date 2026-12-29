import OMAStatements.S_oeis_a210377_c2
import Mathlib

/-!
Proof outline. The matrices are 4-tuples (tup), so a(n) is the number cnt n (n + 5) of
4-tuples in {0..n}^4 with sum n + 5, written as a nested sum of indicators g0 (a_cnt).
Let g1, g2 be the numbers of 1- and 2-tuples of natural numbers with a given sum, and g3, g4
twice and six times the numbers of 3- and 4-tuples; all vanish at negative arguments, and each
has the previous one as its difference (d1 to d4). Summing over a window of n + 1 consecutive
arguments therefore telescopes (hs), and four such summations give the inclusion-exclusion
formula (L1 to L4)
  6 cnt n u = g4 u - 4 g4 (u - (n+1)) + 6 g4 (u - 2(n+1)) - 4 g4 (u - 3(n+1)) + g4 (u - 4(n+1)).
At u = n + 5 with n > 3 only the first two terms are nonzero, which is the closed form
(closed); the small values come from the same formula. The recurrence for n > 7 is the
vanishing fourth difference of a cubic, and the g.f. identity is checked coefficient by
coefficient, the first 8 from the values and the others from the recurrence.
-/

namespace OMA.P_oeis_a210377_c2
open OMA.S_oeis_a210377_c2 PowerSeries

/-- Indicator of 0, and the numbers of 1, 2, 3, 4-tuples of natural numbers with sum t, the last
two multiplied by 2 and 6; all are 0 for negative t. -/
def g0 (t : ℤ) : ℤ := if t = 0 then 1 else 0
def g1 (t : ℤ) : ℤ := if 0 ≤ t then 1 else 0
def g2 (t : ℤ) : ℤ := if 0 ≤ t then t + 1 else 0
def g3 (t : ℤ) : ℤ := if 0 ≤ t then (t + 1) * (t + 2) else 0
def g4 (t : ℤ) : ℤ := if 0 ≤ t then (t + 1) * (t + 2) * (t + 3) else 0

lemma d1 (v : ℤ) : g1 v - g1 (v - 1) = 1 * g0 v := by
  unfold g1 g0
  rcases lt_trichotomy v 0 with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · subst h; norm_num
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; ring

lemma d2 (v : ℤ) : g2 v - g2 (v - 1) = 1 * g1 v := by
  unfold g2 g1
  rcases lt_trichotomy v 0 with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · subst h; norm_num
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]; ring

lemma d3 (v : ℤ) : g3 v - g3 (v - 1) = 2 * g2 v := by
  unfold g3 g2
  rcases lt_trichotomy v 0 with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · subst h; norm_num
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]; ring

lemma d4 (v : ℤ) : g4 v - g4 (v - 1) = 3 * g3 v := by
  unfold g4 g3
  rcases lt_trichotomy v 0 with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  · subst h; norm_num
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]; ring

/-- Summing g over a window of m + 1 consecutive arguments, when G has difference c * g. -/
lemma hs (g G : ℤ → ℤ) (c : ℤ) (d : ∀ v, G v - G (v - 1) = c * g v) (m : ℕ) (u : ℤ) :
    c * ∑ x ∈ Finset.range (m + 1), g (u - x) = G u - G (u - m - 1) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    have := d u
    simp only [Nat.cast_zero, sub_zero]
    linarith
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have := d (u - (m + 1 : ℕ))
    push_cast at this ⊢
    rw [show u - (↑m + 1) - 1 = u - ↑m - 1 - 1 by ring] at this
    rw [show u - (↑m + 1) = u - ↑m - 1 by ring] at this ⊢
    linarith

/-- The number of 4-tuples in {0..n}^4 with sum s, as a nested sum of indicators. -/
def cnt (n : ℕ) (s : ℤ) : ℤ :=
  ∑ w ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1), ∑ y ∈ Finset.range (n + 1),
    ∑ z ∈ Finset.range (n + 1), g0 (s - w - x - y - z)

lemma L1 (n : ℕ) (u : ℤ) :
    ∑ z ∈ Finset.range (n + 1), g0 (u - z) = g1 u - g1 (u - n - 1) := by
  have := hs g0 g1 1 d1 n u
  linarith

lemma L2 (n : ℕ) (u : ℤ) :
    ∑ y ∈ Finset.range (n + 1), ∑ z ∈ Finset.range (n + 1), g0 (u - y - z) =
      g2 u - 2 * g2 (u - n - 1) + g2 (u - 2 * (n + 1)) := by
  simp only [L1]
  rw [Finset.sum_sub_distrib]
  have h1 := hs g1 g2 1 d2 n u
  have h2 := hs g1 g2 1 d2 n (u - n - 1)
  have e : ∀ y : ℕ, u - (y : ℤ) - n - 1 = u - n - 1 - y := fun y => by ring
  simp only [e]
  rw [show u - 2 * ((n : ℤ) + 1) = u - n - 1 - n - 1 by ring]
  linarith

lemma L3 (n : ℕ) (u : ℤ) :
    2 * ∑ x ∈ Finset.range (n + 1), ∑ y ∈ Finset.range (n + 1), ∑ z ∈ Finset.range (n + 1),
      g0 (u - x - y - z) =
      g3 u - 3 * g3 (u - (n + 1)) + 3 * g3 (u - 2 * (n + 1)) - g3 (u - 3 * (n + 1)) := by
  simp only [L2]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 := hs g2 g3 2 d3 n u
  have h2 := hs g2 g3 2 d3 n (u - (n + 1))
  have h3 := hs g2 g3 2 d3 n (u - 2 * (n + 1))
  have e1 : ∀ x : ℕ, u - (x : ℤ) - n - 1 = u - (n + 1) - x := fun x => by ring
  have e2 : ∀ x : ℕ, u - (x : ℤ) - 2 * (n + 1) = u - 2 * (n + 1) - x := fun x => by ring
  simp only [e1, e2]
  rw [show u - 3 * ((n : ℤ) + 1) = u - 2 * (n + 1) - n - 1 by ring]
  rw [show u - (↑n + 1) - ↑n - 1 = u - 2 * ((n : ℤ) + 1) by ring] at h2
  rw [show u - ↑n - 1 = u - ((n : ℤ) + 1) by ring] at h1
  linarith

lemma L4 (n : ℕ) (u : ℤ) :
    6 * cnt n u = g4 u - 4 * g4 (u - (n + 1)) + 6 * g4 (u - 2 * (n + 1)) -
      4 * g4 (u - 3 * (n + 1)) + g4 (u - 4 * (n + 1)) := by
  unfold cnt
  have h1 := hs g3 g4 3 d4 n u
  have h2 := hs g3 g4 3 d4 n (u - (n + 1))
  have h3 := hs g3 g4 3 d4 n (u - 2 * (n + 1))
  have h4 := hs g3 g4 3 d4 n (u - 3 * (n + 1))
  have key : ∀ w : ℕ, 2 * ∑ x ∈ Finset.range (n + 1), ∑ y ∈ Finset.range (n + 1),
      ∑ z ∈ Finset.range (n + 1), g0 (u - w - x - y - z) =
      g3 (u - w) - 3 * g3 (u - (n + 1) - w) + 3 * g3 (u - 2 * (n + 1) - w) -
        g3 (u - 3 * (n + 1) - w) := by
    intro w
    rw [L3 n (u - w)]
    ring_nf
  have key2 : 2 * ∑ w ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (n + 1),
      ∑ y ∈ Finset.range (n + 1), ∑ z ∈ Finset.range (n + 1), g0 (u - w - x - y - z) =
      ∑ w ∈ Finset.range (n + 1), (g3 (u - w) - 3 * g3 (u - (n + 1) - w) +
        3 * g3 (u - 2 * (n + 1) - w) - g3 (u - 3 * (n + 1) - w)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => key w
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at key2
  rw [show u - (↑n + 1) - ↑n - 1 = u - 2 * ((n : ℤ) + 1) by ring] at h2
  rw [show u - ↑n - 1 = u - ((n : ℤ) + 1) by ring] at h1
  rw [show u - 2 * (↑n + 1) - ↑n - 1 = u - 3 * ((n : ℤ) + 1) by ring] at h3
  rw [show u - 3 * (↑n + 1) - ↑n - 1 = u - 4 * ((n : ℤ) + 1) by ring] at h4
  linarith

/-- The matrices as 4-tuples. -/
def tup (α : Type) : Matrix (Fin 2) (Fin 2) α ≃ (α × α) × (α × α) where
  toFun M := ((M 0 0, M 0 1), (M 1 0, M 1 1))
  invFun p := !![p.1.1, p.1.2; p.2.1, p.2.2]
  left_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv p := rfl

lemma a_cnt (n : ℕ) : (a n : ℤ) = cnt n (n + 5) := by
  unfold a cnt
  rw [Finset.card_filter]
  push_cast
  simp only [← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp (tup (Fin (n + 1))).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  have e : (∑ i, ∑ j, (((tup (Fin (n + 1))).symm ((w, x), (y, z))) i j : ℕ)) =
      (w : ℕ) + x + (y + z) := by
    simp only [Fin.sum_univ_two]
    rfl
  rw [e]
  unfold g0
  by_cases h : (w : ℕ) + x + (y + z) = n + 5
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

lemma closed : ∀ n : ℕ, 3 < n → 6 * (a n : ℤ) = -504 + 146 * n + 21 * n ^ 2 + n ^ 3 := by
  intro n hn
  rw [a_cnt, L4]
  unfold g4
  rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  ring

lemma v0 : (a 0 : ℤ) = 0 := by
  have h := L4 0 ((0 : ℕ) + 5)
  rw [← a_cnt] at h
  generalize (a 0 : ℤ) = A at h ⊢
  unfold g4 at h
  norm_num at h
  omega
lemma v1 : (a 1 : ℤ) = 0 := by
  have h := L4 1 ((1 : ℕ) + 5)
  rw [← a_cnt] at h
  generalize (a 1 : ℤ) = A at h ⊢
  unfold g4 at h
  norm_num at h
  omega
lemma v2 : (a 2 : ℤ) = 4 := by
  have h := L4 2 ((2 : ℕ) + 5)
  rw [← a_cnt] at h
  generalize (a 2 : ℤ) = A at h ⊢
  unfold g4 at h
  norm_num at h
  omega
lemma v3 : (a 3 : ℤ) = 31 := by
  have h := L4 3 ((3 : ℕ) + 5)
  rw [← a_cnt] at h
  generalize (a 3 : ℤ) = A at h ⊢
  unfold g4 at h
  norm_num at h
  omega
lemma v4 : (a 4 : ℤ) = 80 := by
  have h := closed 4 (by norm_num)
  generalize (a 4 : ℤ) = A at h ⊢
  norm_num at h
  omega
lemma v5 : (a 5 : ℤ) = 146 := by
  have h := closed 5 (by norm_num)
  generalize (a 5 : ℤ) = A at h ⊢
  norm_num at h
  omega
lemma v6 : (a 6 : ℤ) = 224 := by
  have h := closed 6 (by norm_num)
  generalize (a 6 : ℤ) = A at h ⊢
  norm_num at h
  omega
lemma v7 : (a 7 : ℤ) = 315 := by
  have h := closed 7 (by norm_num)
  generalize (a 7 : ℤ) = A at h ⊢
  norm_num at h
  omega

lemma recF : ∀ n : ℕ, 7 < n →
    (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have e1 : m + 8 - 1 = m + 7 := by omega
  have e2 : m + 8 - 2 = m + 6 := by omega
  have e3 : m + 8 - 3 = m + 5 := by omega
  have e4 : m + 8 - 4 = m + 4 := by omega
  rw [e1, e2, e3, e4]
  have h0 := closed (m + 8) (by omega)
  have h1 := closed (m + 7) (by omega)
  have h2 := closed (m + 6) (by omega)
  have h3 := closed (m + 5) (by omega)
  have h4 := closed (m + 4) (by omega)
  push_cast at h0 h1 h2 h3 h4
  have key : 6 * (a (m + 8) : ℤ) = 6 * (4 * a (m + 7) - 6 * a (m + 6) + 4 * a (m + 5) -
      a (m + 4)) := by
    linear_combination h0 - 4 * h1 + 6 * h2 - 4 * h3 + h4
  linarith

theorem main' :
    mk (fun n => (a n : ℤ)) * (1 - X) ^ 4 = (X ^ 2 * (4 + 15 * X - 20 * X ^ 2 - 4 * X ^ 3 + 6 * X ^ 5) : PowerSeries ℤ) ∧
    (∀ n : ℕ, 3 < n → 6 * (a n : ℤ) = -504 + 146 * n + 21 * n ^ 2 + n ^ 3) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)) := by
  refine ⟨?_, closed, recF⟩
  have hD : ((1 - X) ^ 4 : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (4 : ℤ) * X ^ 1 + C (6 : ℤ) * X ^ 2 - C (4 : ℤ) * X ^ 3 + C (1 : ℤ) * X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (X ^ 2 * (4 + 15 * X - 20 * X ^ 2 - 4 * X ^ 3 + 6 * X ^ 5) : PowerSeries ℤ)
      = C (4 : ℤ) * X ^ 2 + C (15 : ℤ) * X ^ 3 - C (20 : ℤ) * X ^ 4 - C (4 : ℤ) * X ^ 5 + C (6 : ℤ) * X ^ 7 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = (a n : ℤ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℤ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 0 := (hz 0).trans v0
  have w1 : z 1 = 0 := (hz 1).trans v1
  have w2 : z 2 = 4 := (hz 2).trans v2
  have w3 : z 3 = 31 := (hz 3).trans v3
  have w4 : z 4 = 80 := (hz 4).trans v4
  have w5 : z 5 = 146 := (hz 5).trans v5
  have w6 : z 6 = 224 := (hz 6).trans v6
  have w7 : z 7 = 315 := (hz 7).trans v7
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7] <;> norm_num
  · have hr := recF n (by omega)
    rw [← hz n, ← hz (n - 1), ← hz (n - 2), ← hz (n - 3), ← hz (n - 4)] at hr
    have i1 : 1 ≤ n := by omega
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have i4 : 4 ≤ n := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    have j7 : n - 7 ≠ 0 := by omega
    simp [i1, i2, i3, i4, j2, j3, j4, j5, j7]
    linarith

end OMA.P_oeis_a210377_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a210377_c2.main :=
  OMA.P_oeis_a210377_c2.main'
