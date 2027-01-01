import OMAStatements.S_arxiv_2109_07985_c2
import Mathlib

namespace W27Car
open OMA.S_arxiv_2109_07985_c2

/-- The coefficients, by the two-step recursion. -/
def e (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => 0
  | 1 => 1
  | (u + 2) => adj n * e n (u + 1) - e n u

private lemma adj_sum {n : ℕ} (G : ℤ → ℤ) (h0 : G 0 = 0) (h1 : G (n + 1) = 0) (i : Fin n) :
    ∑ k : Fin n, adj n i k * G (k + 1) = G i + G (i + 2) := by
  have e1 : ∀ k : Fin n, adj n i k * G (k + 1) =
      (if (k : ℕ) + 1 = i then G i else 0) + (if (i : ℕ) + 1 = k then G (i + 2) else 0) := by
    intro k
    simp only [adj, Matrix.of_apply]
    by_cases a : (k : ℕ) + 1 = i
    · rw [if_pos (Or.inr a), if_pos a, if_neg (by omega), one_mul, add_zero]; congr 1; omega
    · by_cases b : (i : ℕ) + 1 = k
      · rw [if_pos (Or.inl b), if_neg a, if_pos b, one_mul, zero_add]; congr 1; omega
      · rw [if_neg (by omega), if_neg a, if_neg b]; simp
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : (i : ℕ) = 0
    · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega), hi]; exact h0.symm
    · rw [Finset.sum_eq_single (⟨i - 1, by omega⟩ : Fin n)]
      · rw [if_pos]; simp; omega
      · intro k _ hk
        exact if_neg fun h => hk (Fin.ext (by simp; omega))
      · simp
  · by_cases hi : (i : ℕ) + 1 = n
    · rw [Finset.sum_eq_zero fun k _ => if_neg (by omega), show (i : ℤ) + 2 = n + 1 by omega]; exact h1.symm
    · rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin n)]
      · simp
      · intro k _ hk
        exact if_neg fun h => hk (Fin.ext (by simp; omega))
      · simp

/-- The explicit values for `u ≤ n + 1`. -/
def F (n : ℕ) (b : ℤ) (u : ℕ) (a : ℤ) : ℤ :=
  if (a - b).natAbs < u ∧ (u : ℤ) < a + b ∧ (u : ℤ) < 2 * (n + 1) - a - b ∧ (u + a + b) % 2 = 1 then 1 else 0

private lemma F_rec (n : ℕ) (a b : ℤ) (u : ℕ) (ha : 1 ≤ a) (ha' : a ≤ n) (_hb : 1 ≤ b) (hb' : b ≤ n) (hu : u + 2 ≤ n + 1) :
    F n b (u + 2) a = F n b (u + 1) (a - 1) + F n b (u + 1) (a + 1) - F n b u a := by
  unfold F
  push_cast
  split_ifs <;> omega

private lemma e_eq {n : ℕ} (i j : Fin n) : ∀ u, u ≤ n + 1 → e n u i j = F n (j + 1) u (i + 1) := by
  intro u
  induction u using Nat.strong_induction_on generalizing i with
  | _ u ih =>
  intro hu
  match u with
  | 0 => simp [e, F]
  | 1 =>
    simp only [e, F, Matrix.one_apply]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos]; refine ⟨by simp, ?_, ?_, ?_⟩ <;> omega
    · have : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
      rw [if_neg h, if_neg]; push_cast; omega
  | (u + 2) =>
    rw [e, Matrix.sub_apply, Matrix.mul_apply, ih u (by omega) i (by omega),
      Finset.sum_congr rfl fun k _ => by rw [ih (u + 1) (by omega) k (by omega)],
      adj_sum (F n (j + 1) (u + 1)), F_rec n _ _ u (by omega) (by omega) (by omega) (by omega) hu]
    · rw [show (i : ℤ) + 1 - 1 = i by ring, show (i : ℤ) + 1 + 1 = i + 2 by ring]
    · unfold F; rw [if_neg]; omega
    · unfold F; rw [if_neg]; omega

private lemma e_val {n : ℕ} (u : ℕ) (i j : Fin n) (hu : u ≤ n + 1) : e n u i j =
    if ((i : ℤ) - j).natAbs < u ∧ u ≤ i + j + 2 ∧ u + i + j ≤ 2 * n ∧ (u + i + j) % 2 = 1 then 1 else 0 := by
  rw [e_eq i j u hu]; unfold F
  exact if_congr (by omega) rfl rfl

private lemma e_top (n : ℕ) : e n (n + 1) = 0 := by
  ext i j
  rw [e_val _ i j le_rfl, if_neg, Matrix.zero_apply]; omega

/-- The involution `j ↦ j*` as a matrix. -/
def R (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if i = j.rev then 1 else 0

private lemma mul_R {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) : (A * R n) i j = A i j.rev := by
  simp [Matrix.mul_apply, R]

private lemma e_top' (n : ℕ) : e n (n + 2) = -(1 * R n) := by
  rw [e, e_top, mul_zero, zero_sub]
  congr 1
  ext i j
  rw [mul_R, e_val _ i j (by omega), Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  rw [Fin.ext_iff, Fin.val_rev]; omega

private lemma e_anti (n : ℕ) : ∀ u, e n (u + (n + 1)) = -(e n u * R n)
  | 0 => by rw [zero_add, e_top]; simp [e]
  | 1 => by rw [show 1 + (n + 1) = n + 2 by ring, e_top']; rfl
  | (u + 2) => by
    rw [show u + 2 + (n + 1) = (u + (n + 1)) + 2 by ring, e, show u + (n + 1) + 1 = (u + 1) + (n + 1) by ring,
      e_anti n (u + 1), e_anti n u, e, sub_mul, mul_neg, mul_assoc]
    abel

/-! The power series. -/

private lemma coeffs {n : ℕ} (E : Matrix (Fin n) (Fin n) (PowerSeries ℤ)) (i j : Fin n) :
    (seriesCartan n * E) i j = E i j + PowerSeries.X ^ 2 * E i j
      - PowerSeries.X * ∑ k, PowerSeries.C (adj n i k) * E k j := by
  rw [seriesCartan, sub_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, Matrix.mul_apply]
  simp only [smul_eq_mul, Matrix.map_apply]
  ring

private lemma series_iff {n : ℕ} (E : Matrix (Fin n) (Fin n) (PowerSeries ℤ)) :
    seriesCartan n * E = (PowerSeries.X : PowerSeries ℤ) • 1 ↔
      E = Matrix.of fun i j => PowerSeries.mk fun u => e n u i j := by
  set c : ℕ → Matrix (Fin n) (Fin n) ℤ := fun u => Matrix.of fun i j => PowerSeries.coeff u (E i j) with hc
  have s2 : ∀ u i j, PowerSeries.coeff (u + 2) ((seriesCartan n * E) i j) = (c (u + 2) + c u - adj n * c (u + 1)) i j := by
    intro u i j
    rw [coeffs, map_sub, map_add, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [PowerSeries.coeff_C_mul, hc, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply]
  have s1 : ∀ i j, PowerSeries.coeff 1 ((seriesCartan n * E) i j) = (c 1 - adj n * c 0) i j := by
    intro i j
    rw [coeffs, map_sub, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by norm_num),
      show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul, map_sum]
    simp [hc, Matrix.mul_apply]
  have s0 : ∀ i j, PowerSeries.coeff 0 ((seriesCartan n * E) i j) = c 0 i j := by
    intro i j
    rw [coeffs]; simp [hc]
  have r0 : ∀ u (i j : Fin n), PowerSeries.coeff u (((PowerSeries.X : PowerSeries ℤ) •
      (1 : Matrix (Fin n) (Fin n) (PowerSeries ℤ))) i j) = if u = 1 then (1 : Matrix (Fin n) (Fin n) ℤ) i j else 0 := by
    intro u i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = j
    · simp [h, PowerSeries.coeff_X]
    · simp [h]
  have key : E = (Matrix.of fun i j => PowerSeries.mk fun u => e n u i j) ↔ ∀ u, c u = e n u := by
    constructor
    · intro h u; ext i j; simp only [hc, Matrix.of_apply]; rw [h]; simp
    · intro h; ext i j u
      have := congrFun (congrFun (h u) i) j
      simpa [hc] using this
  rw [key]
  constructor
  · intro h
    have h' : ∀ u i j, PowerSeries.coeff u ((seriesCartan n * E) i j) = if u = 1 then (1 : Matrix (Fin n) (Fin n) ℤ) i j else 0 :=
      fun u i j => by rw [h]; exact r0 u i j
    have c0 : c 0 = 0 := by ext i j; rw [← s0, h']; simp
    have c1 : c 1 = 1 := by
      ext i j
      have := s1 i j
      rw [h', c0, mul_zero, sub_zero, if_pos rfl] at this
      exact this.symm
    have c2 : ∀ u, c (u + 2) = adj n * c (u + 1) - c u := by
      intro u; ext i j
      have := s2 u i j
      rw [h', if_neg (by omega), Matrix.sub_apply, Matrix.add_apply] at this
      rw [Matrix.sub_apply]; linarith
    intro u
    induction u using Nat.strong_induction_on with
    | _ u ih =>
    match u with
    | 0 => exact c0
    | 1 => exact c1
    | (u + 2) => rw [c2, ih (u + 1) (by omega), ih u (by omega)]; rfl
  · intro h
    ext i j u
    rw [r0]
    match u with
    | 0 => rw [s0, h]; simp [e]
    | 1 => rw [s1, h, h]; simp [e]
    | (u + 2) => rw [s2, h, h, h, e, if_neg (by omega)]; simp

/-! The closed formula. -/

section
variable {K : Type} [Field K]

private lemma trunc (n : ℕ) (z : K) : ∀ m : ℕ,
    ((1 + z ^ 2) • (1 : Matrix (Fin n) (Fin n) K) - z • (adj n).map (Int.cast : ℤ → K)) *
      ∑ u ∈ Finset.range (m + 1), z ^ u • (e n u).map (Int.cast : ℤ → K) =
    z • 1 - z ^ (m + 1) • (e n (m + 1)).map (Int.cast : ℤ → K) + z ^ (m + 2) • (e n m).map (Int.cast : ℤ → K)
  | 0 => by
    have h0 : (e n 0).map (Int.cast : ℤ → K) = 0 := by ext i j; simp [e]
    have h1 : (e n 1).map (Int.cast : ℤ → K) = 1 := by ext i j; simp [e, Matrix.one_apply]
    rw [zero_add, Finset.sum_range_one, h0, h1]; simp
  | (m + 1) => by
    have h2 : (e n (m + 2)).map (Int.cast : ℤ → K) =
        (adj n).map (Int.cast : ℤ → K) * (e n (m + 1)).map (Int.cast : ℤ → K) - (e n m).map (Int.cast : ℤ → K) := by
      ext i j; simp [e, Matrix.mul_apply]
    rw [Finset.sum_range_succ, mul_add, trunc n z m, show m + 1 + 1 = m + 2 from rfl, h2, sub_mul, Matrix.smul_mul,
      Matrix.smul_mul, one_mul, Matrix.mul_smul]
    module

private lemma cartan_eq (n : ℕ) {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    deformedCartan q t (cartanA n) 1 = (q * t⁻¹)⁻¹ •
      ((1 + (q * t⁻¹) ^ 2) • (1 : Matrix (Fin n) (Fin n) K) - (q * t⁻¹) • (adj n).map (Int.cast : ℤ → K)) := by
  have hz : q * t⁻¹ ≠ 0 := mul_ne_zero hq (inv_ne_zero ht)
  have hqq : q - q⁻¹ ≠ 0 := by
    intro h
    apply hq2
    field_simp at h
    linear_combination h
  ext i j
  by_cases h : i = j
  · subst h
    have : adj n i i = 0 := by simp [adj]
    simp [deformedCartan, this]; field_simp; ring
  · have e1 : cartanA n i j = -adj n i j := by
      rw [cartanA, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, if_neg h, smul_zero, zero_sub]
    have e2 : qInt q (-adj n i j) = -(adj n i j : K) := by
      simp only [adj, Matrix.of_apply]
      split_ifs
      · simp only [qInt, neg_neg, zpow_neg, zpow_one, Int.cast_one]; rw [div_eq_iff hqq]; ring
      · simp [qInt]
    simp only [deformedCartan, Matrix.of_apply, if_neg h, e1, e2, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul, mul_zero, zero_sub, Matrix.map_apply]
    rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]

private lemma closed (n : ℕ) {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) (hq2 : q ^ 2 ≠ 1) (hz2 : (q * t⁻¹) ^ (2 * (n + 1)) ≠ 1) :
    (deformedCartan q t (cartanA n) 1)⁻¹ = Matrix.of fun i j : Fin n =>
      q * t⁻¹ / (1 - (q * t⁻¹) ^ (2 * (n + 1))) *
        (q⁻¹ * t * ∑ u ∈ Finset.range (n + 2), (e n u i j : K) * (q * t⁻¹) ^ u
          - (q * t⁻¹) ^ (n + 1) * (q⁻¹ * t * ∑ u ∈ Finset.range (n + 2), (e n u i j.rev : K) * (q * t⁻¹) ^ u)) := by
  have hz : q * t⁻¹ ≠ 0 := mul_ne_zero hq (inv_ne_zero ht)
  have hqt : q⁻¹ * t = (q * t⁻¹)⁻¹ := by field_simp
  rw [cartan_eq n hq ht hq2, hqt]
  generalize q * t⁻¹ = z at *
  have hd : 1 - z ^ (2 * (n + 1)) ≠ 0 := sub_ne_zero.2 (Ne.symm hz2)
  have tr := trunc n z (2 * (n + 1))
  have t0 : e n (2 * (n + 1)) = 0 := by rw [two_mul, e_anti, e_top]; simp
  have hRR : R n * R n = 1 := by
    ext i j; rw [mul_R, Matrix.one_apply]; simp [R]
  have t1 : e n (2 * (n + 1) + 1) = 1 := by
    rw [show 2 * (n + 1) + 1 = (1 + (n + 1)) + (n + 1) by ring, e_anti, e_anti, e, one_mul, neg_mul, neg_neg, hRR]
  have c0 : (0 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → K) = 0 := by ext; simp
  have c1 : (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → K) = 1 := by ext i j; simp [Matrix.one_apply]
  rw [t0, t1, c0, c1, smul_zero, add_zero, ← sub_smul] at tr
  have hs : (Matrix.of fun i j : Fin n => z / (1 - z ^ (2 * (n + 1))) *
        (z⁻¹ * ∑ u ∈ Finset.range (n + 2), (e n u i j : K) * z ^ u
          - z ^ (n + 1) * (z⁻¹ * ∑ u ∈ Finset.range (n + 2), (e n u i j.rev : K) * z ^ u))) =
      (1 - z ^ (2 * (n + 1)))⁻¹ • ∑ u ∈ Finset.range (2 * (n + 1) + 1), z ^ u • (e n u).map (Int.cast : ℤ → K) := by
    ext i j
    have a1 : (∑ u ∈ Finset.range (2 * (n + 1) + 1), z ^ u • (e n u).map (Int.cast : ℤ → K)) i j =
        ∑ u ∈ Finset.range (n + 2), (e n u i j : K) * z ^ u - z ^ (n + 1) *
          ∑ u ∈ Finset.range (n + 2), (e n u i j.rev : K) * z ^ u := by
      have b1 : ∑ u ∈ Finset.range (n + 2), (e n u i j : K) * z ^ u =
          ∑ u ∈ Finset.range (n + 1), (e n u i j : K) * z ^ u := by
        rw [Finset.sum_range_succ, e_top, Matrix.zero_apply, Int.cast_zero, zero_mul, add_zero]
      rw [b1, Matrix.sum_apply, show 2 * (n + 1) + 1 = (n + 1) + (n + 2) by ring, Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun u _ => by simp [mul_comm]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [add_comm (n + 1) u, e_anti]
        simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.neg_apply, mul_R, smul_eq_mul, Int.cast_neg]
        ring
    rw [Matrix.smul_apply, a1, Matrix.of_apply, smul_eq_mul]
    field_simp
  rw [hs]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, tr, smul_smul, smul_smul]
  convert one_smul K _
  field_simp
  ring
end
end W27Car

open W27Car OMA.S_arxiv_2109_07985_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07985_c2.main := by
  intro n
  refine ⟨e n, series_iff, fun u i j => ?_, fun u i j hu => e_val u i j hu, fun u i j hu => ?_, ?_⟩
  · rw [e_anti, Matrix.neg_apply, mul_R]
  · rw [e_val _ i j (by omega), e_val _ i j.rev hu]
    refine if_congr ?_ rfl rfl
    rw [Fin.val_rev]; omega
  · intro K _ q t hq ht hq2 hz
    exact closed n hq ht hq2 hz
