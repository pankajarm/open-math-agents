import OMAStatements.S_oeis_a048651_c2
import Mathlib

/-! Part (i): the proof now on upstream main (PR #385491 by @Ixionnyu, shortening the first proof
of PR #48643 by @nnkostov), with the namespaces renamed. Part (ii), Granvik's limit for the
compositions of A177510, is proved in the namespace A048651C2Aux below. -/


namespace OMA.P_oeis_a048651_c2

open Filter Topology

private def P (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((2 : ℝ) ^ (j + 1) - 1)

private noncomputable def F (z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ n / P n

private lemma P_zero : P 0 = 1 := by simp [P]

private lemma P_succ (n : ℕ) : P (n + 1) = P n * ((2 : ℝ) ^ (n + 1) - 1) :=
  Finset.prod_range_succ _ n

private lemma P_pos (n : ℕ) : 0 < P n :=
  Finset.prod_pos fun j _ => by
    have : (1 : ℝ) < 2 ^ (j + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero j)
    linarith

private lemma two_pow_le_P_succ (n : ℕ) : (2 : ℝ) ^ n ≤ P (n + 1) := by
  induction n with
  | zero => rw [P_succ, P_zero]; norm_num
  | succ n ih =>
    rw [P_succ, pow_succ]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul ih (by linarith) (by norm_num) (P_pos _).le

private lemma summable_F {z : ℝ} (hz : |z| ≤ 1) : Summable (fun n : ℕ => z ^ n / P n) := by
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_norm_bounded summable_geometric_two (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (P_pos _), div_pow, one_pow]
  exact div_le_div₀ (by norm_num) (pow_le_one₀ (abs_nonneg _) hz)
    (by positivity) (two_pow_le_P_succ n)

private lemma F_eq {z : ℝ} (hz : |z| ≤ 1) : F z = (1 + z / 2) * F (z / 2) := by
  have hz2 : |z / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
  have hsub : F z - F (z / 2) = (z / 2) * F (z / 2) := by
    rw [F, F, ← (summable_F hz).tsum_sub (summable_F hz2),
      ((summable_F hz).sub (summable_F hz2)).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, sub_self, zero_add]
    congr 1; ext n
    have h2 : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := by
      have : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
      linarith
    have hnum : z ^ (n + 1) - (z / 2) ^ (n + 1) = (z / 2) ^ (n + 1) * ((2 : ℝ) ^ (n + 1) - 1) := by
      rw [mul_sub, mul_one, ← mul_pow, div_mul_cancel₀ _ two_ne_zero]
    rw [P_succ, ← sub_div, hnum, mul_div_mul_right _ _ h2, pow_succ', mul_div_assoc]
  linarith

private lemma F_iter (N : ℕ) :
    F (-1) = (∏ k ∈ Finset.range N, (1 - (1 : ℝ) / 2 ^ (k + 1))) * F (-(1 / 2 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hle : |(-(1 / 2 : ℝ) ^ N)| ≤ 1 := by
      rw [abs_neg, abs_pow, abs_of_nonneg (by norm_num)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [ih, F_eq hle, Finset.prod_range_succ, mul_assoc]
    congr 2
    · rw [pow_succ, one_div, one_div, inv_pow, mul_inv]; ring
    · congr 1; ring

private lemma tendsto_F_zero : Tendsto (fun N : ℕ => F (-(1 / 2 : ℝ) ^ N)) atTop (𝓝 1) := by
  have hz : Tendsto (fun N : ℕ => -(1/2:ℝ)^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).neg
  have h0 : F 0 = 1 := by rw [F, (summable_F (z:=0) (by norm_num)).tsum_eq_zero_add]; simp [P_zero]
  nth_rw 2 [← h0]
  apply tendsto_tsum_of_dominated_convergence (summable_F (z:=1) (by norm_num))
  · exact fun n => (hz.pow n).div_const _
  · refine Eventually.of_forall fun N n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (P_pos _), one_pow, abs_neg, abs_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by norm_num))) (P_pos _).le

private lemma P_odd (m : ℕ) :
    P (2 * m + 1) = ∏ i ∈ Finset.Icc 1 m, (((4 : ℝ) ^ i - 1) * (2 * (4 : ℝ) ^ i - 1)) := by
  induction m with
  | zero => rw [show 2 * 0 + 1 = 1 by rfl, P_succ, P_zero]; norm_num
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
      Finset.prod_insert (by simp), ← ih, show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      P_succ, P_succ]
    have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m + 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, h4, pow_succ]
    ring

private lemma main_proof :
    ∏' (k : ℕ), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) =
      2 * ∑' (k : ℕ), ((4 : ℝ) ^ (k + 1) - 1) /
        (∏ i ∈ Finset.Icc 1 (k + 1), (((4 : ℝ) ^ i - 1) * (2 * (4 : ℝ) ^ i - 1))) := by
  have hm : Multipliable (fun k : ℕ => 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
    refine (Real.multipliable_one_add_of_summable
      (summable_geometric_two.mul_left (-1 / 2 : ℝ))).congr fun k => ?_
    rw [pow_succ, one_div, one_div, inv_pow, mul_inv]; ring
  have hprod : ∏' (k : ℕ), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) = F (-1) := by
    have h1 := hm.hasProd.tendsto_prod_nat.mul tendsto_F_zero
    rw [mul_one] at h1
    have h2 : Tendsto (fun N => (∏ k ∈ Finset.range N, (1 - (1 : ℝ) / 2 ^ (k + 1))) *
        F (-(1 / 2 : ℝ) ^ N)) atTop (𝓝 (F (-1))) := by
      simp_rw [← F_iter]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  rw [hprod]
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ n / P n) := summable_F (by norm_num)
  have hs1 : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / P (n + 1)) :=
    hs.comp_injective (add_left_injective 1)
  have hs2 : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 2) / P (n + 2)) :=
    hs.comp_injective (add_left_injective 2)
  have hshift : F (-1) = ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) / P (n + 2) := by
    rw [F, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    have h01 : (-1 : ℝ) ^ 0 / P 0 + (-1 : ℝ) ^ 1 / P 1 = 0 := by
      rw [P_succ, P_zero]; norm_num
    linarith
  let g : ℕ → ℝ := fun n => (-1 : ℝ) ^ (n + 2) / P (n + 2)
  have he : Summable (fun k : ℕ => g (2 * k)) := hs2.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun k : ℕ => g (2 * k + 1)) := hs2.comp_injective (fun _ _ h => by omega)
  rw [hshift, ← tsum_even_add_odd (f := g) he ho, ← he.tsum_add ho, ← tsum_mul_left]
  congr 1; ext k
  dsimp only [g]
  rw [← P_odd (k + 1), show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega,
    show 2 * k + 1 + 2 = 2 * k + 2 + 1 by omega, P_succ (2 * k + 2)]
  have hev : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
  have hod : (-1 : ℝ) ^ (2 * k + 2 + 1) = -1 := by rw [pow_succ, hev]; norm_num
  have h4 : (2 : ℝ) ^ (2 * k + 2 + 1) = 2 * (4 : ℝ) ^ (k + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega,
      pow_succ, mul_comm]
  have h2 : 2 * (4 : ℝ) ^ (k + 1) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ 4 ^ (k + 1) := one_le_pow₀ (by norm_num)
    linarith
  rw [hev, hod, h4, ← mul_div_mul_right 1 _ h2, ← add_div, ← mul_div_assoc]
  congr 1; ring

end OMA.P_oeis_a048651_c2

namespace A048651C2Aux

open Finset

/-- All lists of positive integers with sum `s`. -/
def comps : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | s + 1 => Finset.univ.biUnion fun q : Fin (s + 1) =>
      (comps (s - q)).image (List.cons ((q : ℕ) + 1))
decreasing_by omega

lemma comps_succ (s : ℕ) : comps (s + 1) = Finset.univ.biUnion fun q : Fin (s + 1) =>
      (comps (s - q)).image (List.cons ((q : ℕ) + 1)) := by
  rw [comps]

lemma mem_comps (s : ℕ) (l : List ℕ) : l ∈ comps s ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = s := by
  induction s using Nat.strong_induction_on generalizing l with
  | _ s ih =>
    cases s with
    | zero =>
      simp only [comps, Finset.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h1, h2⟩
        cases l with
        | nil => rfl
        | cons x l =>
          have := h1 x (by simp)
          simp at h2; omega
    | succ s =>
      rw [comps_succ]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨q, l', hl', rfl⟩
        rw [ih _ (by omega)] at hl'
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact hl'.1 x hx
        · simp only [List.sum_cons, hl'.2]; omega
      · rintro ⟨h1, h2⟩
        cases l with
        | nil => simp at h2
        | cons x l =>
          have hx := h1 x (by simp)
          simp only [List.sum_cons] at h2
          refine ⟨⟨x - 1, by omega⟩, l, ?_, ?_⟩
          · rw [ih _ (by omega)]
            refine ⟨fun y hy => h1 y (by simp [hy]), ?_⟩
            simp only
            omega
          · simp only [List.cons.injEq, and_true]; omega

/-- Counting lemma: filtering the compositions of `s+1` by the first part. -/
lemma card_filter_comps_succ (s : ℕ) (P : List ℕ → Prop) [DecidablePred P] :
    ((comps (s + 1)).filter P).card =
      ∑ q ∈ Finset.range (s + 1), ((comps (s - q)).filter (fun l => P ((q + 1) :: l))).card := by
  rw [comps_succ, Finset.filter_biUnion, Finset.card_biUnion]
  · rw [← Fin.sum_univ_eq_sum_range (fun q => ((comps (s - q)).filter
      (fun l => P ((q + 1) :: l))).card)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.filter_image, Finset.card_image_of_injective _ (List.cons_injective)]
  · intro q _ r _ hqr
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
    obtain ⟨⟨a, _, rfl⟩, _⟩ := h1
    obtain ⟨⟨b, _, hb⟩, _⟩ := h2
    simp only [List.cons.injEq] at hb
    exact hqr (Fin.ext (by omega))

/-- The number of compositions of `s`. -/
def C (s : ℕ) : ℕ := (comps s).card

lemma C_zero : C 0 = 1 := by simp [C, comps]

lemma C_succ (s : ℕ) : C (s + 1) = 2 ^ s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    have key : ∀ t, C (t + 1) = ∑ q ∈ Finset.range (t + 1), C (t - q) := by
      intro t
      have := card_filter_comps_succ t (fun _ => True)
      simpa [C] using this
    cases s with
    | zero => rw [key]; simp [C_zero]
    | succ s =>
      rw [key, Finset.sum_range_succ', Nat.sub_zero, ih s (by omega)]
      have : ∑ q ∈ Finset.range (s + 1), C (s + 1 - (q + 1)) = 2 ^ s := by
        rw [← ih s (by omega), key]
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1; omega
      rw [this, pow_succ]; ring


/-- Compositions of `s` whose `i`-th part (from 0) is at most `i + 1 + j`. -/
def Tc (s j : ℕ) : ℕ :=
  ((comps s).filter (fun l => ∀ i (h : i < l.length), l[i] ≤ i + 1 + j)).card

lemma Tc_le (s j : ℕ) : Tc s j ≤ C s := Finset.card_filter_le _ _

lemma le_of_mem_comps {s : ℕ} {l : List ℕ} (hl : l ∈ comps s) {x : ℕ} (hx : x ∈ l) : x ≤ s := by
  rw [mem_comps] at hl
  rw [← hl.2]
  exact List.le_sum_of_mem hx

lemma Tc_full {s j : ℕ} (h : s ≤ j + 1) : Tc s j = C s := by
  unfold Tc C
  congr 1
  rw [Finset.filter_true_of_mem]
  intro l hl i hi
  have := le_of_mem_comps hl (List.getElem_mem hi)
  omega

lemma Tc_succ (s j : ℕ) : Tc (s + 1) j =
    ∑ q ∈ Finset.range (s + 1), if q ≤ j then Tc (s - q) (j + 1) else 0 := by
  unfold Tc
  rw [card_filter_comps_succ]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq
  · congr 1
    apply Finset.filter_congr
    intro l _
    constructor
    · intro h i hi
      have := h (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      omega
    · intro h i hi
      cases i with
      | zero => simp; omega
      | succ i =>
        simp only [List.getElem_cons_succ]
        have := h i (by simp at hi; omega)
        omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ h
    have := h 0 (by simp)
    simp at this
    omega

lemma Tc_split (j r : ℕ) : Tc (j + 1 + r + 1) j =
    ∑ q ∈ Finset.range (j + 1), Tc (j - q + r + 1) (j + 1) := by
  rw [Tc_succ, show j + 1 + r + 1 = (j + 1) + (r + 1) by omega, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range (r + 1),
      (if j + 1 + x ≤ j then Tc (j + 1 + r - (j + 1 + x)) (j + 1) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (by omega)]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  rw [if_pos (by omega)]
  congr 1
  omega

lemma geom_two (j r : ℕ) : ∑ q ∈ Finset.range (j + 1), (2 : ℝ) ^ (j - q + r) =
    2 ^ (j + 1 + r) * (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
  have h1 : ∑ q ∈ Finset.range (j + 1), (2 : ℝ) ^ (j - q + r) =
      2 ^ r * ∑ q ∈ Finset.range (j + 1), (2 : ℝ) ^ (j + 1 - 1 - q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← pow_add]; congr 1; omega
  rw [h1, Finset.sum_range_reflect (fun t => (2 : ℝ) ^ t) (j + 1), geom_sum_eq (by norm_num)]
  rw [one_div_pow, pow_add]
  have : (2 : ℝ) ^ (j + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma T_upper (s j : ℕ) : (Tc (s + 1) j : ℝ) ≤ 2 ^ s := by
  have := Tc_le (s + 1) j
  rw [C_succ] at this
  exact_mod_cast this


lemma Tc_split_real (j r : ℕ) : (Tc (j + 1 + r + 1) j : ℝ) =
    ∑ q ∈ Finset.range (j + 1), (Tc (j - q + r + 1) (j + 1) : ℝ) := by
  rw [Tc_split]; push_cast; rfl

lemma T_lower (s j : ℕ) : 2 ^ s * (1 - (1 / 2 : ℝ) ^ j) ≤ Tc (s + 1) j := by
  induction s using Nat.strong_induction_on generalizing j with
  | _ s ih =>
    by_cases hs : s ≤ j
    · rw [Tc_full (by omega), C_succ]
      push_cast
      have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      have : (0 : ℝ) < 2 ^ s := by positivity
      nlinarith
    · obtain ⟨r, rfl⟩ : ∃ r, s = j + 1 + r := ⟨s - (j + 1), by omega⟩
      rw [Tc_split_real]
      have hb : ∀ q ∈ Finset.range (j + 1),
          (2 : ℝ) ^ (j - q + r) * (1 - (1 / 2 : ℝ) ^ (j + 1)) ≤ Tc (j - q + r + 1) (j + 1) :=
        fun q hq => ih _ (by simp at hq; omega) _
      have hsum := Finset.sum_le_sum hb
      rw [← Finset.sum_mul, geom_two] at hsum
      refine le_trans ?_ hsum
      have he : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
      rw [he]
      have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      have : (0 : ℝ) < 2 ^ (j + 1 + r) := by positivity
      nlinarith [mul_nonneg this.le (sq_nonneg ((1 / 2 : ℝ) ^ j))]

/-- Partial products `∏_{k<N} (1 - 2^{-(j+1+k)})`. -/
noncomputable def Q (j N : ℕ) : ℝ := ∏ k ∈ Finset.range N, (1 - (1 / 2 : ℝ) ^ (j + 1 + k))

lemma Q_succ (j N : ℕ) : Q j (N + 1) = Q (j + 1) N * (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
  unfold Q
  rw [Finset.prod_range_succ']
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 2; omega

lemma Q_nonneg (j N : ℕ) : 0 ≤ Q j N := by
  unfold Q
  refine Finset.prod_nonneg fun k _ => ?_
  have : (1 / 2 : ℝ) ^ (j + 1 + k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma T_nested (N : ℕ) : ∀ j s : ℕ, N * (j + N) ≤ s →
    Q j N * (1 - (1 / 2 : ℝ) ^ (j + N)) * 2 ^ s ≤ Tc (s + 1) j ∧
      (Tc (s + 1) j : ℝ) ≤ Q j N * 2 ^ s := by
  induction N with
  | zero =>
    intro j s _
    simp only [Q, Finset.range_zero, Finset.prod_empty, one_mul, add_zero]
    exact ⟨by linarith [T_lower s j], T_upper s j⟩
  | succ N ih =>
    intro j s hs
    have hexp : (N + 1) * (j + (N + 1)) = N * (j + 1 + N) + (j + 1) + N := by ring
    obtain ⟨r, rfl⟩ : ∃ r, s = j + 1 + r := ⟨s - (j + 1), by omega⟩
    have hr : N * (j + 1 + N) ≤ r := by omega
    rw [Tc_split_real]
    have hb : ∀ q ∈ Finset.range (j + 1),
        Q (j + 1) N * (1 - (1 / 2 : ℝ) ^ (j + 1 + N)) * 2 ^ (j - q + r) ≤
          Tc (j - q + r + 1) (j + 1) ∧
        (Tc (j - q + r + 1) (j + 1) : ℝ) ≤ Q (j + 1) N * 2 ^ (j - q + r) :=
      fun q _ => ih (j + 1) (j - q + r) (by omega)
    have hlo := Finset.sum_le_sum fun q hq => (hb q hq).1
    have hhi := Finset.sum_le_sum fun q hq => (hb q hq).2
    rw [← Finset.mul_sum, geom_two] at hlo hhi
    rw [Q_succ, show j + (N + 1) = j + 1 + N by omega]
    constructor
    · refine le_trans (le_of_eq ?_) hlo; ring
    · refine le_trans hhi (le_of_eq ?_); ring


/-- Compositions of `s` with all parts at least 2. -/
def F (s : ℕ) : ℕ := ((comps s).filter (fun l => ∀ x ∈ l, 2 ≤ x)).card

lemma F_le (s : ℕ) : (F s : ℝ) ≤ (7 / 4 : ℝ) ^ s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    cases s with
    | zero =>
      have : F 0 ≤ 1 := by unfold F; simp only [comps]; exact Finset.card_filter_le _ _
      simp only [pow_zero]; exact_mod_cast this
    | succ s =>
      have h1 : F (s + 1) ≤ ∑ q ∈ Finset.range s, F (s - (q + 1)) := by
        unfold F
        rw [card_filter_comps_succ, Finset.sum_range_succ']
        rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun l _ h => by
          have := h 1 (by simp)
          omega), add_zero]
        refine Finset.sum_le_sum fun q _ => Finset.card_le_card ?_
        intro l hl
        simp only [Finset.mem_filter] at hl ⊢
        exact ⟨hl.1, fun x hx => hl.2 x (by simp [hx])⟩
      have h2 : (F (s + 1) : ℝ) ≤ ∑ q ∈ Finset.range s, (7 / 4 : ℝ) ^ (s - 1 - q) := by
        have := (Nat.cast_le (α := ℝ)).mpr h1
        push_cast at this
        refine le_trans this (Finset.sum_le_sum fun q hq => ?_)
        rw [show s - (q + 1) = s - 1 - q by omega]
        exact ih _ (by simp at hq; omega)
      rw [Finset.sum_range_reflect (fun t => (7 / 4 : ℝ) ^ t) s, geom_sum_eq (by norm_num)] at h2
      refine le_trans h2 ?_
      rw [pow_succ]
      have : (0 : ℝ) < (7 / 4) ^ s := by positivity
      rw [div_le_iff₀ (by norm_num)]
      nlinarith

/-- The site's condition on a composition `(p0, p1, ...)`: `p0 ≤ pi` and `pi - p0 ≤ i`. -/
def siteP (l : List ℕ) : Prop :=
  ∀ (i : ℕ) (h : i < l.length), l.headI ≤ l[i] ∧ l[i] - l.headI ≤ i

instance : DecidablePred siteP := fun l => by unfold siteP; infer_instance

lemma siteP_bounds (s : ℕ) :
    Tc (s + 1) 1 ≤ ((comps (s + 2)).filter siteP).card ∧
      ((comps (s + 2)).filter siteP).card ≤ Tc (s + 1) 1 + F (s + 2) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (comps (s + 2)).filter siteP) (fun l => l.headI = 1)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hone : ((comps (s + 2)).filter (fun l => siteP l ∧ l.headI = 1)).card = Tc (s + 1) 1 := by
    rw [card_filter_comps_succ, Finset.sum_eq_single 0]
    · unfold Tc
      congr 1
      apply Finset.filter_congr
      intro l hl
      rw [mem_comps] at hl
      simp only [siteP, List.headI_cons, Nat.zero_add, and_true, List.length_cons]
      constructor
      · intro h i hi
        have := (h (i + 1) (by omega)).2
        simp only [List.getElem_cons_succ] at this
        omega
      · intro h i hi
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.getElem_cons_succ]
          have := h i (by omega)
          have := hl.1 _ (List.getElem_mem (l := l) (n := i) (by omega))
          omega
    · intro q _ hq
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro l _ h
      simp at h
      omega
    · intro h; simp at h
  have htwo : ((comps (s + 2)).filter (fun l => siteP l ∧ ¬ l.headI = 1)).card ≤ F (s + 2) := by
    unfold F
    refine Finset.card_le_card fun l hl => ?_
    simp only [Finset.mem_filter] at hl ⊢
    obtain ⟨hl, hs, hh⟩ := hl
    refine ⟨hl, fun x hx => ?_⟩
    rw [mem_comps] at hl
    cases l with
    | nil => simp at hx
    | cons a l =>
      have ha := hl.1 a (by simp)
      simp only [List.headI_cons] at hh
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have := (hs i hi).1
      simp only [List.headI_cons] at this
      omega
  omega


open Filter Topology

/-- The site's count, as Nat.card on Mathlib compositions, equals the list count. -/
lemma natCard_eq (n : ℕ) :
    Nat.card {c : Composition n // ∀ (i : ℕ) (h : i < c.blocks.length),
      c.blocks.headI ≤ c.blocks[i] ∧ c.blocks[i] - c.blocks.headI ≤ i} =
      ((comps n).filter siteP).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact {
    toFun := fun c => ⟨c.1.blocks, by
      rw [Finset.mem_filter, mem_comps]
      exact ⟨⟨fun x hx => c.1.blocks_pos hx, c.1.blocks_sum⟩, c.2⟩⟩
    invFun := fun l => ⟨⟨l.1, fun {x} hx => by
        have := l.2; rw [Finset.mem_filter, mem_comps] at this
        exact this.1.1 x hx, by
        have := l.2; rw [Finset.mem_filter, mem_comps] at this
        exact this.1.2⟩, by
        have := l.2; rw [Finset.mem_filter] at this
        exact this.2⟩
    left_inv := fun c => rfl
    right_inv := fun l => rfl }

lemma P_succ_eq (N : ℕ) : ∏ k ∈ Finset.range (N + 1), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) =
    Q 1 N / 2 := by
  rw [Finset.prod_range_succ', Q]
  have : ∀ k ∈ Finset.range N, (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1 + 1)) =
      (1 - (1 / 2 : ℝ) ^ (1 + 1 + k)) := fun k _ => by
    rw [one_div_pow]; congr 3; ring
  rw [Finset.prod_congr rfl this]
  norm_num
  ring

lemma tendsto_T (hm : Multipliable (fun k : ℕ => 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1))) :
    Tendsto (fun s : ℕ => (Tc (s + 1) 1 : ℝ) / 2 ^ (s + 1)) atTop
      (𝓝 (∏' (k : ℕ), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)))) := by
  set c := ∏' (k : ℕ), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1))
  have hP := hm.hasProd.tendsto_prod_nat
  have hg : Tendsto (fun M : ℕ => (1 / 2 : ℝ) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have e1 := (Metric.tendsto_atTop.mp hP) (ε / 2) (by linarith)
  have e2 := (Metric.tendsto_atTop.mp hg) (ε / 2) (by linarith)
  obtain ⟨M1, hM1⟩ := e1
  obtain ⟨M2, hM2⟩ := e2
  set N := M1 + M2
  refine ⟨N * (1 + N), fun s hs => ?_⟩
  obtain ⟨hlo, hhi⟩ := T_nested N 1 s hs
  have h1 := hM1 (N + 1) (by omega)
  have h2 := hM2 (N + 1) (by omega)
  rw [P_succ_eq] at h1
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
  have hQ0 := Q_nonneg 1 N
  have hQ1 : Q 1 N ≤ 1 := by
    unfold Q
    refine Finset.prod_le_one (fun k _ => ?_) (fun k _ => ?_)
    · have : (1 / 2 : ℝ) ^ (1 + 1 + k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + 1 + k) := by positivity
      linarith
  have hpos : (0 : ℝ) < 2 ^ (s + 1) := by positivity
  have hx1 : (Tc (s + 1) 1 : ℝ) / 2 ^ (s + 1) ≤ Q 1 N / 2 := by
    rw [div_le_iff₀ hpos, pow_succ]; nlinarith
  have hx2 : Q 1 N / 2 * (1 - (1 / 2 : ℝ) ^ (1 + N)) ≤ (Tc (s + 1) 1 : ℝ) / 2 ^ (s + 1) := by
    rw [le_div_iff₀ hpos, pow_succ]; nlinarith
  rw [Real.dist_eq] at h1 ⊢
  rw [show 1 + N = N + 1 by omega] at hx2
  have : Q 1 N / 2 * (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
    nlinarith
  rw [abs_lt] at h1 ⊢
  constructor <;> nlinarith

theorem limit_part (hm : Multipliable (fun k : ℕ => 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1))) :
    Tendsto (fun n : ℕ => (Nat.card {c : Composition n // ∀ (i : ℕ) (h : i < c.blocks.length),
      c.blocks.headI ≤ c.blocks[i] ∧ c.blocks[i] - c.blocks.headI ≤ i} : ℝ) / (2 : ℝ) ^ (n - 1))
      atTop (𝓝 (∏' (k : ℕ), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)))) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  simp only [natCard_eq, show ∀ s : ℕ, s + 2 - 1 = s + 1 from fun s => by omega]
  have hT := tendsto_T hm
  have hE : Tendsto (fun s : ℕ => (F (s + 2) : ℝ) / 2 ^ (s + 1)) atTop (𝓝 0) := by
    have hg : Tendsto (fun s : ℕ => (49 / 32 : ℝ) * (7 / 8 : ℝ) ^ s) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (7 / 8 : ℝ) < 1)).const_mul (49 / 32 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun s => by positivity) (fun s => ?_)
    have h := F_le (s + 2)
    rw [div_le_iff₀ (by positivity)]
    calc (F (s + 2) : ℝ) ≤ (7 / 4) ^ (s + 2) := h
      _ = 49 / 32 * (7 / 8) ^ s * 2 ^ (s + 1) := by
        rw [show (7 / 4 : ℝ) = 7 / 8 * 2 by norm_num, mul_pow, pow_succ, pow_succ,
          pow_succ (2 : ℝ)]
        ring
  have hup := hT.add hE
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hT hup (fun s => ?_) (fun s => ?_)
  · have := (siteP_bounds s).1
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr this) (by positivity)
  · have := (siteP_bounds s).2
    rw [← add_div]
    have h' := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at h'
    exact div_le_div_of_nonneg_right h' (by positivity)

end A048651C2Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a048651_c2.main := by
  have hm : Multipliable (fun k : ℕ => 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
    refine (Real.multipliable_one_add_of_summable
      (summable_geometric_two.mul_left (-1 / 2 : ℝ))).congr fun k => ?_
    rw [pow_succ, one_div, one_div, inv_pow, mul_inv]; ring
  exact ⟨OMA.P_oeis_a048651_c2.main_proof, A048651C2Aux.limit_part hm⟩
