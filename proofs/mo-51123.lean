import OMAStatements.S_mo_51123
import Mathlib

namespace OMA.W3019
open OMA.S_mo_51123 Filter Topology Finset

theorem poch_eq (z : ℂ) : ∀ n : ℕ, pochhammer z n = ∏ j ∈ range n, (z + j)
  | 0 => by simp [pochhammer]
  | n + 1 => by rw [pochhammer, poch_eq z n, Finset.prod_range_succ]

theorem gammaSeq_norm (a : ℂ) (n : ℕ) (hn : 0 < n) (ha : ∀ j : ℕ, a + j ≠ 0) :
    ‖Complex.GammaSeq a n‖ * ‖pochhammer a (n + 1)‖ = (n : ℝ) ^ a.re * (Nat.factorial n : ℝ) := by
  have hprod : ∏ j ∈ range (n + 1), (a + j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => ha j
  have hGS : Complex.GammaSeq a n * pochhammer a (n + 1) = (n : ℂ) ^ a * (Nat.factorial n : ℂ) := by
    rw [poch_eq, Complex.GammaSeq, div_mul_cancel₀ _ hprod]
  rw [← norm_mul, hGS, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.norm_natCast]

theorem poch_upper (a : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ‖pochhammer a (n + 1)‖ ≤ C * ((n : ℝ) ^ a.re * (Nat.factorial n : ℝ)) := by
  by_cases ha : ∀ m : ℕ, a ≠ -m
  · have hG := Complex.Gamma_ne_zero ha
    have hGp : 0 < ‖Complex.Gamma a‖ := norm_pos_iff.2 hG
    have ht := (Complex.GammaSeq_tendsto_Gamma a).norm
    have hev : ∀ᶠ n : ℕ in atTop, ‖Complex.Gamma a‖ / 2 < ‖Complex.GammaSeq a n‖ :=
      ht.eventually (lt_mem_nhds (by linarith))
    refine ⟨2 / ‖Complex.Gamma a‖, by positivity, ?_⟩
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    have ha' : ∀ j : ℕ, a + j ≠ 0 := fun j h => ha j (by linear_combination h)
    have hnorm := gammaSeq_norm a n hn0 ha'
    have hGn : 0 < ‖Complex.GammaSeq a n‖ := lt_trans (by positivity) hn
    rw [← hnorm]
    rw [div_mul_eq_mul_div, le_div_iff₀ hGp]
    nlinarith [norm_nonneg (pochhammer a (n + 1))]
  · push Not at ha
    obtain ⟨m, hm⟩ := ha
    refine ⟨0, le_rfl, ?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    have : pochhammer a (n + 1) = 0 := by
      rw [poch_eq]
      exact prod_eq_zero (mem_range.2 (by omega : m < n + 1)) (by rw [hm]; ring)
    simp [this]

theorem poch_lower (b : ℂ) (hb : ∀ n : ℕ, b + n ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * ((n : ℝ) ^ b.re * (Nat.factorial n : ℝ)) ≤ ‖pochhammer b (n + 1)‖ := by
  have ht := (Complex.GammaSeq_tendsto_Gamma b).norm
  have hev : ∀ᶠ n : ℕ in atTop, ‖Complex.GammaSeq b n‖ < ‖Complex.Gamma b‖ + 1 :=
    ht.eventually (gt_mem_nhds (by linarith))
  refine ⟨1 / (‖Complex.Gamma b‖ + 1), by positivity, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
  have hnorm := gammaSeq_norm b n hn0 hb
  rw [← hnorm, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (pochhammer b (n + 1)), norm_nonneg (Complex.GammaSeq b n)]

theorem excess_re {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) :
    (excess a b).re = (∑ j, (b j).re) - ∑ i, (a i).re := by
  simp [excess, Complex.re_sum]

theorem term_bound {p : ℕ} (hp : 1 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (hb : NonPole b) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      ‖hypTerm a b (n + 1)‖ ≤ K * ((n : ℝ) ^ (-(excess a b).re) / ((n : ℝ) + 1)) := by
  choose C hC0 hC using fun i => poch_upper (a i)
  choose c hc0 hc using fun j => poch_lower (b j) (hb j)
  refine ⟨(∏ i, C i) / (∏ j, c j), ?_⟩
  have hA := eventually_all.2 hC
  have hB := eventually_all.2 hc
  filter_upwards [hA, hB, eventually_gt_atTop 0] with n hA hB hn
  have hu : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hF : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  unfold hypTerm
  rw [norm_div, norm_mul, norm_prod, norm_prod, Complex.norm_natCast]
  have num : ∏ i, ‖pochhammer (a i) (n + 1)‖ ≤
      ∏ i, (C i * ((n : ℝ) ^ (a i).re * (Nat.factorial n : ℝ))) :=
    prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => hA i)
  have den : ∏ j, (c j * ((n : ℝ) ^ (b j).re * (Nat.factorial n : ℝ))) ≤
      ∏ j, ‖pochhammer (b j) (n + 1)‖ :=
    prod_le_prod (fun j _ => by have := hc0 j; positivity) (fun j _ => hB j)
  have denpos : 0 < ∏ j, (c j * ((n : ℝ) ^ (b j).re * (Nat.factorial n : ℝ))) :=
    prod_pos (fun j _ => by have := hc0 j; positivity)
  have hfac : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  calc (∏ i, ‖pochhammer (a i) (n + 1)‖) /
        ((∏ j, ‖pochhammer (b j) (n + 1)‖) * (Nat.factorial (n + 1) : ℝ))
      ≤ (∏ i, (C i * ((n : ℝ) ^ (a i).re * (Nat.factorial n : ℝ)))) /
        ((∏ j, (c j * ((n : ℝ) ^ (b j).re * (Nat.factorial n : ℝ)))) *
          (Nat.factorial (n + 1) : ℝ)) := by
        apply div_le_div₀ (prod_nonneg fun i _ => mul_nonneg (hC0 i) (by positivity)) num
          (by positivity) (mul_le_mul_of_nonneg_right den (by positivity))
    _ = (∏ i, C i) / (∏ j, c j) * ((n : ℝ) ^ (-(excess a b).re) / ((n : ℝ) + 1)) := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
          prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
          ← Real.rpow_sum_of_pos hu, ← Real.rpow_sum_of_pos hu, excess_re, neg_sub,
          Real.rpow_sub hu, hfac]
        have hcpos : 0 < ∏ j, c j := prod_pos fun j _ => hc0 j
        have hp' : p = (p - 1) + 1 := by omega
        have hpow : (Nat.factorial n : ℝ) ^ p =
            (Nat.factorial n : ℝ) ^ (p - 1) * (Nat.factorial n : ℝ) := by
          conv_lhs => rw [hp']
          rw [pow_succ]
        rw [hpow]
        have h1 : (0 : ℝ) < (n : ℝ) ^ (∑ j, (b j).re) := Real.rpow_pos_of_pos hu _
        field_simp

theorem summable_term {p : ℕ} (hp : 1 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    (hb : NonPole b) (hs : 0 < (excess a b).re) : Summable (hypTerm a b) := by
  obtain ⟨K, hK⟩ := term_bound hp a b hb
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ => |K| * (n : ℝ) ^ (-(excess a b).re - 1))
    ((Real.summable_nat_rpow.2 (by linarith)).mul_left _) ?_
  filter_upwards [hK, eventually_gt_atTop 0] with n hn hn0
  have hu : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine hn.trans ?_
  have h1 : (n : ℝ) ^ (-(excess a b).re) / ((n : ℝ) + 1) ≤ (n : ℝ) ^ (-(excess a b).re - 1) := by
    rw [Real.rpow_sub_one hu.ne']
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hu.le _) hu (by linarith)
  have h2 : 0 ≤ (n : ℝ) ^ (-(excess a b).re) / ((n : ℝ) + 1) := by positivity
  calc K * ((n : ℝ) ^ (-(excess a b).re) / ((n : ℝ) + 1))
      ≤ |K| * ((n : ℝ) ^ (-(excess a b).re) / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h2
    _ ≤ |K| * (n : ℝ) ^ (-(excess a b).re - 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg K)

theorem tendsto_nT {p : ℕ} (hp : 1 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    (hb : NonPole b) (hs : 0 < (excess a b).re) :
    Tendsto (fun n : ℕ => (n : ℂ) * hypTerm a b n) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := term_bound hp a b hb
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlim : Tendsto (fun n : ℕ => |K| * (n : ℝ) ^ (-(excess a b).re)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
    simpa using this.const_mul |K|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hK, eventually_gt_atTop 0] with n hn hn0
  have hu : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [norm_mul]
  have hc : ‖((n + 1 : ℕ) : ℂ)‖ = (n : ℝ) + 1 := by rw [Complex.norm_natCast]; push_cast; ring
  rw [hc]
  have h2 : 0 ≤ (n : ℝ) ^ (-(excess a b).re) / ((n : ℝ) + 1) := by positivity
  calc ((n : ℝ) + 1) * ‖hypTerm a b (n + 1)‖
      ≤ ((n : ℝ) + 1) * (|K| * ((n : ℝ) ^ (-(excess a b).re) / ((n : ℝ) + 1))) := by
        refine mul_le_mul_of_nonneg_left (hn.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self K) h2
    _ = |K| * (n : ℝ) ^ (-(excess a b).re) := by field_simp

theorem poch_shift (z : ℂ) : ∀ n : ℕ, pochhammer (z + 1) n * z = pochhammer z n * (z + n)
  | 0 => by simp [pochhammer]
  | n + 1 => by
    rw [pochhammer, pochhammer, mul_right_comm, poch_shift z n]
    push_cast
    ring

theorem poch_ne_zero (z : ℂ) (hz : ∀ i : ℕ, z + i ≠ 0) (n : ℕ) : pochhammer z n ≠ 0 := by
  rw [poch_eq]
  exact prod_ne_zero_iff.2 fun i _ => hz i

theorem nonPole_shift {p : ℕ} (k : Fin (p - 1)) (b : Fin (p - 1) → ℂ) (hb : NonPole b) :
    NonPole (shiftTail k b) := by
  intro j n
  unfold shiftTail
  split_ifs
  · have := hb j (n + 1)
    push_cast at this
    rwa [add_assoc, add_comm (1 : ℂ)]
  · exact hb j n

theorem hyp_succ {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (hb : NonPole b) (n : ℕ) :
    hypTerm a b (n + 1) * ((∏ j, ((n : ℂ) + b j)) * ((n : ℂ) + 1)) =
      hypTerm a b n * ∏ i, ((n : ℂ) + a i) := by
  have h1 : ∏ j, pochhammer (b j) n ≠ 0 := prod_ne_zero_iff.2 fun j _ => poch_ne_zero _ (hb j) n
  have h2 : ∏ j, ((n : ℂ) + b j) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => by rw [add_comm]; exact hb j n
  have h3 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h4 : (n : ℂ) + 1 ≠ 0 := by norm_cast
  unfold hypTerm
  simp only [pochhammer, prod_mul_distrib, Nat.factorial_succ]
  push_cast
  have e1 : ∏ x, (b x + (n : ℂ)) = ∏ j, ((n : ℂ) + b j) := prod_congr rfl fun j _ => add_comm _ _
  have e2 : ∏ x, (a x + (n : ℂ)) = ∏ i, ((n : ℂ) + a i) := prod_congr rfl fun j _ => add_comm _ _
  rw [e1, e2]
  field_simp

theorem hyp_shift {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (hb : NonPole b)
    (k : Fin (p - 1)) (n : ℕ) :
    hypTerm a (shiftTail k b) n * ∏ j, (if k ≤ j then (n : ℂ) + b j else 1) =
      hypTerm a b n * ∏ j, (if k ≤ j then b j else 1) := by
  have hb' := nonPole_shift k b hb
  have h1 : ∏ j, pochhammer (b j) n ≠ 0 := prod_ne_zero_iff.2 fun j _ => poch_ne_zero _ (hb j) n
  have h1' : ∏ j, pochhammer (shiftTail k b j) n ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => poch_ne_zero _ (hb' j) n
  have h3 : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have key : (∏ j, pochhammer (shiftTail k b j) n) * ∏ j, (if k ≤ j then b j else 1) =
      (∏ j, pochhammer (b j) n) * ∏ j, (if k ≤ j then (n : ℂ) + b j else 1) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    unfold shiftTail
    split_ifs
    · rw [poch_shift]; ring
    · ring
  unfold hypTerm
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1' h3)
    (mul_ne_zero h1 h3)]
  linear_combination (-((∏ i, pochhammer (a i) n) * (Nat.factorial n : ℂ))) * key

open Polynomial in
theorem newton_eval : ∀ (l : List ℂ) (Q : Polynomial ℂ), (Q = 0 ∨ Q.natDegree < l.length) →
    ∀ x : ℂ, Q.eval x = ∑ k ∈ range l.length,
      (newtonCoeffs l Q).getD k 0 * ∏ j ∈ range k, (x + l.getD j 0)
  | [], Q, h, x => by
    rcases h with h | h
    · simp [h]
    · simp at h
  | b :: bs, Q, h, x => by
    have hdiv : (X + C b) * ((Q - C (Q.eval (-b))) /ₘ (X + C b)) = Q - C (Q.eval (-b)) := by
      have e : X + C b = X - C (-b) := by simp [sub_eq_add_neg]
      rw [e]
      exact mul_divByMonic_eq_iff_isRoot.2 (by simp [IsRoot])
    have hQ1 : (Q - C (Q.eval (-b))) /ₘ (X + C b) = 0 ∨
        ((Q - C (Q.eval (-b))) /ₘ (X + C b)).natDegree < bs.length := by
      by_cases hz : (Q - C (Q.eval (-b))) /ₘ (X + C b) = 0
      · exact Or.inl hz
      right
      have h1 := congrArg natDegree hdiv
      rw [natDegree_mul (X_add_C_ne_zero b) hz, natDegree_X_add_C, natDegree_sub_C] at h1
      rcases h with h | h
      · rw [h] at h1; simp at h1
      · simp only [List.length_cons] at h; omega
    have ih := newton_eval bs _ hQ1 x
    have hev : Q.eval x = Q.eval (-b) +
        (x + b) * ((Q - C (Q.eval (-b))) /ₘ (X + C b)).eval x := by
      have := congrArg (eval x) hdiv
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_sub] at this
      linear_combination -this
    rw [hev, ih]
    rw [newtonCoeffs]
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, prod_range_zero, mul_one,
      Finset.prod_range_succ', Finset.mul_sum]
    rw [add_comm (∑ x_1 ∈ range bs.length, _)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

theorem prod_range_eq_fin {N : ℕ} (b : Fin N → ℂ) (x : ℂ) (k : Fin N) :
    ∏ j ∈ range k.val, (x + (List.ofFn b).getD j 0) =
      ∏ j : Fin N, (if j < k then x + b j else 1) := by
  have h1 : ∀ j : Fin N, (if j < k then x + b j else 1) =
      (fun m : ℕ => if m < k.val then x + (List.ofFn b).getD m 0 else 1) j.val := by
    intro j
    simp only [Fin.lt_def]
    split_ifs
    · congr 1
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    · rfl
  rw [Fintype.prod_congr _ _ h1, Fin.prod_univ_eq_prod_range
    (fun m : ℕ => if m < k.val then x + (List.ofFn b).getD m 0 else 1) N, ← Finset.prod_filter]
  congr 1
  ext m
  simp only [mem_range, mem_filter]
  have := k.isLt
  omega

theorem newton_fin {N : ℕ} (b : Fin N → ℂ) (Q : Polynomial ℂ) (hQ : Q.natDegree < N) (x : ℂ) :
    Q.eval x = ∑ k : Fin N, (newtonCoeffs (List.ofFn b) Q).getD k.val 0 *
      ∏ j : Fin N, (if j < k then x + b j else 1) := by
  rw [newton_eval (List.ofFn b) Q (Or.inr (by simpa using hQ)) x, List.length_ofFn,
    Finset.sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [prod_range_eq_fin]

theorem excess_shift {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (k : Fin (p - 1)) :
    excess a (shiftTail k b) = excess a b + ((p - 1 - k.val : ℕ) : ℂ) ∧ 1 ≤ p - 1 - k.val := by
  refine ⟨?_, by have := k.isLt; omega⟩
  unfold excess shiftTail
  have h1 : ∀ j, (if k ≤ j then b j + 1 else b j) = b j + (if k ≤ j then (1 : ℂ) else 0) := by
    intro j; split_ifs <;> ring
  simp only [h1, sum_add_distrib, Finset.sum_boole]
  have h2 : (univ.filter (fun j => k ≤ j)) = Ici k := by ext; simp
  rw [h2, Fin.card_Ici]
  ring

theorem excess_shift_re {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (k : Fin (p - 1)) :
    (excess a b).re + 1 ≤ (excess a (shiftTail k b)).re := by
  obtain ⟨h1, h2⟩ := excess_shift a b k
  rw [h1, Complex.add_re, Complex.natCast_re]
  have : (1 : ℝ) ≤ ((p - 1 - k.val : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

open Polynomial in
theorem excessPoly_natDegree {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) :
    (excessPoly a b).natDegree < p - 1 := by
  have hmb : ∀ j ∈ (univ : Finset (Fin (p - 1))), (X + C (b j)).Monic :=
    fun j _ => monic_X_add_C _
  have hma : ∀ i ∈ (univ : Finset (Fin p)), (X + C (a i)).Monic := fun i _ => monic_X_add_C _
  have hPbm := monic_prod_of_monic _ _ hmb
  have hPam := monic_prod_of_monic _ _ hma
  have hPbd : (∏ j, (X + C (b j))).natDegree = p - 1 := by
    rw [natDegree_prod_of_monic _ _ hmb]; simp
  have hPad : (∏ i, (X + C (a i))).natDegree = p := by
    rw [natDegree_prod_of_monic _ _ hma]; simp
  have hPbc : (∏ j, (X + C (b j))).coeff (p - 2) = ∑ j, b j := by
    have := Monic.nextCoeff_prod _ _ hmb
    rw [nextCoeff_of_natDegree_pos (by omega), hPbd] at this
    simp only [nextCoeff_X_add_C] at this
    rw [show p - 2 = p - 1 - 1 by omega, this]
  have hPac : (∏ i, (X + C (a i))).coeff (p - 1) = ∑ i, a i := by
    have := Monic.nextCoeff_prod _ _ hma
    rw [nextCoeff_of_natDegree_pos (by omega), hPad] at this
    simp only [nextCoeff_X_add_C] at this
    exact this
  have hPb1 : (∏ j, (X + C (b j))).coeff (p - 1) = 1 := by
    have := hPbm.coeff_natDegree; rwa [hPbd] at this
  have hPa1 : (∏ i, (X + C (a i))).coeff p = 1 := by
    have := hPam.coeff_natDegree; rwa [hPad] at this
  have hPb0 : ∀ N, p - 1 < N → (∏ j, (X + C (b j))).coeff N = 0 :=
    fun N hN => coeff_eq_zero_of_natDegree_lt (by omega)
  have hPa0 : ∀ N, p < N → (∏ i, (X + C (a i))).coeff N = 0 :=
    fun N hN => coeff_eq_zero_of_natDegree_lt (by omega)
  have hle : (excessPoly a b).natDegree ≤ p - 2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    unfold excessPoly
    rw [coeff_sub, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases (by omega : M = p - 2 ∨ M = p - 1 ∨ p ≤ M) with h | h | h
    · rw [h, hPbc, show p - 2 + 1 = p - 1 by omega, hPb1, hPac]
      simp only [excess]
      ring
    · rw [h, hPb1, show p - 1 + 1 = p by omega, hPb0 p (by omega), hPa1]
      ring
    · rw [hPb0 M (by omega), hPb0 (M + 1) (by omega), hPa0 (M + 1) (by omega)]
      ring
  omega

open Polynomial in
theorem excessPoly_eval {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (x : ℂ) :
    (excessPoly a b).eval x = (x - excess a b) * ∏ j, (x + b j) - ∏ i, (x + a i) := by
  simp [excessPoly, eval_prod]

theorem step_identity {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    (hb : NonPole b) (n : ℕ) :
    ∑ k : Fin (p - 1), (stepCoeff a b k / ∏ j : Fin (p - 1), (if k ≤ j then b j else 1)) *
        hypTerm a (shiftTail k b) n =
      ((n : ℂ) * hypTerm a b n - ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1)) -
        excess a b * hypTerm a b n := by
  have hP : ∏ j, ((n : ℂ) + b j) ≠ 0 :=
    prod_ne_zero_iff.2 fun j _ => by rw [add_comm]; exact hb j n
  have hk : ∀ k : Fin (p - 1),
      (stepCoeff a b k / ∏ j : Fin (p - 1), (if k ≤ j then b j else 1)) *
        hypTerm a (shiftTail k b) n =
      stepCoeff a b k * (∏ j : Fin (p - 1), (if j < k then (n : ℂ) + b j else 1)) *
        (hypTerm a b n / ∏ j, ((n : ℂ) + b j)) := by
    intro k
    have hd : ∏ j : Fin (p - 1), (if k ≤ j then b j else 1) ≠ 0 :=
      prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · simpa using hb j 0
        · exact one_ne_zero
    have hE : ∏ j : Fin (p - 1), (if k ≤ j then (n : ℂ) + b j else 1) ≠ 0 :=
      prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · rw [add_comm]; exact hb j n
        · exact one_ne_zero
    have hEP : (∏ j : Fin (p - 1), (if k ≤ j then (n : ℂ) + b j else 1)) *
        ∏ j : Fin (p - 1), (if j < k then (n : ℂ) + b j else 1) = ∏ j, ((n : ℂ) + b j) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j _ => ?_
      by_cases h1 : k ≤ j
      · have h2 : ¬ j < k := not_lt.2 h1
        simp [h1, h2]
      · have h2 : j < k := lt_of_not_ge h1
        simp [h1, h2]
    have hPre : ∏ j : Fin (p - 1), (if j < k then (n : ℂ) + b j else 1) ≠ 0 := by
      intro h; rw [h, mul_zero] at hEP; exact hP hEP.symm
    have hs := hyp_shift a b hb k n
    rw [eq_div_of_mul_eq hE hs, ← hEP]
    field_simp
  rw [Finset.sum_congr rfl (fun k _ => hk k), ← Finset.sum_mul]
  simp only [stepCoeff]
  rw [← newton_fin b (excessPoly a b) (excessPoly_natDegree hp a b) (n : ℂ), excessPoly_eval]
  have hsucc := hyp_succ a b hb n
  have hT1 : ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1) =
      hypTerm a b n * (∏ i, ((n : ℂ) + a i)) / ∏ j, ((n : ℂ) + b j) := by
    rw [eq_div_iff hP]
    push_cast
    linear_combination hsucc
  rw [hT1]
  field_simp
  ring

theorem AC_succ (m : ℕ) {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) :
    analyticContinuation (m + 1) a b =
      -(1 / excess a b) *
        ∑ k : Fin (p - 1),
          (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else 1) *
            analyticContinuation m a (shiftTail k b) := by
  rw [analyticContinuation]

theorem part4 {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (hb : NonPole b)
    (hs : 0 < (excess a b).re) : pFq1 a b = analyticContinuation 1 a b := by
  have hs0 : excess a b ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have hsum := summable_term (by omega) a b hb hs
  have hsumk : ∀ k : Fin (p - 1), Summable (hypTerm a (shiftTail k b)) := fun k =>
    summable_term (by omega) a _ (nonPole_shift k b hb) (by linarith [excess_shift_re a b k])
  have hstep := step_identity hp a b hb
  have hFk : Summable (fun n => ∑ k : Fin (p - 1),
      (stepCoeff a b k / ∏ j : Fin (p - 1), (if k ≤ j then b j else 1)) *
        hypTerm a (shiftTail k b) n) :=
    summable_sum fun k _ => (hsumk k).mul_left _
  let g : ℕ → ℂ := fun n => (n : ℂ) * hypTerm a b n - ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1)
  have hg : Summable g := by
    have e : g = fun n => (∑ k : Fin (p - 1),
        (stepCoeff a b k / ∏ j : Fin (p - 1), (if k ≤ j then b j else 1)) *
          hypTerm a (shiftTail k b) n) + excess a b * hypTerm a b n := by
      funext n; rw [hstep n]; ring
    rw [e]
    exact hFk.add (hsum.mul_left _)
  have hg0 : ∑' n, g n = 0 := by
    have h1 := hg.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N => ∑ n ∈ range N, g n) atTop (𝓝 0) := by
      have e : ∀ N, ∑ n ∈ range N, g n = (0 : ℂ) - (N : ℂ) * hypTerm a b N := by
        intro N
        have := Finset.sum_range_sub' (fun n => (n : ℂ) * hypTerm a b n) N
        simp only [Nat.cast_zero, zero_mul] at this
        rw [← this]
      simp_rw [e]
      have := (tendsto_nT (by omega) a b hb hs).const_sub (0 : ℂ)
      simpa using this
    exact tendsto_nhds_unique h1 h2
  have hAC : analyticContinuation 1 a b = -(1 / excess a b) * ∑ k : Fin (p - 1),
      (stepCoeff a b k / ∏ j : Fin (p - 1), (if k ≤ j then b j else 1)) *
        pFq1 a (shiftTail k b) := by
    rw [AC_succ]; rfl
  have hL : ∑ k : Fin (p - 1),
      (stepCoeff a b k / ∏ j : Fin (p - 1), (if k ≤ j then b j else 1)) *
        pFq1 a (shiftTail k b) = ∑' n, ∑ k : Fin (p - 1),
      (stepCoeff a b k / ∏ j : Fin (p - 1), (if k ≤ j then b j else 1)) *
        hypTerm a (shiftTail k b) n := by
    rw [Summable.tsum_finsetSum (fun k _ => (hsumk k).mul_left _)]
    refine sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left]
    rfl
  rw [hAC, hL, tsum_congr hstep, Summable.tsum_sub hg (hsum.mul_left _), hg0, tsum_mul_left]
  unfold pFq1
  field_simp
  ring

theorem part5a {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) : ∀ (m : ℕ) (b : Fin (p - 1) → ℂ),
    NonPole b → 0 < (excess a b).re → analyticContinuation m a b = pFq1 a b
  | 0, _, _, _ => rfl
  | m + 1, b, hb, hs => by
    rw [part4 hp a b hb hs, AC_succ, AC_succ]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [part5a hp a m _ (nonPole_shift k b hb) (by linarith [excess_shift_re a b k])]
    rfl

theorem part5b {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) : ∀ (m : ℕ) (b : Fin (p - 1) → ℂ),
    ValidDomain (m + 1) a b → -(m : ℝ) < (excess a b).re →
      analyticContinuation (m + 1) a b = analyticContinuation m a b
  | 0, b, hv, hs => by
    have hs' : 0 < (excess a b).re := by simpa using hs
    rw [← part4 hp a b hv.1 hs']
    rfl
  | m + 1, b, hv, hs => by
    obtain ⟨hb, hre, hne⟩ := hv
    rw [AC_succ (m + 1), AC_succ m]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    congr 1
    have hk := excess_shift a b k
    have hkre := excess_shift_re a b k
    push_cast at hre hs
    apply part5b hp a m
    · refine ⟨nonPole_shift k b hb, ?_, ?_⟩
      · push_cast
        linarith
      · intro r hr h
        rw [hk.1] at h
        have hR : excess a b + ((p - 1 - k.val + r : ℕ) : ℂ) = 0 := by
          push_cast
          linear_combination h
        by_cases hlt : p - 1 - k.val + r < m + 1 + 1
        · exact hne _ hlt hR
        · have hre' := congrArg Complex.re hR
          simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre'
          have : ((m + 1 + 1 : ℕ) : ℝ) ≤ ((p - 1 - k.val + r : ℕ) : ℝ) := by
            exact_mod_cast (not_lt.1 hlt)
          push_cast at this hre'
          linarith
    · linarith

theorem evalAll {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) : ∀ (j : ℕ) (b : Fin (p - 1) → ℂ),
    NonPole b → (∀ n : ℕ, excess a b + n ≠ 0) → 0 < (j : ℝ) + (excess a b).re →
      Evaluable a j b
  | 0, b, hb, _, hj => ⟨hb, summable_term (by omega) a b hb (by simpa using hj)⟩
  | j + 1, b, hb, hn, hj => by
    refine ⟨hb, by simpa using hn 0, fun k => ⟨?_, ?_⟩⟩
    · exact prod_ne_zero_iff.2 fun i _ => by
        split_ifs
        · simpa using hb i 0
        · exact one_ne_zero
    · apply evalAll hp a j _ (nonPole_shift k b hb)
      · intro n
        rw [(excess_shift a b k).1]
        have := hn (p - 1 - k.val + n)
        push_cast at this ⊢
        rwa [add_assoc]
      · have := excess_shift_re a b k
        push_cast at hj ⊢
        linarith

theorem part1 {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) (hb : NonPole b)
    (hn : ∀ n : ℕ, excess a b + (n : ℂ) ≠ 0) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → Evaluable a j b := by
  by_cases hp : 2 ≤ p
  · obtain ⟨m, hm⟩ := exists_nat_gt (-(excess a b).re)
    refine ⟨m, fun j hj => evalAll hp a j b hb hn ?_⟩
    have : (m : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  · have hk : ∀ k : Fin (p - 1), False := fun k => by have := k.isLt; omega
    by_cases hp1 : p = 1
    · refine ⟨1, fun j hj => ?_⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact ⟨hb, by simpa using hn 0, fun k => (hk k).elim⟩
    · exfalso
      have hi : ∀ i : Fin p, False := fun i => by have := i.isLt; omega
      have h0 : excess a b = 0 := by
        unfold excess
        rw [Finset.sum_eq_zero (fun k _ => (hk k).elim),
          Finset.sum_eq_zero (fun i _ => (hi i).elim)]
        simp
      exact hn 0 (by simp [h0])

end OMA.W3019

theorem OMA.solution : type_of% @OMA.S_mo_51123.main := by
  refine ⟨fun a b hb hn => OMA.W3019.part1 a b hb hn,
    fun hp a b hb hs => OMA.W3019.summable_term (by omega) a b hb hs,
    fun a b k => OMA.W3019.excess_shift a b k,
    fun hp a b hb hs => OMA.W3019.part4 hp a b hb hs,
    fun hp m a b => ⟨fun hb hs => OMA.W3019.part5a hp a m b hb hs,
      fun hv hs => OMA.W3019.part5b hp a m b hv hs⟩,
    fun m a b => ⟨fun hb hs => OMA.W3019.part5a (by norm_num) a m b hb hs,
      fun hv hs => OMA.W3019.part5b (by norm_num) a m b hv hs⟩⟩

