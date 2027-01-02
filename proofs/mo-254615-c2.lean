import OMAStatements.S_mo_254615_c2
import Mathlib

namespace Y1_254615
open Filter Topology UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups

lemma card_le (N n : ℕ) (hN : 0 < N) : n.divisors.card ≤ N + n / N := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := n.divisors) (fun a => a ≤ N)]
  refine add_le_add ?_ ?_
  · calc _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card (fun a ha => by
          simp only [Finset.mem_filter] at ha
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha.1, ha.2⟩)
      _ = N := by simp
  · calc _ ≤ (Finset.Icc 1 (n / N)).card := by
          refine Finset.card_le_card_of_injOn (fun a => n / a) ?_ ?_
          · intro a ha
            simp only [Finset.coe_filter, Set.mem_setOf_eq, not_le] at ha
            obtain ⟨h1, h2⟩ := ha
            have h3 := Nat.mem_divisors.mp h1
            have h4 := Nat.pos_of_mem_divisors h1
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
              ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h3.2) h3.1) h4, Nat.div_le_div_left h2.le hN⟩)
          · intro a ha b hb hab
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
            have h1 := Nat.mem_divisors.mp ha.1
            have h2 := Nat.mem_divisors.mp hb.1
            have e1 := Nat.div_div_self h1.1 h1.2
            have e2 := Nat.div_div_self h2.1 h2.2
            simp only at hab
            rw [← e1, ← e2, hab]
      _ = n / N := by simp

/-- `F x = Σ d(n) exp(-x)^n`. -/
noncomputable def F (x : ℝ) : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) * Real.exp (-x) ^ n

lemma q_lt {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)

lemma summ {x : ℝ} (hx : 0 < x) : Summable fun n : ℕ => (n.divisors.card : ℝ) * Real.exp (-x) ^ n := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := Real.exp (-x))
    (by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact q_lt hx)
  refine h.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self n) (by positivity)

lemma upper (N : ℕ) (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    F x ≤ N / (1 - Real.exp (-x)) + (1 / N) * (Real.exp (-x) / (1 - Real.exp (-x)) ^ 2) := by
  have hq : ‖Real.exp (-x)‖ < 1 := by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact q_lt hx
  have h1 := (hasSum_geometric_of_norm_lt_one hq).mul_left (N : ℝ)
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_left (1 / N : ℝ)
  have h3 := h1.add h2
  rw [div_eq_mul_inv]
  refine hasSum_le (fun n => ?_) (summ hx).hasSum h3
  have h4 : (n.divisors.card : ℝ) ≤ N + 1 / N * n := by
    have h5 : (n.divisors.card : ℝ) ≤ (N : ℝ) + ((n / N : ℕ) : ℝ) := by exact_mod_cast card_le N n hN
    have h6 : ((n / N : ℕ) : ℝ) ≤ n / N := Nat.cast_div_le
    calc _ ≤ _ := h5
      _ ≤ (N : ℝ) + n / N := by linarith
      _ = _ := by ring
  calc _ ≤ (N + 1 / N * n : ℝ) * Real.exp (-x) ^ n := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

lemma x_le {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) : x ≤ 3 * (1 - Real.exp (-x)) := by
  have h2 := Real.add_one_le_exp x
  have h3 : Real.exp x ≤ 3 := (Real.exp_le_exp.mpr h1).trans (by have := Real.exp_one_lt_d9; linarith)
  have h4 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h5 := Real.exp_pos (-x)
  have h6 := q_lt hx
  nlinarith

lemma small : Tendsto (fun x => x ^ 2 * F x) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (18 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN1 : 0 < N := by exact_mod_cast hN0
  refine ⟨min 1 (ε / (6 * N)), by positivity, fun {x} hx hd => ?_⟩
  have hx : 0 < x := hx
  rw [dist_zero_right, Real.norm_of_nonneg hx.le, lt_min_iff] at hd
  have hF0 : 0 ≤ F x := tsum_nonneg fun n => by positivity
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  have hu := upper N hN1 hx
  have hq := q_lt hx
  have hq0 := Real.exp_pos (-x)
  have hxq := x_le hx hd.1.le
  set D := 1 - Real.exp (-x) with hD
  have hD0 : 0 < D := by linarith
  have hxD : x / D ≤ 3 := (div_le_iff₀ hD0).mpr hxq
  have hxD0 : 0 ≤ x / D := by positivity
  have e : x ^ 2 * (N / D + 1 / N * (Real.exp (-x) / D ^ 2)) =
      N * x * (x / D) + 1 / N * Real.exp (-x) * (x / D) ^ 2 := by field_simp
  have b1 : N * x * (x / D) ≤ N * x * 3 := mul_le_mul_of_nonneg_left hxD (by positivity)
  have b2 : 1 / N * Real.exp (-x) * (x / D) ^ 2 ≤ 1 / N * 1 * 3 ^ 2 := by gcongr
  have b3 : N * x * 3 < ε / 2 := by
    have := (lt_div_iff₀ (by positivity)).mp hd.2
    linarith
  have b4 : (1 / N * 1 * 3 ^ 2 : ℝ) < ε / 2 := by
    have := (div_lt_iff₀ hε).mp hN
    rw [mul_one, one_div, inv_mul_lt_iff₀ hN0]; linarith
  calc x ^ 2 * F x ≤ x ^ 2 * (N / D + 1 / N * (Real.exp (-x) / D ^ 2)) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ < ε := by rw [e]; linarith

lemma lambert {x : ℝ} (hx : 0 < x) :
    F x = ∑' n : ℕ, Real.exp (-x) ^ (n + 1) / (1 - Real.exp (-x) ^ (n + 1)) := by
  have hq : ‖Real.exp (-x)‖ < 1 := by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact q_lt hx
  have h := tsum_pow_div_one_sub_eq_tsum_sigma hq 0
  have h1 := tsum_pnat_eq_tsum_succ (f := fun n : ℕ => Real.exp (-x) ^ n / (1 - Real.exp (-x) ^ n))
  have h2 := tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n.divisors.card : ℝ) * Real.exp (-x) ^ n)
  rw [← h1, F, (summ hx).tsum_eq_zero_add]
  simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
  rw [← h2]
  simpa [ArithmeticFunction.sigma_zero_apply] using h.symm

lemma lower (A : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ^ A * ∑ n ∈ Finset.range A, 1 / ((n : ℝ) + 1) ≤ x * F x := by
  have hq := q_lt hx
  have hq0 := Real.exp_pos (-x)
  have hp : ∀ n : ℕ, Real.exp (-x) ^ (n + 1) < 1 := fun n => pow_lt_one₀ hq0.le hq (by omega)
  have hs : Summable fun n : ℕ => Real.exp (-x) ^ (n + 1) / (1 - Real.exp (-x) ^ (n + 1)) := by
    have h := ((summable_geometric_of_lt_one hq0.le hq).mul_right (Real.exp (-x))).mul_right (1 - Real.exp (-x))⁻¹
    refine h.of_nonneg_of_le (fun n => div_nonneg (by positivity) (by linarith [hp n])) (fun n => ?_)
    rw [div_eq_mul_inv, pow_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← pow_succ]
    apply inv_anti₀ (by linarith)
    have := pow_le_pow_of_le_one hq0.le hq.le (show 1 ≤ n + 1 by omega)
    rw [pow_one] at this; linarith
  rw [lambert hx]
  have h1 := hs.sum_le_tsum (Finset.range A) (fun n _ => div_nonneg (by positivity) (by linarith [hp n]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hx.le)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  have h2 : Real.exp (-x) ^ A ≤ Real.exp (-x) ^ (n + 1) := pow_le_pow_of_le_one hq0.le hq.le (by omega)
  have h3 : 1 - Real.exp (-x) ^ (n + 1) ≤ ((n : ℝ) + 1) * x := by
    rw [← Real.exp_nat_mul]
    have := Real.add_one_le_exp (((n + 1 : ℕ) : ℝ) * -x)
    push_cast at this ⊢; linarith
  have h4 : 0 < 1 - Real.exp (-x) ^ (n + 1) := by linarith [hp n]
  rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) h4]
  calc _ ≤ Real.exp (-x) ^ (n + 1) * (((n : ℝ) + 1) * x) := mul_le_mul h2 h3 h4.le (by positivity)
    _ = _ := by ring

lemma big : Tendsto (fun x => x * F x) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro K
  obtain ⟨A, hA⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop (2 * |K|)).exists
  have h1 : Tendsto (fun x : ℝ => Real.exp (-x) ^ A) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun x : ℝ => Real.exp (-x) ^ A := by fun_prop
    have := this.tendsto 0
    simp only [neg_zero, Real.exp_zero, one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)), self_mem_nhdsWithin] with x h2 h3
  refine le_trans ?_ (lower A h3)
  have h4 : 0 ≤ |K| := abs_nonneg K
  calc K ≤ |K| := le_abs_self K
    _ = (1 / 2) * (2 * |K|) := by ring
    _ ≤ _ := mul_le_mul h2.le hA (by positivity) (by positivity)

open OMA.S_mo_254615_c2

/-- The point `iy`. -/
noncomputable def pt (y : ℝ) (hy : 0 < y) : ℍ := ⟨Complex.I * y, by simpa using hy⟩

lemma theta_pt {τ : ℍ} {x : ℝ} (h : 2 * Real.pi * Complex.I * (τ : ℂ) = ((-x : ℝ) : ℂ)) :
    thetaH τ = ((F x / 2 : ℝ) : ℂ) := by
  rw [thetaH, h, F]
  push_cast
  ring

lemma arithS (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] :
    open ConjAct Pointwise in
    (toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)⁻¹ • Γ).IsArithmetic := by
  have h := Subgroup.IsArithmetic.conj Γ (Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.S)⁻¹
  have e : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ)) (Matrix.SpecialLinearGroup.mapGL ℚ ModularGroup.S)⁻¹ =
      (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)⁻¹ := by
    rw [map_inv]
    congr 1
    ext i j
    simp
  rwa [e] at h

lemma final (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] (k : ℤ) (c : ℂ) (f : ModularForm Γ k)
    (hf : ∀ τ : ℍ, f τ = c + thetaH τ) : False := by
  have := arithS Γ
  let g := ModularForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S)
  obtain ⟨b, hb, hO⟩ := ModularFormClass.exp_decay_sub_atImInfty' g
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨B, hB⟩ := (atImInfty_mem _).mp hC
  set L := valueAtInfty g
  -- the value of `g` at `iy`
  have hg : ∀ y : ℝ, ∀ hy : 0 < y, g (pt y hy) = (c + ((F (2 * Real.pi / y) / 2 : ℝ) : ℂ)) * (Complex.I * y) ^ (-k) := by
    intro y hy
    have h1 : g (pt y hy) = ((f : ℍ → ℂ) ∣[k] ModularGroup.S) (pt y hy) := rfl
    rw [h1, slash_S_apply, hf, theta_pt (x := 2 * Real.pi / y)]
    · rfl
    · have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      show 2 * Real.pi * Complex.I * (-(Complex.I * y))⁻¹ = _
      push_cast
      field_simp
  have hn : ∀ y : ℝ, ∀ hy : 0 < y, ‖g (pt y hy)‖ = ‖c + ((F (2 * Real.pi / y) / 2 : ℝ) : ℂ)‖ * y ^ (-k) := by
    intro y hy
    rw [hg, norm_mul, norm_zpow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have hF0 : ∀ x, 0 ≤ F x := fun x => tsum_nonneg fun n => by positivity
  have lo : ∀ y : ℝ, F (2 * Real.pi / y) / 2 - ‖c‖ ≤ ‖c + ((F (2 * Real.pi / y) / 2 : ℝ) : ℂ)‖ := by
    intro y
    have := norm_sub_norm_le ((F (2 * Real.pi / y) / 2 : ℝ) : ℂ) (-c)
    rw [Complex.norm_real, Real.norm_of_nonneg (by have := hF0 (2 * Real.pi / y); positivity), norm_neg,
      sub_neg_eq_add, add_comm _ c] at this
    exact this
  have hi : ∀ y : ℝ, ‖c + ((F (2 * Real.pi / y) / 2 : ℝ) : ℂ)‖ ≤ ‖c‖ + F (2 * Real.pi / y) / 2 := by
    intro y
    refine (norm_add_le _ _).trans_eq ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by have := hF0 (2 * Real.pi / y); positivity)]
  have bound : ∀ y : ℝ, ∀ hy : 0 < y, B ≤ y → ‖g (pt y hy) - L‖ ≤ C * Real.exp (-b * y) := by
    intro y hy hBy
    have h1 : (pt y hy).im = y := by
      show (Complex.I * (y : ℂ)).im = y
      simp
    have := hB (pt y hy) (by rw [h1]; exact hBy)
    simpa [h1, abs_of_pos (Real.exp_pos _)] using this
  -- limits
  have hx : Tendsto (fun y : ℝ => 2 * Real.pi / y) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_const_nhds.div_atTop tendsto_id, by
      filter_upwards [eventually_gt_atTop 0] with y hy
      exact Set.mem_Ioi.mpr (by positivity)⟩
  have T1 : Tendsto (fun y : ℝ => F (2 * Real.pi / y) / y) atTop atTop := by
    have := (big.comp hx).atTop_div_const (show 0 < 2 * Real.pi by positivity)
    refine this.congr fun y => ?_
    have := Real.pi_ne_zero
    simp only [Function.comp]; field_simp
  have T2 : Tendsto (fun y : ℝ => F (2 * Real.pi / y) / y ^ 2) atTop (𝓝 0) := by
    have := (small.comp hx).div_const ((2 * Real.pi) ^ 2)
    rw [zero_div] at this
    refine this.congr fun y => ?_
    have := Real.pi_ne_zero
    simp only [Function.comp]; field_simp
  have E : Tendsto (fun y : ℝ => C * Real.exp (-b * y)) atTop (𝓝 0) := by
    have : Tendsto (fun y : ℝ => Real.exp (-b * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using this.const_mul C
  rcases le_or_gt k 1 with hk | hk
  · -- weight at most 1: `g` would be unbounded
    have h1 := T1.eventually_ge_atTop (2 * (‖L‖ + 1 + ‖c‖ + 1))
    have h2 := E.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨y, y1, y2, y3, y4⟩ := (h1.and (h2.and ((eventually_ge_atTop 1).and (eventually_ge_atTop B)))).exists
    have hy : 0 < y := by linarith
    have h3 := bound y hy y4
    have h4 : ‖g (pt y hy)‖ ≤ ‖L‖ + ‖g (pt y hy) - L‖ := by
      have := norm_add_le L (g (pt y hy) - L)
      rwa [add_sub_cancel] at this
    have h5 : y⁻¹ ≤ y ^ (-k) := by
      rw [← zpow_neg_one]; exact zpow_le_zpow_right₀ y3 (by omega)
    have h6 : ‖L‖ + 1 + 1 ≤ (F (2 * Real.pi / y) / 2 - ‖c‖) * y⁻¹ := by
      have h7 : ‖c‖ * y⁻¹ ≤ ‖c‖ := mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ y3)
      have h8 : F (2 * Real.pi / y) / 2 * y⁻¹ = F (2 * Real.pi / y) / y / 2 := by ring
      rw [sub_mul, h8]; linarith
    have h9 : 0 ≤ F (2 * Real.pi / y) / 2 - ‖c‖ := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg (inv_pos.mpr hy)
      have := norm_nonneg L
      linarith
    have h10 := mul_le_mul (lo y) h5 (by positivity) (norm_nonneg _)
    rw [← hn y hy] at h10
    linarith
  · -- weight at least 2: `g` tends to `0`, hence decays exponentially, but it only decays like a power
    have hL : L = 0 := by
      have h1 : Tendsto (fun y : ℝ => (‖c‖ / y ^ 2 + F (2 * Real.pi / y) / y ^ 2 / 2) + C * Real.exp (-b * y))
          atTop (𝓝 0) := by
        have h2 : Tendsto (fun y : ℝ => ‖c‖ / y ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
        simpa using (h2.add (T2.div_const 2)).add E
      have h3 : ‖L‖ ≤ 0 := by
        refine ge_of_tendsto h1 ?_
        filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop B] with y y1 y2
        have hy : 0 < y := by linarith
        have h4 := bound y hy y2
        have h5 : ‖L‖ ≤ ‖g (pt y hy)‖ + ‖g (pt y hy) - L‖ := by
          have := norm_sub_le (g (pt y hy)) (g (pt y hy) - L)
          rwa [sub_sub_cancel] at this
        have h6 : y ^ (-k) ≤ (y ^ 2)⁻¹ := by
          rw [← zpow_natCast, ← zpow_neg]; exact zpow_le_zpow_right₀ y1 (by push_cast; omega)
        have h7 := mul_le_mul (hi y) h6 (by positivity) (by have := hF0 (2 * Real.pi / y); positivity)
        rw [← hn y hy] at h7
        have h8 : (‖c‖ + F (2 * Real.pi / y) / 2) * (y ^ 2)⁻¹ = ‖c‖ / y ^ 2 + F (2 * Real.pi / y) / y ^ 2 / 2 := by ring
        linarith
      exact norm_le_zero_iff.mp h3
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    have P : Tendsto (fun y : ℝ => C * (y ^ m * Real.exp (-b * y))) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (tendsto_id.const_mul_atTop hb)
      have h2 := (h1.const_mul (C * (b ^ m)⁻¹))
      rw [mul_zero] at h2
      refine h2.congr fun y => ?_
      simp only [Function.comp, id, mul_pow, neg_mul]
      field_simp
    have h1 := T1.eventually_ge_atTop (2 * (‖c‖ + 1))
    have h2 := P.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨y, y1, y2, y3, y4⟩ := (h1.and (h2.and ((eventually_ge_atTop 1).and (eventually_ge_atTop B)))).exists
    have hy : 0 < y := by linarith
    have h3 := bound y hy y4
    rw [hL, sub_zero, hn y hy, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h3
    have h4 : 2 * (‖c‖ + 1) ≤ F (2 * Real.pi / y) := by
      refine y1.trans (div_le_self (hF0 _) y3)
    have h5 := lo y
    have h6 : C * Real.exp (-b * y) * y ^ m = C * (y ^ m * Real.exp (-b * y)) := by ring
    linarith

end Y1_254615

theorem OMA.solution : type_of% @OMA.S_mo_254615_c2.main := by
  rintro Γ _ k c ⟨f, hf⟩
  exact Y1_254615.final Γ k c f hf
