import OMAStatements.S_mo_180963_c2
import Mathlib

namespace SqPlusOne
open ArithmeticFunction Filter Topology

/-- `n` is a prime congruent to 1 modulo 4 -/
def Good (n : ℕ) : Prop := n.Prime ∧ (n : ZMod 4) = 1

open Classical in
/-- reciprocal power sum terms over the good primes -/
noncomputable def h (x : ℝ) (n : ℕ) : ℝ := if Good n then (n : ℝ) ^ (-x) else 0

/-- the von Mangoldt weight on the class 1 mod 4 -/
noncomputable abbrev rc : ℕ → ℝ := vonMangoldt.residueClass (1 : ZMod 4)

/-- its prime part -/
noncomputable def g (x : ℝ) (n : ℕ) : ℝ := if n.Prime then rc n / (n : ℝ) ^ x else 0

lemma rc_nonneg (n : ℕ) : 0 ≤ rc n := vonMangoldt.residueClass_nonneg _ n

lemma h_nonneg (x : ℝ) (n : ℕ) : 0 ≤ h x n := by
  unfold h; split_ifs <;> positivity

lemma h_mono {x y : ℝ} (hxy : x ≤ y) (n : ℕ) : h y n ≤ h x n := by
  unfold h
  split_ifs with hn
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.1.one_le) (by linarith)
  · rfl

lemma summable_rc {x : ℝ} (hx : 1 < x) : Summable fun n : ℕ => rc n / (n : ℝ) ^ x :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (vonMangoldt.abscissaOfAbsConv_residueClass_le_one _).trans_lt <| mod_cast hx

lemma g_le (x : ℝ) (n : ℕ) : g x n ≤ rc n / (n : ℝ) ^ x := by
  have := rc_nonneg n
  unfold g; split_ifs
  · rfl
  · positivity

lemma g_nonneg (x : ℝ) (n : ℕ) : 0 ≤ g x n := by
  have := rc_nonneg n
  unfold g; split_ifs <;> positivity

lemma summable_g {x : ℝ} (hx : 1 < x) : Summable (g x) :=
  (summable_rc hx).of_nonneg_of_le (g_nonneg x) (g_le x)

lemma g_lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Set.Ioc (1 : ℝ) 2, 1 / 2 / (x - 1) - C ≤ ∑' n, g x n := by
  obtain ⟨C, hC⟩ := vonMangoldt.LSeries_residueClass_lower_bound (q := 4) (a := 1) isUnit_one
  have hs := vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod 4)
  set D := ∑' n : ℕ, (if n.Prime then 0 else rc n) / (n : ℝ) with hD
  refine ⟨|C| + |D|, by positivity, fun x hx => ?_⟩
  have h1 := hC hx
  have h2 : ∑' n : ℕ, rc n / (n : ℝ) ^ x ≤ ∑' n, g x n + D := by
    rw [hD, ← (summable_g hx.1).tsum_add hs]
    refine (summable_rc hx.1).tsum_le_tsum (fun n => ?_) ((summable_g hx.1).add hs)
    unfold g
    split_ifs with hn
    · simp
    · rw [zero_add]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        refine div_le_div_of_nonneg_left (rc_nonneg n) (by positivity) ?_
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 hx.1.le
  have h3 : ((Nat.totient 4 : ℕ) : ℝ)⁻¹ = 1 / 2 := by
    rw [show Nat.totient 4 = 2 by decide]; norm_num
  rw [h3] at h1
  linarith [le_abs_self C, le_abs_self D]

lemma step_term {x y : ℝ} (n : ℕ) : (y - x) * g y n ≤ h x n - h y n := by
  by_cases hn : Good n
  · have hpos : (0 : ℝ) < n := by exact_mod_cast hn.1.pos
    have hr : rc n = Real.log n := by
      change Set.indicator _ _ n = _
      rw [Set.indicator_of_mem (by exact hn.2), vonMangoldt_apply_prime hn.1]
    have e1 : (n : ℝ) ^ (-x) = (n : ℝ) ^ (-y) * (n : ℝ) ^ (y - x) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    have e2 : 1 + (y - x) * Real.log n ≤ (n : ℝ) ^ (y - x) := by
      rw [Real.rpow_def_of_pos hpos]
      linarith [Real.add_one_le_exp (Real.log n * (y - x))]
    have e3 : (0 : ℝ) < (n : ℝ) ^ (-y) := Real.rpow_pos_of_pos hpos _
    simp only [g, h, if_pos hn, if_pos hn.1, hr]
    rw [e1, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
    nlinarith
  · have : g y n = 0 := by
      unfold g
      split_ifs with hp
      · have : rc n = 0 := by
          have h' : ¬ (n : ZMod 4) = 1 := fun h' => hn ⟨hp, h'⟩
          simp [rc, vonMangoldt.residueClass, Set.indicator, h']
        rw [this, zero_div]
      · rfl
    simp [this, h, hn]

lemma not_summable_h : ¬ Summable (h 1) := by
  intro hs
  have hsx : ∀ {x : ℝ}, 1 ≤ x → Summable (h x) := fun hx =>
    hs.of_nonneg_of_le (h_nonneg _) (h_mono hx)
  obtain ⟨C, hC0, hC⟩ := g_lower
  have step : ∀ k : ℕ, ∑' n, h (1 + (1 / 2) ^ k) n + (1 / 4 - C * (1 / 2) ^ (k + 1)) ≤
      ∑' n, h (1 + (1 / 2) ^ (k + 1)) n := by
    intro k
    have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have hp1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hy := hC (1 + (1 / 2) ^ k) ⟨by linarith, by linarith⟩
    have h1 : (1 / 2 : ℝ) ^ (k + 1) * ∑' n, g (1 + (1 / 2) ^ k) n ≤
        ∑' n, h (1 + (1 / 2) ^ (k + 1)) n - ∑' n, h (1 + (1 / 2) ^ k) n := by
      rw [← tsum_mul_left, ← (hsx (by linarith [show (0:ℝ) < (1/2)^(k+1) by positivity])).tsum_sub
        (hsx (by linarith))]
      refine ((summable_g (by linarith)).mul_left _).tsum_le_tsum (fun n => ?_)
        ((hsx (by linarith [show (0:ℝ) < (1/2)^(k+1) by positivity])).sub (hsx (by linarith)))
      have := step_term (x := 1 + (1 / 2) ^ (k + 1)) (y := 1 + (1 / 2) ^ k) n
      have e : (1 + (1 / 2 : ℝ) ^ k - (1 + (1 / 2) ^ (k + 1))) = (1 / 2) ^ (k + 1) := by
        rw [pow_succ]; ring
      rwa [e] at this
    have h2 : (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 / (1 + (1 / 2) ^ k - 1) - C) =
        1 / 4 - C * (1 / 2) ^ (k + 1) := by
      rw [add_sub_cancel_left, pow_succ]; field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left hy (show (0 : ℝ) ≤ (1 / 2) ^ (k + 1) by positivity)
    linarith
  have grow : ∀ K : ℕ, (K : ℝ) / 4 - C * (1 - (1 / 2) ^ K) ≤ ∑' n, h (1 + (1 / 2) ^ K) n := by
    intro K
    induction K with
    | zero => simpa using tsum_nonneg (h_nonneg _)
    | succ K ih =>
      have := step K
      push_cast
      rw [pow_succ] at this ⊢
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * (∑' n, h 1 n + C))
  have h1 := grow K
  have hp : (0 : ℝ) < (1 / 2) ^ K := by positivity
  have h2 : ∑' n, h (1 + (1 / 2) ^ K) n ≤ ∑' n, h 1 n :=
    (hsx (by linarith)).tsum_le_tsum (h_mono (by linarith)) hs
  nlinarith

lemma big_set (M : ℝ) : ∃ P : Finset ℕ, (∀ p ∈ P, Good p) ∧ M ≤ ∑ p ∈ P, (1 : ℝ) / p := by
  classical
  by_contra hcon
  push Not at hcon
  refine not_summable_h (summable_of_sum_le (c := M) (h_nonneg 1) fun u => ?_)
  refine le_trans (le_of_eq ?_) (hcon (u.filter Good) fun p hp => (Finset.mem_filter.1 hp).2).le
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [h, Real.rpow_neg_one]

lemma cnt (X m v : ℕ) (hm : 0 < m) :
    (X : ℝ) / m - 1 ≤ ((Finset.range X).filter (· ≡ v [MOD m])).card ∧
    (((Finset.range X).filter (· ≡ v [MOD m])).card : ℝ) ≤ X / m + 1 := by
  have hc := Nat.count_modEq_card X hm v
  rw [Nat.count_eq_card_filter_range] at hc
  rw [hc]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((X / m : ℕ) : ℝ) ≤ X / m := Nat.cast_div_le
  have h2 : (X : ℝ) / m < (X / m : ℕ) + 1 := by
    rw [div_lt_iff₀ hm']
    exact_mod_cast Nat.lt_div_mul_add hm |>.trans_eq (by ring)
  push_cast
  split_ifs <;> constructor <;> linarith

/-- Turan's bound -/
lemma turan (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (a : ℕ → ℕ) (r : ℕ)
    (hr : (r : ℝ) < ∑ p ∈ P, (1 : ℝ) / p) : ∃ K : ℝ, ∀ X : ℕ,
    (((Finset.range X).filter fun n => (P.filter fun p => n ≡ a p [MOD p]).card ≤ r).card : ℝ) *
      (∑ p ∈ P, (1 : ℝ) / p - r) ^ 2 ≤ (∑ p ∈ P, (1 : ℝ) / p) * X + K := by
  set μ := ∑ p ∈ P, (1 : ℝ) / p with hμ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨P.card + P.card ^ 2 + 2 * μ * P.card, fun X => ?_⟩
  let i : ℕ → ℕ → ℝ := fun p n => if n ≡ a p [MOD p] then 1 else 0
  have hi2 : ∀ p n, i p n * i p n = i p n := by intro p n; simp only [i]; split_ifs <;> simp
  let f : ℕ → ℝ := fun n => ∑ p ∈ P, i p n
  have hf : ∀ n, f n = ((P.filter fun p => n ≡ a p [MOD p]).card : ℝ) := by
    intro n; simp [f, i]
  have hsum : ∀ p, ∑ n ∈ Finset.range X, i p n =
      (((Finset.range X).filter (· ≡ a p [MOD p])).card : ℝ) := by intro p; simp [i]
  have hS1 : μ * X - P.card ≤ ∑ n ∈ Finset.range X, f n := by
    simp only [f]
    rw [Finset.sum_comm]
    calc μ * X - P.card = ∑ p ∈ P, ((X : ℝ) / p - 1) := by
          rw [Finset.sum_sub_distrib, hμ, Finset.sum_mul]
          simp [div_eq_mul_inv, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun p hp => by
          rw [hsum]; exact (cnt X p _ (hP p hp).pos).1
  have hpair : ∀ p ∈ P, ∀ q ∈ P, ∑ n ∈ Finset.range X, i p n * i q n ≤
      (X : ℝ) * (1 / p) * (1 / q) + 1 + if p = q then (X : ℝ) / p else 0 := by
    intro p hp q hq
    split_ifs with hpq
    · subst hpq
      simp only [hi2]
      rw [hsum]
      have := (cnt X p (a p) (hP p hp).pos).2
      have : (0 : ℝ) ≤ (X : ℝ) * (1 / p) * (1 / p) := by positivity
      linarith
    · have hco : Nat.Coprime p q := (Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq
      let z := Nat.chineseRemainder hco (a p) (a q)
      have hz : ∀ n, i p n * i q n = if n ≡ z [MOD p * q] then 1 else 0 := by
        intro n
        have : n ≡ z [MOD p * q] ↔ n ≡ a p [MOD p] ∧ n ≡ a q [MOD q] := by
          rw [← Nat.modEq_and_modEq_iff_modEq_mul hco]
          exact ⟨fun h => ⟨h.1.trans z.2.1, h.2.trans z.2.2⟩,
            fun h => ⟨h.1.trans z.2.1.symm, h.2.trans z.2.2.symm⟩⟩
        simp only [i, this]
        by_cases h1 : n ≡ a p [MOD p] <;> by_cases h2 : n ≡ a q [MOD q] <;> simp [h1, h2]
      simp only [hz]
      have := (cnt X (p * q) z (Nat.mul_pos (hP p hp).pos (hP q hq).pos)).2
      rw [Finset.sum_boole, add_zero]
      refine this.trans (le_of_eq ?_)
      push_cast
      rw [mul_assoc, one_div_mul_one_div, mul_one_div]
  have hS2 : ∑ n ∈ Finset.range X, f n ^ 2 ≤ μ ^ 2 * X + P.card ^ 2 + μ * X := by
    have : ∑ n ∈ Finset.range X, f n ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Finset.range X, i p n * i q n := by
      simp only [f, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [this]
    refine (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq).trans
      (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum, ← Finset.sum_mul]
    have e : ∑ p ∈ P, (if p ∈ P then (X : ℝ) / p else 0) = μ * X := by
      rw [hμ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [if_pos hp]; ring
    rw [e, ← hμ]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hvar : ∑ n ∈ Finset.range X, (f n - μ) ^ 2 ≤
      μ * X + (P.card + P.card ^ 2 + 2 * μ * P.card) := by
    have : ∑ n ∈ Finset.range X, (f n - μ) ^ 2 = ∑ n ∈ Finset.range X, f n ^ 2
        - 2 * μ * ∑ n ∈ Finset.range X, f n + X * μ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have : (X : ℝ) * μ ^ 2 = ∑ n ∈ Finset.range X, μ ^ 2 := by simp
      rw [this, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left hS1 (show 0 ≤ 2 * μ by positivity)
    have h2 : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
    nlinarith
  refine le_trans ?_ hvar
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.sum_le_sum fun n hn => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun n _ _ => sq_nonneg (f n - μ))
  have hn' : f n ≤ r := by rw [hf]; exact_mod_cast (Finset.mem_filter.1 hn).2
  nlinarith

lemma root {p : ℕ} (hp : Good p) : ∃ a : ℕ, p ∣ a ^ 2 + 1 := by
  have := Fact.mk hp.1
  have h3 : p % 4 ≠ 3 := by
    have h1 : ((p : ℕ) : ZMod 4) = ((1 : ℕ) : ZMod 4) := by simpa using hp.2
    have := (ZMod.natCast_eq_natCast_iff' p 1 4).1 h1
    omega
  obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.2 h3
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hy]
  ring

lemma bound (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (OMA.S_mo_180963_c2.N r x : ℝ) / x ≤ ε := by
  obtain ⟨P, hP, hM⟩ := big_set (2 * r + 1 + 8 / ε)
  have hex : ∀ p : ℕ, ∃ a : ℕ, p ∈ P → p ∣ a ^ 2 + 1 := fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨a, ha⟩ := root (hP p hp)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose a ha using hex
  set μ := ∑ p ∈ P, (1 : ℝ) / p with hμ
  have h8 : 0 < 8 / ε := by positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨K, hK⟩ := turan P (fun p hp => (hP p hp).1) a r (by rw [← hμ]; linarith)
  rw [← hμ] at hK
  have hμ0 : 0 < μ := by linarith
  obtain ⟨x₀, hx₀⟩ := exists_nat_gt (4 * (μ + K) / (μ ^ 2 * (ε / 2)))
  filter_upwards [eventually_ge_atTop (max x₀ 1)] with x hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (le_max_right _ _).trans hx
  have hx2 : (x₀ : ℝ) ≤ x := by exact_mod_cast (le_max_left _ _).trans hx
  have hsub : OMA.S_mo_180963_c2.N r x ≤ ((Finset.range (x + 1)).filter fun n =>
      (P.filter fun p => n ≡ a p [MOD p]).card ≤ r).card := by
    refine Finset.card_le_card fun n hn => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, (Finset.card_le_card fun p hp => ?_).trans hn.2⟩
    rw [Finset.mem_filter] at hp
    refine Nat.mem_primeFactors.2 ⟨(hP p hp.1).1, ?_, by positivity⟩
    exact (((hp.2.pow 2).add_right 1).dvd_iff dvd_rfl).2 (ha p hp.1)
  have h1 := hK (x + 1)
  have h2 : (OMA.S_mo_180963_c2.N r x : ℝ) * (μ / 2) ^ 2 ≤ μ * x + (μ + K) := by
    refine le_trans ?_ (h1.trans (le_of_eq (by push_cast; ring)))
    have : (OMA.S_mo_180963_c2.N r x : ℝ) ≤ _ := Nat.cast_le.2 hsub
    refine mul_le_mul this ?_ (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [div_lt_iff₀ (by positivity)] at hx₀
  have h3 : 4 * (μ + K) ≤ x * (μ ^ 2 * (ε / 2)) :=
    hx₀.le.trans (mul_le_mul_of_nonneg_right hx2 (by positivity))
  have h4 : 8 ≤ μ * ε := by
    have : 8 / ε ≤ μ := by linarith
    rwa [div_le_iff₀ hε] at this
  rw [div_le_iff₀ (by linarith)]
  have h5 : μ * x * 8 ≤ μ * x * (μ * ε) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 : (OMA.S_mo_180963_c2.N r x : ℝ) * μ ^ 2 ≤ (ε * x) * μ ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h6 (by positivity)

lemma lim (r : ℕ) : Tendsto (fun x : ℕ => (OMA.S_mo_180963_c2.N r x : ℝ) / x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨x₀, h⟩ := eventually_atTop.1 (bound r (ε / 2) (by positivity))
  refine ⟨x₀, fun x hx => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith [h x hx.le]

end SqPlusOne

theorem OMA.solution : type_of% @OMA.S_mo_180963_c2.main := by
  intro r
  refine ⟨SqPlusOne.lim r, squeeze_zero (fun x => by positivity) (fun x => ?_) (SqPlusOne.lim r)⟩
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun n hn => ?_))
    (Nat.cast_nonneg x)
  rw [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, (List.toFinset_card_le _).trans hn.2⟩
