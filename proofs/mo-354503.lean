import OMAStatements.S_mo_354503
import Mathlib

namespace OMA.W281

/-- binomial coefficients of (1-x)^(-s) -/
noncomputable def Bc (s : ℝ) (n : ℕ) : ℝ := Ring.choose (s + n - 1) n

theorem Bc_zero (s : ℝ) : Bc s 0 = 1 := by simp [Bc]

theorem Bc_rec (s : ℝ) (n : ℕ) : ((n : ℝ) + 1) * Bc s (n + 1) = Bc s n * (s + n) := by
  have key : ∀ m : ℕ, (m.factorial : ℝ) * Bc s m = (ascPochhammer ℝ m).eval s := by
    intro m
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer s m
    rw [Ring.multichoose_eq, nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
    simpa [Bc] using h
  have h1 := key (n + 1)
  have h0 := key n
  rw [ascPochhammer_succ_eval, ← h0, Nat.factorial_succ] at h1
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  push_cast at h1
  have : (n.factorial : ℝ) * (((n : ℝ) + 1) * Bc s (n + 1)) =
      (n.factorial : ℝ) * (Bc s n * (s + n)) := by linear_combination h1
  exact mul_left_cancel₀ hf.ne' this

theorem concave_aux (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + t * ((2 : ℝ) ^ a - 1) ≤ (1 + t) ^ a := by
  have h := (Real.strictConcaveOn_rpow ha0 ha1).concaveOn.2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show (2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (show 0 ≤ 1 - t by linarith) ht0 (show 1 - t + t = 1 by ring)
  simp only [smul_eq_mul, Real.one_rpow] at h
  have e : (1 - t) * 1 + t * 2 = 1 + t := by ring
  rw [e] at h
  linarith

theorem concave_strict (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    1 + (1 / 2) * ((2 : ℝ) ^ a - 1) < (3 / 2) ^ a := by
  have h := (Real.strictConcaveOn_rpow ha0 ha1).2
    (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show (2 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at h
  have e : (1 / 2 : ℝ) * 1 + 1 / 2 * 2 = 3 / 2 := by norm_num
  rw [e] at h
  linarith

theorem Bc_bound (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    0 ≤ Bc ((2 : ℝ) ^ a) n ∧ Bc ((2 : ℝ) ^ a) n ≤ ((n : ℝ) + 1) ^ a := by
  have hs : 1 ≤ (2 : ℝ) ^ a := Real.one_le_rpow (by norm_num) ha0.le
  induction n with
  | zero => simp [Bc_zero]
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ih
    have hr := Bc_rec ((2 : ℝ) ^ a) n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsn : 0 ≤ (2 : ℝ) ^ a + n := by positivity
    -- key inequality
    set t : ℝ := 1 / ((n : ℝ) + 1) with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc := concave_aux a ha0 ha1 t ht0 ht1
    have hmul : ((n : ℝ) + 1) * (1 + t) = ((n + 1 : ℕ) : ℝ) + 1 := by
      rw [ht]; push_cast; field_simp
    have hpow : (((n + 1 : ℕ) : ℝ) + 1) ^ a = ((n : ℝ) + 1) ^ a * (1 + t) ^ a := by
      rw [← hmul, Real.mul_rpow hn.le (by linarith)]
    have hkey : ((n : ℝ) + 1) ^ a * ((2 : ℝ) ^ a + n) ≤
        ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) ^ a := by
      rw [hpow]
      have hp : 0 ≤ ((n : ℝ) + 1) ^ a := by positivity
      have h2 : (2 : ℝ) ^ a + n ≤ ((n : ℝ) + 1) * (1 + t) ^ a := by
        have : ((n : ℝ) + 1) * (1 + t * ((2 : ℝ) ^ a - 1)) = (2 : ℝ) ^ a + n := by
          rw [ht]; field_simp; ring
        rw [← this]; exact mul_le_mul_of_nonneg_left hc hn.le
      calc ((n : ℝ) + 1) ^ a * ((2 : ℝ) ^ a + n)
          ≤ ((n : ℝ) + 1) ^ a * (((n : ℝ) + 1) * (1 + t) ^ a) :=
            mul_le_mul_of_nonneg_left h2 hp
        _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ a * (1 + t) ^ a) := by ring
    constructor
    · have : 0 ≤ ((n : ℝ) + 1) * Bc ((2 : ℝ) ^ a) (n + 1) := by rw [hr]; positivity
      exact (mul_nonneg_iff_of_pos_left hn).1 this
    · have h3 : ((n : ℝ) + 1) * Bc ((2 : ℝ) ^ a) (n + 1) ≤
          ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) ^ a := by
        rw [hr]
        calc Bc ((2 : ℝ) ^ a) n * ((2 : ℝ) ^ a + n) ≤ ((n : ℝ) + 1) ^ a * ((2 : ℝ) ^ a + n) :=
              mul_le_mul_of_nonneg_right h1 hsn
          _ ≤ _ := hkey
      exact le_of_mul_le_mul_left h3 hn

theorem summable_lin_geom (r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr)
  have h2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr
  convert h1.add h2 using 1
  ext n; ring

theorem Bc_one (a : ℝ) : Bc a 1 = a := by
  have h := Bc_rec a 0
  simpa [Bc_zero] using h

theorem Bc_two (a : ℝ) : Bc a 2 = a * (a + 1) / 2 := by
  have h := Bc_rec a 1
  rw [Bc_one] at h
  push_cast at h
  linarith

theorem factor_bounds (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) (hx0 : 0 < x)
    (hx : x ≤ 1 / 2) :
    1 < (1 - x) ^ ((2 : ℝ) ^ a) * ∑' k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k ∧
    (1 - x) ^ ((2 : ℝ) ^ a) * ∑' k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k - 1 ≤
      4 * (∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2) ^ n) * x ^ 2 := by
  set s : ℝ := (2 : ℝ) ^ a with hsdef
  have hx1 : x < 1 := by linarith
  have hB : HasSum (fun n : ℕ => Bc s n * x ^ n) (1 / (1 - x) ^ s) := by
    have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero s).hasSum (y := x)
      (by
        rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
        have : ‖x‖₊ < 1 := by
          rw [← NNReal.coe_lt_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
        exact_mod_cast this)
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at h
    exact h
  have hcn : ∀ n : ℕ, ((n : ℝ) + 1) ^ a ≤ (n : ℝ) + 1 := by
    intro n
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    calc ((n : ℝ) + 1) ^ a ≤ ((n : ℝ) + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 ha1.le
      _ = (n : ℝ) + 1 := Real.rpow_one _
  have hcS : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ a * x ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_lin_geom x hx0.le hx1)
    exact mul_le_mul_of_nonneg_right (hcn n) (by positivity)
  have hle : ∀ n : ℕ, Bc s n * x ^ n ≤ ((n : ℝ) + 1) ^ a * x ^ n := fun n =>
    mul_le_mul_of_nonneg_right (Bc_bound a ha0 ha1 n).2 (by positivity)
  have hlt2 : Bc s 2 * x ^ 2 < ((2 : ℕ) + 1 : ℝ) ^ a * x ^ 2 := by
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    rw [Bc_two]
    have h3 : ((2 : ℕ) + 1 : ℝ) ^ a = (2 : ℝ) ^ a * (3 / 2) ^ a := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    rw [h3]
    have hc := concave_strict a ha0 ha1
    have hs1 : 1 ≤ s := Real.one_le_rpow (by norm_num) ha0.le
    rw [← hsdef]
    have : s * (s + 1) / 2 = s * (1 + 1 / 2 * (s - 1)) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_left hc (by linarith)
  have hlt := hasSum_lt hle hlt2 hB hcS.hasSum
  have hpos : 0 < (1 - x) ^ s := Real.rpow_pos_of_pos (by linarith) s
  have hone : (1 - x) ^ s * (1 / (1 - x) ^ s) = 1 := by field_simp
  constructor
  · calc (1 : ℝ) = (1 - x) ^ s * (1 / (1 - x) ^ s) := hone.symm
      _ < _ := mul_lt_mul_of_pos_left hlt hpos
  · -- upper bound
    set T := ∑' k : ℕ, ((k : ℝ) + 1) ^ a * x ^ k with hT
    have hle1 : (1 - x) ^ s ≤ 1 := Real.rpow_le_one (by linarith) (by linarith)
      (by positivity)
    have hdiff : HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ a * x ^ n - Bc s n * x ^ n)
        (T - 1 / (1 - x) ^ s) := hcS.hasSum.sub hB
    have hG : HasSum (fun n : ℕ => 4 * x ^ 2 * (((n : ℝ) + 1) * (1 / 2) ^ n))
        (4 * x ^ 2 * ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2) ^ n) :=
      (summable_lin_geom (1 / 2) (by norm_num) (by norm_num)).hasSum.mul_left _
    have hterm : ∀ n : ℕ, ((n : ℝ) + 1) ^ a * x ^ n - Bc s n * x ^ n ≤
        4 * x ^ 2 * (((n : ℝ) + 1) * (1 / 2) ^ n) := by
      intro n
      match n with
      | 0 => simp [Bc_zero]; positivity
      | 1 =>
        simp only [Nat.cast_one, Bc_one, pow_one]
        have : (1 + 1 : ℝ) ^ a = s := by norm_num [hsdef]
        rw [this, sub_self]; positivity
      | m + 2 =>
        have hB0 := (Bc_bound a ha0 ha1 (m + 2)).1
        have h1 : ((((m + 2 : ℕ) : ℝ)) + 1) ^ a * x ^ (m + 2) ≤
            (((m + 2 : ℕ) : ℝ) + 1) * (x ^ 2 * (1 / 2) ^ m) := by
          refine mul_le_mul (hcn _) ?_ (by positivity) (by positivity)
          rw [pow_add, mul_comm]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx m) (by positivity)
        have h2 : 0 ≤ Bc s (m + 2) * x ^ (m + 2) := by positivity
        have h3 : (((m + 2 : ℕ) : ℝ) + 1) * (x ^ 2 * (1 / 2) ^ m) =
            4 * x ^ 2 * ((((m + 2 : ℕ) : ℝ) + 1) * (1 / 2) ^ (m + 2)) := by
          rw [pow_add]; ring
        linarith
    have hsum := hasSum_le hterm hdiff hG
    have : (1 - x) ^ s * T - 1 = (1 - x) ^ s * (T - 1 / (1 - x) ^ s) := by
      rw [mul_sub, hone]
    have hTnn : 0 ≤ T - 1 / (1 - x) ^ s := by linarith
    rw [this]
    calc (1 - x) ^ s * (T - 1 / (1 - x) ^ s) ≤ 1 * (T - 1 / (1 - x) ^ s) :=
          mul_le_mul_of_nonneg_right hle1 hTnn
      _ ≤ _ := by linarith

end OMA.W281

theorem OMA.solution : type_of% @OMA.S_mo_354503.main := by
  intro a ha0 ha1
  set M : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * (1 / 2) ^ n with hM
  have hxp : ∀ p : Nat.Primes, 0 < (((p : ℕ) : ℝ))⁻¹ ∧ (((p : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
    intro p
    have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    refine ⟨by positivity, ?_⟩
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2
  have hfac : ∀ p : Nat.Primes, OMA.S_mo_354503.eulerFactor a p =
      (1 - (((p : ℕ) : ℝ))⁻¹) ^ ((2 : ℝ) ^ a) *
        ∑' k : ℕ, ((k : ℝ) + 1) ^ a * ((((p : ℕ) : ℝ))⁻¹) ^ k := by
    intro p
    unfold OMA.S_mo_354503.eulerFactor
    congr 1
    refine tsum_congr fun k => ?_
    rw [div_eq_mul_inv, inv_pow]
  have hb : ∀ p : Nat.Primes, 1 < OMA.S_mo_354503.eulerFactor a p ∧
      OMA.S_mo_354503.eulerFactor a p - 1 ≤ 4 * M * ((((p : ℕ) : ℝ))⁻¹) ^ 2 := by
    intro p
    rw [hfac p]
    exact OMA.W281.factor_bounds a ha0 ha1 _ (hxp p).1 (hxp p).2
  have hpos : ∀ p : Nat.Primes, 0 < OMA.S_mo_354503.eulerFactor a p := fun p =>
    lt_trans one_pos (hb p).1
  have hS2 : Summable (fun p : Nat.Primes => 4 * M * ((((p : ℕ) : ℝ))⁻¹) ^ 2) := by
    have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.2 (by norm_num)
    have h' := h.comp_injective (i := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective
    refine (h'.mul_left (4 * M)).congr fun p => ?_
    simp [Function.comp, inv_pow]
  have hlogS : Summable (fun p : Nat.Primes => Real.log (OMA.S_mo_354503.eulerFactor a p)) := by
    refine Summable.of_nonneg_of_le (fun p => Real.log_nonneg (hb p).1.le) (fun p => ?_) hS2
    exact (Real.log_le_sub_one_of_pos (hpos p)).trans (hb p).2
  have hmult : Multipliable (OMA.S_mo_354503.eulerFactor a) :=
    Real.multipliable_of_summable_log hpos hlogS
  refine ⟨hmult, ?_⟩
  have hG : 0 < Real.Gamma ((2 : ℝ) ^ a) := Real.Gamma_pos_of_pos (by positivity)
  have hT : 0 < ∑' p : Nat.Primes, Real.log (OMA.S_mo_354503.eulerFactor a p) :=
    hlogS.tsum_pos (fun p => Real.log_nonneg (hb p).1.le) ⟨2, Nat.prime_two⟩
      (Real.log_pos (hb _).1)
  have hP : 1 < ∏' p : Nat.Primes, OMA.S_mo_354503.eulerFactor a p := by
    rw [← Real.rexp_tsum_eq_tprod hpos hlogS]
    exact Real.one_lt_exp_iff.2 hT
  unfold OMA.S_mo_354503.divisorMomentConstant
  exact lt_mul_of_one_lt_right (inv_pos.2 hG) hP
