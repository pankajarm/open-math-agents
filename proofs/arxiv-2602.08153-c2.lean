import OMAStatements.S_arxiv_2602_08153_c2
import Mathlib

namespace RankOneVW

open PowerSeries Filter Topology UpperHalfPlane

/-- evaluation of a power series at q, absolutely convergent -/
def Ev (A : PowerSeries ℂ) (q v : ℂ) : Prop :=
  Summable (fun n => ‖coeff n A * q ^ n‖) ∧ HasSum (fun n => coeff n A * q ^ n) v

lemma Ev.mul {A B : PowerSeries ℂ} {q v w : ℂ} (h : Ev A q v) (h' : Ev B q w) :
    Ev (A * B) q (v * w) := by
  have e : ∀ n, coeff n (A * B) * q ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (coeff kl.1 A * q ^ kl.1) * (coeff kl.2 B * q ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have h1 : q ^ n = q ^ kl.1 * q ^ kl.2 := by
      rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hkl]
    rw [h1]; ring
  have hs : Summable (fun n => ‖coeff n (A * B) * q ^ n‖) := by
    simp_rw [e]
    exact summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n => coeff n A * q ^ n) (g := fun n => coeff n B * q ^ n) h.1 h'.1
  refine ⟨hs, ?_⟩
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => coeff n A * q ^ n) (g := fun n => coeff n B * q ^ n) h.1 h'.1
  rw [h.2.tsum_eq, h'.2.tsum_eq] at this
  rw [this]
  simp_rw [← e]
  exact hs.of_norm.hasSum

lemma Ev.one (q : ℂ) : Ev 1 q 1 := by
  have h : (fun n => coeff n (1 : PowerSeries ℂ) * q ^ n) = fun n => if n = 0 then 1 else 0 := by
    ext n; rw [PowerSeries.coeff_one]; split_ifs with h <;> simp [h]
  constructor
  · rw [show (fun n => ‖coeff n (1 : PowerSeries ℂ) * q ^ n‖) = fun n => if n = 0 then 1 else 0 by
      ext n; rw [congrFun h n]; split_ifs <;> simp]
    exact (hasSum_ite_eq 0 1).summable
  · rw [h]; exact hasSum_ite_eq 0 1

/-- the geometric series in X^(k+1) -/
noncomputable def geo (k : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if (k + 1) ∣ n then 1 else 0

lemma Ev.geo (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) : Ev (geo k) q (1 - q ^ (k + 1))⁻¹ := by
  have hinj : Function.Injective fun j : ℕ => (k + 1) * j := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h
  have hz : ∀ n ∉ Set.range (fun j : ℕ => (k + 1) * j), coeff n (RankOneVW.geo k) * q ^ n = 0 := by
    intro n hn
    have : ¬ (k + 1) ∣ n := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
    simp [RankOneVW.geo, this]
  have hqk : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero k)
  have hc : (fun n => coeff n (RankOneVW.geo k) * q ^ n) ∘ (fun j : ℕ => (k + 1) * j) =
      fun j => (q ^ (k + 1)) ^ j := by
    ext j; simp [RankOneVW.geo, pow_mul]
  constructor
  · refine (hinj.summable_iff fun n hn => by rw [hz n hn, norm_zero]).mp ?_
    have : (fun n => ‖coeff n (RankOneVW.geo k) * q ^ n‖) ∘ (fun j : ℕ => (k + 1) * j) =
      fun j => ‖q ^ (k + 1)‖ ^ j := by
      ext j; rw [← norm_pow]; exact congrArg norm (congrFun hc j)
    rw [this]
    exact summable_geometric_of_lt_one (norm_nonneg _) hqk
  · rw [← hinj.hasSum_iff hz, hc]
    exact hasSum_geometric_of_norm_lt_one hqk

noncomputable def pr (N : ℕ) : PowerSeries ℂ := ∏ i ∈ Finset.range N, geo i

lemma Ev.pr (N : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Ev (pr N) q (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))⁻¹) := by
  induction N with
  | zero => simpa [RankOneVW.pr] using Ev.one q
  | succ N ih =>
    rw [RankOneVW.pr, Finset.prod_range_succ, Finset.prod_range_succ]
    exact ih.mul (Ev.geo N hq)

lemma coeff_pr_real (N n : ℕ) : ∃ m : ℕ, coeff n (pr N) = m := by
  induction N generalizing n with
  | zero =>
    refine ⟨if n = 0 then 1 else 0, ?_⟩
    simp [pr, PowerSeries.coeff_one]
  | succ N ih =>
    choose f hf using ih
    refine ⟨∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * (if (N + 1) ∣ kl.2 then 1 else 0), ?_⟩
    rw [pr, Finset.prod_range_succ, ← pr, PowerSeries.coeff_mul]
    push_cast
    refine Finset.sum_congr rfl fun kl _ => ?_
    rw [hf]; simp [geo]

noncomputable def cf (N n : ℕ) : ℕ := (coeff_pr_real N n).choose
lemma cf_spec (N n : ℕ) : coeff n (pr N) = cf N n := (coeff_pr_real N n).choose_spec

open scoped PowerSeries.WithPiTopology in
lemma tendsto_coeff (n : ℕ) :
    Tendsto (fun N => coeff n (pr N)) atTop (𝓝 (Fintype.card (Nat.Partition n) : ℂ)) := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℂ (fun _ => True)
  have e : (fun i : ℕ => if True then ∑' j : ℕ, (X : PowerSeries ℂ) ^ ((i + 1) * j) else 1) = geo := by
    ext i m
    rw [if_pos trivial]
    have hs : HasSum (fun j : ℕ => (X : PowerSeries ℂ) ^ ((i + 1) * j)) (geo i) := by
      rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
      intro d
      simp only [PowerSeries.coeff_X_pow, geo, PowerSeries.coeff_mk]
      by_cases hd : (i + 1) ∣ d
      · obtain ⟨j, rfl⟩ := hd
        have : (fun j' => if (i + 1) * j = (i + 1) * j' then (1 : ℂ) else 0) =
            fun j' => if j' = j then 1 else 0 := by
          ext j'; congr 1; simp [eq_comm]
        rw [this, if_pos (Dvd.intro _ rfl)]
        exact hasSum_ite_eq j 1
      · rw [if_neg hd]
        have : (fun j' => if d = (i + 1) * j' then (1 : ℂ) else 0) = fun _ => 0 := by
          ext j'; rw [if_neg]; rintro rfl; exact hd (Dvd.intro _ rfl)
        rw [this]; exact hasSum_zero
    rw [hs.tsum_eq]
  rw [e] at h
  have h2 := h.tendsto_prod_nat
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h2
  have := h2 n
  simpa [pr, Nat.Partition.restricted] using this

lemma cf_mono (n : ℕ) : Monotone fun N => cf N n := by
  refine monotone_nat_of_le_succ fun N => ?_
  have h : (cf (N + 1) n : ℂ) =
      ((∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, cf N kl.1 * (if (N + 1) ∣ kl.2 then 1 else 0) : ℕ) : ℂ) := by
    rw [← cf_spec, pr, Finset.prod_range_succ, ← pr, PowerSeries.coeff_mul]
    push_cast
    refine Finset.sum_congr rfl fun kl _ => ?_
    rw [cf_spec]; simp [geo]
  have h' := Nat.cast_injective h
  show cf N n ≤ cf (N + 1) n
  rw [h']
  refine le_trans ?_ (Finset.single_le_sum (f := fun kl : ℕ × ℕ =>
    cf N kl.1 * (if (N + 1) ∣ kl.2 then 1 else 0)) (fun _ _ => Nat.zero_le _)
    (a := (n, 0)) (by simp))
  simp

lemma cf_le (N n : ℕ) : cf N n ≤ Fintype.card (Nat.Partition n) := by
  have h := tendsto_coeff n
  simp_rw [cf_spec] at h
  have h' : Tendsto (fun N => (cf N n : ℝ)) atTop (𝓝 (Fintype.card (Nat.Partition n) : ℝ)) := by
    have := (Complex.continuous_re.tendsto _).comp h
    simpa [Function.comp_def] using this
  have hm : Monotone fun N => (cf N n : ℝ) := fun a b hab => Nat.cast_le.mpr (cf_mono n hab)
  exact_mod_cast hm.ge_of_tendsto h' N

noncomputable def P : PowerSeries ℂ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℂ)

lemma Ev.P {q : ℂ} (hq : ‖q‖ < 1) : Ev P q (∏' i : ℕ, (1 - q ^ (i + 1)))⁻¹ := by
  have key : ∀ q : ℂ, ‖q‖ < 1 → Tendsto (fun N => ∏ i ∈ Finset.range N, (1 - q ^ (i + 1))⁻¹) atTop
      (𝓝 (∏' i : ℕ, (1 - q ^ (i + 1)))⁻¹) := by
    intro q hq
    have h1 := (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
    have hne : ∏' i : ℕ, (1 - q ^ (i + 1)) ≠ 0 := by
      have h0 : ∀ i : ℕ, 1 + -(q ^ (i + 1)) ≠ 0 := by
        intro i h
        have h2 : q ^ (i + 1) = 1 := by linear_combination -h
        have h3 : ‖q ^ (i + 1)‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero i)
        rw [h2, norm_one] at h3
        exact lt_irrefl _ h3
      have := tprod_one_add_ne_zero_of_summable h0 (by
        simp_rw [norm_neg, norm_pow]
        exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq))
      simpa [sub_eq_add_neg] using this
    simpa [Finset.prod_inv_distrib] using h1.inv₀ hne
  have hsum : Summable fun n => ‖coeff n RankOneVW.P * q ^ n‖ := by
    set x : ℂ := ((‖q‖ : ℝ) : ℂ) with hx
    have hxn : ‖x‖ < 1 := by simpa [hx] using hq
    have hb := (key x hxn).norm.bddAbove_range
    obtain ⟨B, hB⟩ := hb
    refine summable_of_sum_range_le (c := B) (fun _ => norm_nonneg _) fun K => ?_
    have ht : Tendsto (fun N => ∑ n ∈ Finset.range K, ‖coeff n (RankOneVW.pr N) * q ^ n‖) atTop
        (𝓝 (∑ n ∈ Finset.range K, ‖coeff n RankOneVW.P * q ^ n‖)) := by
      refine tendsto_finsetSum _ fun n _ => ?_
      have := ((tendsto_coeff n).mul_const (q ^ n)).norm
      simpa [RankOneVW.P] using this
    refine le_of_tendsto' ht fun N => ?_
    have h1 := (Ev.pr N hxn)
    have h2 : ∀ n, ((‖coeff n (RankOneVW.pr N) * q ^ n‖ : ℝ) : ℂ) = coeff n (RankOneVW.pr N) * x ^ n := by
      intro n; rw [cf_spec]; simp [hx]
    have h3 : Summable fun n => ‖coeff n (RankOneVW.pr N) * q ^ n‖ := (Ev.pr N hq).1
    have h4 : ((∑' n, ‖coeff n (RankOneVW.pr N) * q ^ n‖ : ℝ) : ℂ) =
        ∏ i ∈ Finset.range N, (1 - x ^ (i + 1))⁻¹ := by
      rw [Complex.ofReal_tsum]; simp_rw [h2]; exact h1.2.tsum_eq
    calc _ ≤ ∑' n, ‖coeff n (RankOneVW.pr N) * q ^ n‖ := h3.sum_le_tsum _ fun _ _ => norm_nonneg _
      _ ≤ ‖((∑' n, ‖coeff n (RankOneVW.pr N) * q ^ n‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real]; exact le_abs_self _
      _ ≤ B := by rw [h4]; exact hB ⟨N, rfl⟩
  refine ⟨hsum, ?_⟩
  have hd := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun N n => coeff n (RankOneVW.pr N) * q ^ n) (g := fun n => coeff n RankOneVW.P * q ^ n) hsum
    (fun n => by simpa [RankOneVW.P] using (tendsto_coeff n).mul_const (q ^ n))
    (Eventually.of_forall fun N n => by
      rw [norm_mul, norm_mul, cf_spec]
      gcongr
      simp only [RankOneVW.P, PowerSeries.coeff_mk, Complex.norm_natCast]
      exact_mod_cast cf_le N n)
  have he : (fun N => ∑' n, coeff n (RankOneVW.pr N) * q ^ n) =
      fun N => ∏ i ∈ Finset.range N, (1 - q ^ (i + 1))⁻¹ := by
    ext N; exact (Ev.pr N hq).2.tsum_eq
  rw [he] at hd
  rw [tendsto_nhds_unique (key q hq) hd]
  exact hsum.of_norm.hasSum

open OMA.S_arxiv_2602_08153_c2

lemma coeff_cube (n : ℕ) : coeff n (P * (P * P)) = rankOneCount n := by
  have h1 : rankOneCount n = ∑ v ∈ Finset.Nat.antidiagonalTuple 3 n,
      ∏ i : Fin 3, Fintype.card (Nat.Partition (v i)) := by
    rw [rankOneCount, Fintype.card_sigma]
    simp_rw [Fintype.card_pi]
    exact Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple 3 n)
      (fun v => ∏ i : Fin 3, Fintype.card (Nat.Partition (v i)))
  rw [h1, PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_mul, Finset.mul_sum]
  rw [Finset.sum_sigma']
  push_cast
  refine Finset.sum_nbij' (fun x => ![x.1.1, x.2.1, x.2.2])
    (fun v => ⟨(v 0, v 1 + v 2), (v 1, v 2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.Nat.mem_antidiagonalTuple]
    simp [Fin.sum_univ_three]; omega
  · intro v hv
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three] at hv
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
    exact ⟨by rw [← hv]; ring, trivial⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨-, rfl⟩ := hx
    simp
  · intro v hv
    ext i; fin_cases i <;> simp
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hx
    simp [Fin.prod_univ_three, P, mul_assoc]
    rfl

lemma series (τ : ℍ) : Summable (fun n => ‖rankOneTerm τ n‖) ∧
    rankOneSeries τ = (ModularForm.eta τ ^ 3)⁻¹ := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ) with hq
  have hq1 : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  set c : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ * (-1 / 8)) with hc
  have h := (Ev.P hq1).mul ((Ev.P hq1).mul (Ev.P hq1))
  have e : ∀ n, rankOneTerm τ n = coeff n (P * (P * P)) * q ^ n * c := by
    intro n
    rw [coeff_cube, rankOneTerm, hq, hc, ← Complex.exp_nat_mul, mul_assoc (rankOneCount n : ℂ) _ _,
      ← Complex.exp_add]
    congr 2; ring
  have hs : Summable (fun n => ‖rankOneTerm τ n‖) := by
    simp_rw [e, norm_mul _ c]; exact h.1.mul_right _
  refine ⟨hs, ?_⟩
  have h2 := h.2.mul_right c
  simp_rw [← e] at h2
  rw [rankOneSeries, h2.tsum_eq, ModularForm.eta]
  have h3 : ∏' n : ℕ, (1 - ModularForm.eta_q n τ) = ∏' i : ℕ, (1 - q ^ (i + 1)) := by
    congr 1; ext n; rw [ModularForm.eta_q_eq_pow]
  rw [h3, mul_pow, mul_inv]
  have h4 : ((Function.Periodic.qParam 24 (τ : ℂ)) ^ 3)⁻¹ = c := by
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_neg, hc]
    congr 1; push_cast; ring
  rw [h4]; ring

lemma disc (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : ℍ) :
    ModularForm.eta (γ • τ : ℍ) ^ 24 =
      ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 12 * ModularForm.eta τ ^ 24 := by
  have h := congrFun (SlashInvariantForm.slash_action_generators_SL2Z ModularForm.discriminant_S_invariant
    ModularForm.discriminant_T_invariant γ) τ
  rw [ModularForm.SL_slash_apply] at h
  have hd : UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * τ + γ 1 1 := by
    simp [UpperHalfPlane.denom]
  have hne := UpperHalfPlane.denom_ne_zero γ τ
  rw [hd] at h hne
  simp only [ModularForm.discriminant] at h
  rw [← h, zpow_neg]
  field_simp

end RankOneVW

open RankOneVW OMA.S_arxiv_2602_08153_c2 UpperHalfPlane Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_08153_c2.main := by
  have hser : ∀ τ : ℍ, rankOneSeries τ = (ModularForm.eta τ ^ 3)⁻¹ := fun τ => (series τ).2
  have heta : ∀ τ : ℍ, ModularForm.eta τ ≠ 0 := fun τ => ModularForm.eta_ne_zero τ.2
  have hdiff : DifferentiableOn ℂ rankOneSeries {z | 0 < z.im} := by
    have h : DifferentiableOn ℂ (fun z => (ModularForm.eta z ^ 3)⁻¹) {z | 0 < z.im} := by
      intro z hz
      have h1 := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (z := z) hz
      exact ((h1.pow 3).inv (pow_ne_zero 3 (ModularForm.eta_ne_zero hz))).differentiableWithinAt
    exact h.congr fun z hz => hser ⟨z, hz⟩
  refine ⟨fun τ => (series τ).1, hser, hdiff, fun γ => ?_⟩
  have hcont : Continuous fun τ : ℍ => rankOneSeries τ := by
    exact hdiff.continuousOn.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.2
  have hne : ∀ τ : ℍ, rankOneSeries τ ≠ 0 := fun τ => by
    rw [hser]; exact inv_ne_zero (pow_ne_zero 3 (heta τ))
  set w : ℍ → ℂ := fun τ => (γ 1 0 : ℂ) * τ + γ 1 1 with hw
  have hwne : ∀ τ, w τ ≠ 0 := fun τ => by
    have := UpperHalfPlane.denom_ne_zero γ τ
    simpa [UpperHalfPlane.denom, hw] using this
  have hwc : Continuous w := by
    have := UpperHalfPlane.continuous_coe
    fun_prop
  have hwp : Continuous fun τ => w τ ^ (-3 / 2 : ℂ) := by
    by_cases hc : γ 1 0 = 0
    · have : (fun τ => w τ ^ (-3 / 2 : ℂ)) = fun _ => (γ 1 1 : ℂ) ^ (-3 / 2 : ℂ) := by
        ext τ; simp [hw, hc]
      rw [this]; exact continuous_const
    · refine continuous_iff_continuousAt.mpr fun τ => ?_
      refine hwc.continuousAt.cpow continuousAt_const (Or.inr ?_)
      have h1 : (w τ).im = (γ 1 0 : ℝ) * τ.im := by simp [hw]
      rw [h1]
      exact mul_ne_zero (by exact_mod_cast hc) τ.im_pos.ne'
  have hwpne : ∀ τ, w τ ^ (-3 / 2 : ℂ) ≠ 0 := fun τ => by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hwne τ h.1
  set g : ℍ → ℂ := fun τ => rankOneSeries (γ • τ : ℍ) / (w τ ^ (-3 / 2 : ℂ) * rankOneSeries τ) with hg
  have hgc : Continuous g := by
    refine Continuous.div ?_ (hwp.mul hcont) fun τ => mul_ne_zero (hwpne τ) (hne τ)
    exact hcont.comp (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ γ))
  have hg8 : ∀ τ, g τ ^ 8 = 1 := by
    intro τ
    have h1 := disc γ τ
    have h2 : (w τ ^ (-3 / 2 : ℂ)) ^ 8 = (w τ ^ 12)⁻¹ := by
      rw [← Complex.cpow_mul_nat]
      rw [show (-3 / 2 : ℂ) * (8 : ℕ) = ((-12 : ℤ) : ℂ) by push_cast; norm_num, Complex.cpow_intCast]
      rw [zpow_neg]; norm_cast
    have h3 := heta τ
    have h4 := heta (γ • τ)
    have h5 := hwne τ
    simp only [hg]
    rw [div_pow, mul_pow, h2, hser, hser, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    change ModularForm.eta (γ • τ : ℍ) ^ 24 = w τ ^ 12 * ModularForm.eta τ ^ 24 at h1
    norm_num only
    rw [h1]
    field_simp
  have hfin : ({z : ℂ | z ^ 8 = 1}).Finite := by
    have : {z : ℂ | z ^ 8 = 1} ⊆ ↑(Polynomial.nthRootsFinset 8 (1 : ℂ)) := fun z hz => by
      simpa [Polynomial.mem_nthRootsFinset] using hz
    exact (Finset.finite_toSet _).subset this
  obtain ⟨ε, hε, hE⟩ := isPreconnected_univ.eqOn_const_of_mapsTo hfin.isDiscrete
    (hgc.continuousOn (s := Set.univ)) (fun τ _ => hg8 τ) ⟨1, by simp⟩
  refine ⟨ε, hε, fun τ => ?_⟩
  have h1 : g τ = ε := hE (Set.mem_univ τ)
  have h2 := mul_ne_zero (hwpne τ) (hne τ)
  rw [← h1, mul_assoc]
  simp only [hg]
  exact (div_mul_cancel₀ _ h2).symm
