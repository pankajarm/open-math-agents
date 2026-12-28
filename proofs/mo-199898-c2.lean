import OMAStatements.S_mo_199898_c2
import Mathlib.Tactic

namespace MO199898c2

noncomputable def rt (a : ℕ → ℝ) (s : ℝ) (m : ℕ) : ℝ := if m = 0 then 0 else a m / (m : ℝ) ^ s

noncomputable def aP : ℕ → ℝ := fun m => if m.Prime then 1 else 0

noncomputable def fF : ℕ → ℕ → ℝ := fun n _ => if n = 0 then 1 else 0

noncomputable def gG : ℕ → ℕ → ℝ := fun n m => if n = 0 then 1 + aP m else 0

noncomputable def Zr (s : ℝ) : ℝ := ∑' m, rt (fun _ => 1) s m

noncomputable def Pr (s : ℝ) : ℝ := ∑' m, rt aP s m

lemma term_eq (a : ℕ → ℝ) (s : ℝ) (m : ℕ) :
    LSeries.term (fun m => (a m : ℂ)) (s : ℂ) m = ((rt a s m : ℝ) : ℂ) := by
  unfold rt
  rw [LSeries.term_def]
  split_ifs with h
  · simp
  · push_cast
    rw [Complex.ofReal_cpow (Nat.cast_nonneg m)]
    simp

lemma LS_eq (a : ℕ → ℝ) (s : ℝ) :
    LSeries (fun m => (a m : ℂ)) (s : ℂ) = ((∑' m, rt a s m : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  unfold LSeries
  exact tsum_congr (fun m => term_eq a s m)

lemma summ (a : ℕ → ℝ) (s : ℝ) :
    LSeriesSummable (fun m => (a m : ℂ)) (s : ℂ) ↔ Summable (rt a s) := by
  unfold LSeriesSummable
  rw [← Complex.summable_ofReal]
  have : LSeries.term (fun m => (a m : ℂ)) (s : ℂ) = fun m => ((rt a s m : ℝ) : ℂ) :=
    funext (fun m => term_eq a s m)
  rw [this]

lemma one_fun : (fun _ : ℕ => (((1 : ℝ)) : ℂ)) = (1 : ℕ → ℂ) := by
  funext m; simp

lemma fF_zero : (fun m : ℕ => ((fF 0 m : ℝ) : ℂ)) = (1 : ℕ → ℂ) := by
  funext m; simp [fF]

lemma fF_succ {n : ℕ} (hn : n ≠ 0) : (fun m : ℕ => ((fF n m : ℝ) : ℂ)) = (0 : ℕ → ℂ) := by
  funext m; simp [fF, hn]

lemma gG_succ {n : ℕ} (hn : n ≠ 0) : (fun m : ℕ => ((gG n m : ℝ) : ℂ)) = (0 : ℕ → ℂ) := by
  funext m; simp [gG, hn]

lemma gG_zero : gG 0 = fun m => 1 + aP m := by
  funext m; simp [gG]

lemma aP_nonneg (m : ℕ) : 0 ≤ aP m := by
  unfold aP; split_ifs <;> norm_num

lemma aP_le (m : ℕ) : aP m ≤ 1 := by
  unfold aP; split_ifs <;> norm_num

lemma rt_nonneg {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (s : ℝ) (m : ℕ) : 0 ≤ rt a s m := by
  unfold rt; split_ifs
  · exact le_rfl
  · exact div_nonneg (ha m) (Real.rpow_nonneg (Nat.cast_nonneg m) s)

lemma rt_mono {a b : ℕ → ℝ} (hab : ∀ m, a m ≤ b m) (s : ℝ) (m : ℕ) : rt a s m ≤ rt b s m := by
  unfold rt; split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (hab m) (Real.rpow_nonneg (Nat.cast_nonneg m) s)

lemma rt_add (a b : ℕ → ℝ) (s : ℝ) (m : ℕ) :
    rt (fun m => a m + b m) s m = rt a s m + rt b s m := by
  unfold rt; split_ifs
  · simp
  · ring

lemma summ_one {s : ℝ} (hs : 1 < s) : Summable (rt (fun _ => 1) s) := by
  rw [← summ, one_fun, LSeriesSummable_one_iff]
  simpa using hs

lemma one_lt_of_summ {s : ℝ} (h : LSeriesSummable (fun m => ((fF 0 m : ℝ) : ℂ)) (s : ℂ)) : 1 < s := by
  rw [fF_zero, LSeriesSummable_one_iff] at h
  simpa using h

lemma summ_P {s : ℝ} (hs : 1 < s) : Summable (rt aP s) :=
  Summable.of_nonneg_of_le (rt_nonneg aP_nonneg s) (rt_mono aP_le s) (summ_one hs)

lemma zeta_eq {s : ℝ} (hs : 1 < s) : riemannZeta (s : ℂ) = ((Zr s : ℝ) : ℂ) := by
  rw [← LSeries_one_eq_riemannZeta (by simpa using hs), ← one_fun]
  exact LS_eq _ s

lemma LSg_eq {s : ℝ} (hs : 1 < s) :
    LSeries (fun m => ((gG 0 m : ℝ) : ℂ)) (s : ℂ) = ((Zr s + Pr s : ℝ) : ℂ) := by
  rw [LS_eq, gG_zero]
  congr 1
  unfold Zr Pr
  rw [← (summ_one hs).tsum_add (summ_P hs)]
  exact tsum_congr (fun m => rt_add _ _ s m)

lemma Pr_nonneg (s : ℝ) : 0 ≤ Pr s := tsum_nonneg (rt_nonneg aP_nonneg s)

lemma Pr_le_Zr {s : ℝ} (hs : 1 < s) : Pr s ≤ Zr s :=
  (summ_P hs).tsum_le_tsum (rt_mono aP_le s) (summ_one hs)

lemma summable_all {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    LSeriesSummable (fun m => ((fF n m : ℝ) : ℂ)) s ∧
      LSeriesSummable (fun m => ((gG n m : ℝ) : ℂ)) s := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨?_, ?_⟩
    · rw [fF_zero, LSeriesSummable_one_iff]; exact hs
    · refine LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun m _ => ?_) hs
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by rw [gG_zero]; linarith [aP_nonneg m])]
      rw [gG_zero]; linarith [aP_le m]
  · rw [fF_succ hn, gG_succ hn]
    exact ⟨LSeriesSummable_zero, LSeriesSummable_zero⟩

lemma equiv_fg : OMA.S_mo_199898_c2.Equivalent fF gG := by
  refine ⟨2, by norm_num, fun s hall n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hs : 1 < s := one_lt_of_summ (hall 0).1
    rw [LSg_eq hs, fF_zero, LSeries_one_eq_riemannZeta (by simpa using hs), zeta_eq hs]
    simp only [Complex.ofReal_re]
    have hP := Pr_nonneg s
    have hPZ := Pr_le_Zr hs
    have h1 : (2 : ℝ) ^ (-1 - s) ≤ 2 ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (1 : ℝ) ≤ 2 ^ (1 + s) := Real.one_le_rpow (by norm_num) (by linarith)
    have h0 : (0 : ℝ) ≤ 2 ^ (-1 - s) := Real.rpow_nonneg (by norm_num) _
    rw [Real.rpow_neg_one] at h1
    constructor
    · nlinarith
    · nlinarith
  · rw [fF_succ hn, gG_succ hn]
    simp

lemma prod_eq (h : ℕ → ℕ → ℝ) (hh : ∀ n, n ≠ 0 → (fun m : ℕ => ((h n m : ℝ) : ℂ)) = (0 : ℕ → ℂ))
    (s : ℂ) : OMA.S_mo_199898_c2.product h s = 1 + LSeries (fun m => ((h 0 m : ℝ) : ℂ)) s := by
  unfold OMA.S_mo_199898_c2.product
  refine tprod_eq_mulSingle 0 (fun n hn => ?_)
  rw [hh n hn]
  simp

lemma isGLB_f : IsGLB {α : ℝ | OMA.S_mo_199898_c2.ProductConvergesOn fF α} 1 := by
  constructor
  · intro α hα
    by_contra hlt
    rw [not_le] at hlt
    have h := (hα (((α + 1) / 2 : ℝ) : ℂ) (by simp; linarith)).1 0
    have := one_lt_of_summ h
    linarith
  · intro b hb
    refine hb (fun s hs => ⟨fun n => (summable_all hs n).1, ?_⟩)
    refine multipliable_of_ne_finset_one (s := {0}) (fun n hn => ?_)
    have hn' : n ≠ 0 := by simpa using hn
    rw [fF_succ hn']
    simp

lemma zeta_mero : MeromorphicAt riemannZeta 1 := by
  refine ⟨2, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have := differentiableAt_riemannZeta hz
    fun_prop
  · rw [← continuousWithinAt_compl_self]
    have h := riemannZeta_residue_one
    have h2 : Filter.Tendsto (fun s : ℂ => s - 1) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
      have : Filter.Tendsto (fun s : ℂ => s - 1) (nhds 1) (nhds (1 - 1)) :=
        (continuous_id.sub continuous_const).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := h2.mul h
    unfold ContinuousWithinAt
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul]
    rw [zero_mul] at h3
    refine h3.congr (fun z => ?_)
    simp only [smul_eq_mul]
    ring

lemma cont_f : OMA.S_mo_199898_c2.ContinuesPast fF 1 := by
  refine ⟨1, one_pos, fun z => 1 + riemannZeta z, ?_, ?_⟩
  · intro z hz
    refine (MeromorphicAt.const 1 z).add ?_
    by_cases h1 : z = 1
    · rw [h1]; exact zeta_mero
    · have : AnalyticAt ℂ riemannZeta z := by
        refine DifferentiableOn.analyticAt (s := {1}ᶜ) ?_ (isOpen_compl_singleton.mem_nhds h1)
        intro w hw
        exact (differentiableAt_riemannZeta hw).differentiableWithinAt
      exact this.meromorphicAt
  · intro s hs
    rw [prod_eq fF (fun n hn => fF_succ hn), fF_zero, LSeries_one_eq_riemannZeta hs]

lemma rt_aP_one : rt aP 1 = Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) := by
  funext m
  unfold rt aP Set.indicator
  by_cases hm : m.Prime
  · have h0 : m ≠ 0 := hm.ne_zero
    simp [hm, h0]
  · simp [hm]

lemma rt_cont (m : ℕ) : ContinuousAt (fun s : ℝ => rt aP s m) 1 := by
  unfold rt
  by_cases hm : m = 0
  · simp only [hm, if_true]; exact continuousAt_const
  · simp only [hm, if_false]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    refine ContinuousAt.div continuousAt_const (Real.continuousAt_const_rpow hm') ?_
    rw [Real.rpow_one]; exact hm'

lemma not_bdd (M ε : ℝ) (hε : 0 < ε) (h : ∀ s : ℝ, 1 < s → s < 1 + ε → Pr s ≤ M) : False := by
  apply not_summable_one_div_on_primes
  rw [← rt_aP_one]
  refine summable_of_sum_le (c := M) (rt_nonneg aP_nonneg 1) (fun S => ?_)
  have hc : Filter.Tendsto (fun s : ℝ => ∑ m ∈ S, rt aP s m) (nhdsWithin 1 (Set.Ioi 1))
      (nhds (∑ m ∈ S, rt aP 1 m)) :=
    (tendsto_finsetSum S (fun m _ => (rt_cont m))).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + ε by linarith)] with s hs
  exact ((summ_P hs.1).sum_le_tsum S (fun m _ => rt_nonneg aP_nonneg s m)).trans (h s hs.1 hs.2)

lemma prime_x {s : ℝ} (hs : 1 < s) (p : Nat.Primes) :
    0 < (((p : ℕ) : ℝ) ^ s)⁻¹ ∧ (((p : ℕ) : ℝ) ^ s)⁻¹ ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have h3 : ((p : ℕ) : ℝ) ^ (1 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
  rw [Real.rpow_one] at h3
  have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ s := by linarith
  refine ⟨inv_pos.mpr hpos, ?_⟩
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma Pr_primes (s : ℝ) : Pr s = ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ s)⁻¹ := by
  have h1 : rt aP s = Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := by
    funext m
    unfold rt aP Set.indicator
    by_cases hm : m.Prime
    · have h0 : m ≠ 0 := hm.ne_zero
      simp [hm, h0]
    · simp [hm]
  unfold Pr
  rw [h1]
  exact (tsum_subtype {p : ℕ | p.Prime} (fun n : ℕ => ((n : ℝ) ^ s)⁻¹)).symm

lemma summ_primes {s : ℝ} (hs : 1 < s) : Summable (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ s)⁻¹) := by
  have h1 : rt aP s = Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) := by
    funext m
    unfold rt aP Set.indicator
    by_cases hm : m.Prime
    · have h0 : m ≠ 0 := hm.ne_zero
      simp [hm, h0]
    · simp [hm]
  have h2 := summ_P hs
  rw [h1] at h2
  exact (summable_subtype_iff_indicator (s := {p : ℕ | p.Prime})).mpr h2

lemma exp_Pr_le {s : ℝ} (hs : 1 < s) : Real.exp (Pr s) ≤ Zr s := by
  have E := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) (by simpa using hs)
  have hterm : ∀ p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ))) =
      ((-Real.log (1 - (((p : ℕ) : ℝ) ^ s)⁻¹) : ℝ) : ℂ) := by
    intro p
    have hx := prime_x hs p
    rw [Complex.cpow_neg]
    have : (1 : ℂ) - ((((p : ℕ) : ℂ)) ^ (s : ℂ))⁻¹ = ((1 - (((p : ℕ) : ℝ) ^ s)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg _),
        Complex.ofReal_one, Complex.ofReal_natCast]
    rw [this, ← Complex.ofReal_log (by linarith [hx.2]), Complex.ofReal_neg]
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, ← Complex.ofReal_exp, zeta_eq hs] at E
  have E' : Real.exp (∑' p : Nat.Primes, -Real.log (1 - (((p : ℕ) : ℝ) ^ s)⁻¹)) = Zr s :=
    Complex.ofReal_injective E
  rw [← E', Pr_primes]
  apply Real.exp_le_exp.mpr
  have hlow : ∀ p : Nat.Primes, (((p : ℕ) : ℝ) ^ s)⁻¹ ≤ -Real.log (1 - (((p : ℕ) : ℝ) ^ s)⁻¹) := by
    intro p
    have hx := prime_x hs p
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - (((p : ℕ) : ℝ) ^ s)⁻¹ by linarith [hx.2])
    linarith
  have hup : ∀ p : Nat.Primes, -Real.log (1 - (((p : ℕ) : ℝ) ^ s)⁻¹) ≤ 2 * (((p : ℕ) : ℝ) ^ s)⁻¹ := by
    intro p
    have hx := prime_x hs p
    have hpos : (0 : ℝ) < 1 - (((p : ℕ) : ℝ) ^ s)⁻¹ := by linarith [hx.2]
    rw [← Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    have h2 : (1 - (((p : ℕ) : ℝ) ^ s)⁻¹)⁻¹ ≤ 1 + 2 * (((p : ℕ) : ℝ) ^ s)⁻¹ := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [hx.1, hx.2]
    linarith
  have hsum : Summable (fun p : Nat.Primes => -Real.log (1 - (((p : ℕ) : ℝ) ^ s)⁻¹)) :=
    Summable.of_nonneg_of_le (fun p => le_trans (prime_x hs p).1.le (hlow p)) hup
      ((summ_primes hs).mul_left 2)
  exact (summ_primes hs).tsum_le_tsum hlow hsum

lemma not_cont_g : ¬ OMA.S_mo_199898_c2.ContinuesPast gG 1 := by
  rintro ⟨δ, hδ, H, hH, hHeq⟩
  have hK : MeromorphicAt (fun z => H z - 1 - riemannZeta z) 1 :=
    ((hH 1 (by simp; linarith)).sub (MeromorphicAt.const 1 1)).sub zeta_mero
  have hKeq : ∀ s : ℝ, 1 < s → H (s : ℂ) - 1 - riemannZeta (s : ℂ) = ((Pr s : ℝ) : ℂ) := by
    intro s hs
    rw [hHeq (s : ℂ) (by simpa using hs), prod_eq gG (fun n hn => gG_succ hn), LSg_eq hs, zeta_eq hs]
    push_cast; ring
  have hdist : ∀ s : ℝ, dist (s : ℂ) 1 = |s - 1| := by
    intro s
    rw [Complex.dist_eq]
    have : (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  have hne : ∀ s : ℝ, 1 < s → (s : ℂ) ≠ 1 := by
    intro s hs h
    have : s = 1 := by exact_mod_cast h
    linarith
  -- bounded case
  have bdd_case : ∀ M : ℝ, ¬ (∀ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ,
      ‖H z - 1 - riemannZeta z‖ ≤ M) := by
    intro M hM
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hM
    obtain ⟨ε, hε, hM⟩ := hM
    refine not_bdd M ε hε (fun s hs1 hs2 => ?_)
    have := hM (y := (s : ℂ)) (by rw [hdist, abs_of_pos (by linarith)]; linarith) (hne s hs1)
    rw [hKeq s hs1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr_nonneg s)] at this
    exact this
  rcases h : meromorphicOrderAt (fun z => H z - 1 - riemannZeta z) 1 with _ | n
  · have h' := meromorphicOrderAt_eq_top_iff.mp h
    refine bdd_case 0 ?_
    filter_upwards [h'] with z hz
    rw [hz]; simp
  · obtain ⟨g, hg, hg1, hgeq⟩ := (meromorphicOrderAt_eq_int_iff hK).mp h
    have hgc : ContinuousAt g 1 := hg.continuousAt
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      refine bdd_case (‖g 1‖ + 1) ?_
      have e1 : ∀ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ, ‖g z‖ < ‖g 1‖ + 1 :=
        (hgc.norm.eventually (gt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
      have e2 : ∀ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ, dist z 1 < 1 :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) one_pos)
      filter_upwards [hgeq, e1, e2] with z hz h1 h2
      rw [hz, zpow_natCast, norm_smul, norm_pow]
      rw [Complex.dist_eq] at h2
      have : ‖z - 1‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) h2.le
      nlinarith [norm_nonneg (g z), norm_nonneg (z - 1), pow_nonneg (norm_nonneg (z - 1)) k]
    · rw [not_le] at hn
      obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
      subst hk
      have hc : 0 < ‖g 1‖ / 2 := by have := norm_pos_iff.mpr hg1; linarith
      have e1 : ∀ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ, ‖g 1‖ / 2 < ‖g z‖ :=
        (hgc.norm.eventually (lt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
      have e3 : ∀ᶠ z in nhdsWithin (1 : ℂ) {1}ᶜ, ‖(z - 1) * riemannZeta z‖ < 2 :=
        riemannZeta_residue_one.norm.eventually (gt_mem_nhds (by simp))
      have hall := (hgeq.and (e1.and e3))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
      obtain ⟨ε, hε, hall⟩ := hall
      set c := ‖g 1‖ / 2 with hcdef
      set t := min (min (ε / 2) (1 / 2)) (c ^ 2 / 8) with ht
      have ht0 : 0 < t := by
        rw [ht]; exact lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
      have ht1 : t ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have ht2 : t ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have ht3 : t ≤ c ^ 2 / 8 := min_le_right _ _
      have hs1 : 1 < 1 + t := by linarith
      obtain ⟨hz, h1, h3⟩ := hall (y := ((1 + t : ℝ) : ℂ))
        (by rw [hdist, abs_of_pos (by linarith)]; linarith) (hne _ hs1)
      have hsub : ((1 + t : ℝ) : ℂ) - 1 = ((t : ℝ) : ℂ) := by push_cast; ring
      rw [hKeq _ hs1] at hz
      rw [zeta_eq hs1, hsub, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at h3
      have hZ : t * Zr (1 + t) < 2 := (le_abs_self _).trans_lt h3
      have hP : c / t ≤ Pr (1 + t) := by
        have hn := congrArg norm hz
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Pr_nonneg _), hsub, zpow_neg,
          zpow_natCast, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht0] at hn
        rw [hn]
        have hpow : t ^ (k + 1) ≤ t := pow_le_of_le_one ht0.le (by linarith) (Nat.succ_ne_zero k)
        have hinv : t⁻¹ ≤ (t ^ (k + 1))⁻¹ := inv_anti₀ (pow_pos ht0 _) hpow
        rw [div_eq_inv_mul]
        exact mul_le_mul hinv h1.le hc.le (inv_nonneg.mpr (pow_nonneg ht0.le _))
      have hexp := exp_Pr_le hs1
      have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c / t by positivity)
      have hmono := Real.exp_le_exp.mpr hP
      have hfin : 1 + c / t + (c / t) ^ 2 / 2 ≤ Zr (1 + t) := by linarith
      have hmul : t * (1 + c / t + (c / t) ^ 2 / 2) < 2 :=
        (mul_le_mul_of_nonneg_left hfin ht0.le).trans_lt hZ
      have hexpand : t * (1 + c / t + (c / t) ^ 2 / 2) = t + c + c ^ 2 / (2 * t) := by
        field_simp
      rw [hexpand] at hmul
      have h4 : 4 ≤ c ^ 2 / (2 * t) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      linarith

end MO199898c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199898_c2.main) := by
  intro h
  exact MO199898c2.not_cont_g
    (h MO199898c2.fF MO199898c2.gG
      (fun n m => by unfold MO199898c2.fF; split_ifs <;> norm_num)
      (fun n m => by
        unfold MO199898c2.gG; split_ifs
        · linarith [MO199898c2.aP_nonneg m]
        · exact le_rfl)
      ⟨1, fun s hs n => MO199898c2.summable_all hs n⟩
      MO199898c2.equiv_fg 1 MO199898c2.isGLB_f MO199898c2.cont_f)
