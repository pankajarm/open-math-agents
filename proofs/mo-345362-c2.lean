import OMAStatements.S_mo_345362_c2

/-!
Proof of `OMA.S_mo_345362_c2.main` (locally positive dichotomy for `C_g`-invariant Borel
probability measures on `C(ℝ^d, ℝ^d)`).

Credit: @pankajarm (corrected edition and parent proof `mo-345362`, PR #178773).
-/

noncomputable section

namespace OMA.Mo345362C2

open MeasureTheory Filter Topology

private lemma part1 :
    ∀ d : ℕ, 0 < d →
      let E := Fin d → ℝ
      let _ : MeasurableSpace C(E, E) := borel C(E, E)
      ∃ μ : Measure C(E, E), IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
        ∀ g : C(E, E), μ.map (fun f : C(E, E) => f.comp g) = μ := by
  intro d hd E
  have _ : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) :=
    ⟨by simp⟩
  let _ : MeasurableSpace C(E, E) := borel C(E, E)
  have _ : BorelSpace C(E, E) := ⟨rfl⟩
  let c : ℝ → C(E, E) := fun x => ContinuousMap.const E (fun _ => x)
  have hc : Continuous c :=
    ContinuousMap.continuous_const'.comp (continuous_pi fun _ => continuous_id)
  have hcm : Measurable c := hc.measurable
  refine ⟨Measure.map c ((volume : Measure ℝ).restrict (Set.Icc 0 1)), ?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map hcm.aemeasurable
  · refine ⟨fun f => ?_⟩
    rw [Measure.map_apply hcm (MeasurableSet.singleton f)]
    apply Set.Subsingleton.measure_zero
    intro x hx y hy
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
    have h := congrArg (fun F : C(E, E) => F 0 ⟨0, hd⟩) (hx.trans hy.symm)
    simpa [c] using h
  · intro g
    have hh : Continuous (fun f : C(E, E) => f.comp g) :=
      (ContinuousMap.compRightContinuousMap E g).continuous
    rw [Measure.map_map hh.measurable hcm]
    rfl

private lemma comp_iterate_apply {E : Type} [TopologicalSpace E] (g : C(E, E)) :
    ∀ (k : ℕ) (f : C(E, E)) (x : E),
      ((fun h : C(E, E) => h.comp g)^[k] f) x = f (g^[k] x)
  | 0, _, _ => rfl
  | k + 1, f, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    change ((fun h : C(E, E) => h.comp g)^[k] f) (g x) = f (g^[k] (g x))
    exact comp_iterate_apply g k f (g x)

private lemma continuous_comp_iterate {E : Type} [TopologicalSpace E] (g : C(E, E)) :
    ∀ k : ℕ, Continuous ((fun h : C(E, E) => h.comp g)^[k])
  | 0 => continuous_id
  | k + 1 => by
    rw [Function.iterate_succ']
    exact (ContinuousMap.compRightContinuousMap E g).continuous.comp (continuous_comp_iterate g k)

private lemma tsum_half_pow_succ : ∑' n : ℕ, ((2 : ENNReal)⁻¹) ^ (n + 1) = 1 := by
  have hsub : (1 : ENNReal) - (2 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
    refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  simp_rw [pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub]
  rw [inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma part2 :
    ∀ d : ℕ, 0 < d →
      let E := Fin d → ℝ
      let _ : MeasurableSpace C(E, E) := borel C(E, E)
      ∀ g : C(E, E), (∃ m : ℕ, 0 < m ∧ ∀ x : E, g^[m] x = x) →
        ∃ μ : Measure C(E, E),
          IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧ Measure.IsOpenPosMeasure μ ∧
          μ.map (fun f : C(E, E) => f.comp g) = μ := by
  intro d hd E _ g ⟨m, hm_pos, hgm⟩
  have _ : BorelSpace C(E, E) := ⟨rfl⟩
  let T : C(E, E) → C(E, E) := fun f => f.comp g
  have hT_cont : Continuous T := (ContinuousMap.compRightContinuousMap E g).continuous
  have hTm : ∀ f : C(E, E), T^[m] f = f := by
    intro f
    ext x
    rw [comp_iterate_apply, hgm x]
  have hT_inj : Function.Injective T := by
    intro f₁ f₂ h
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
    calc f₁ = T^[m] f₁ := (hTm f₁).symm
      _ = T^[m'] (T f₁) := by rw [hm', Function.iterate_succ_apply]
      _ = T^[m'] (T f₂) := by rw [h]
      _ = T^[m] f₂ := by rw [hm', Function.iterate_succ_apply]
      _ = f₂ := hTm f₂
  have hT_iter_inj : ∀ k : ℕ, Function.Injective (T^[k]) := fun k => hT_inj.iterate k
  let lam : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  have hlam_prob : IsProbabilityMeasure lam := ⟨by simp [lam]⟩
  have hlam_null : NullSingletonClass lam := inferInstance
  obtain ⟨h, hh⟩ := TopologicalSpace.exists_dense_seq C(E, E)
  let phi : ℕ → ℝ → C(E, E) := fun n t => h n + ContinuousMap.const E (fun _ => t)
  have hphi_cont : ∀ n : ℕ, Continuous (phi n) := fun n =>
    continuous_const.add
      (ContinuousMap.continuous_const'.comp (continuous_pi fun _ => continuous_id))
  have hphi_inj : ∀ n : ℕ, Function.Injective (phi n) := by
    intro n t₁ t₂ ht
    have h0 := congrArg (fun F : C(E, E) => F 0 ⟨0, hd⟩) ht
    change (h n 0 ⟨0, hd⟩) + t₁ = (h n 0 ⟨0, hd⟩) + t₂ at h0
    exact add_left_cancel h0
  let nu : Measure C(E, E) :=
    Measure.sum fun n : ℕ => ((2 : ENNReal)⁻¹ ^ (n + 1)) • (lam.map (phi n))
  have hnu_prob : IsProbabilityMeasure nu := by
    refine ⟨?_⟩
    simp only [nu, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul]
    have hmap_univ : ∀ n : ℕ, (lam.map (phi n)) Set.univ = 1 := fun n => by
      have _ := Measure.isProbabilityMeasure_map (μ := lam) (hphi_cont n).measurable.aemeasurable
      exact measure_univ
    simp_rw [hmap_univ, mul_one]
    exact tsum_half_pow_succ
  have hnu_null : NullSingletonClass nu := by
    refine ⟨fun f => ?_⟩
    simp only [nu, Measure.sum_apply _ (MeasurableSet.singleton f), Measure.smul_apply, smul_eq_mul]
    refine ENNReal.tsum_eq_zero.mpr fun n => ?_
    rw [Measure.map_apply (hphi_cont n).measurable (MeasurableSet.singleton f)]
    have hsub : (phi n ⁻¹' {f}).Subsingleton := by
      intro t₁ ht₁ t₂ ht₂
      exact hphi_inj n (ht₁.trans ht₂.symm)
    rw [hsub.measure_zero, mul_zero]
  have hnu_pos : Measure.IsOpenPosMeasure nu := by
    refine ⟨fun U hU hUne => ?_⟩
    obtain ⟨n, hnU⟩ := hh.exists_mem_open hU hUne
    have h0_mem : (0 : ℝ) ∈ phi n ⁻¹' U := by
      have h0eq : phi n 0 = h n := by
        ext x i
        change (h n x i) + 0 = h n x i
        exact add_zero _
      simpa [h0eq] using hnU
    have hopen_pre : IsOpen (phi n ⁻¹' U) := hU.preimage (hphi_cont n)
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen_pre 0 h0_mem
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) zero_lt_one
    have hIoo_sub : Set.Ioo (0 : ℝ) δ ⊆ (phi n ⁻¹' U) ∩ Set.Icc 0 1 := by
      intro t ht
      refine ⟨hball ?_, ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) (min_le_right _ _)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (by linarith))
    have hlam_pos : 0 < (lam.map (phi n)) U := by
      rw [Measure.map_apply (hphi_cont n).measurable hU.measurableSet,
        Measure.restrict_apply (hopen_pre.measurableSet)]
      calc (0 : ENNReal)
          < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ_pos
        _ = volume (Set.Ioo (0 : ℝ) δ) := by simp [Real.volume_Ioo]
        _ ≤ volume ((phi n ⁻¹' U) ∩ Set.Icc 0 1) := measure_mono hIoo_sub
    have hterm_pos : 0 < ((2 : ENNReal)⁻¹ ^ (n + 1)) * (lam.map (phi n)) U :=
      ENNReal.mul_pos (pow_ne_zero _ (by norm_num)) (ne_of_gt hlam_pos)
    have hle : ((2 : ENNReal)⁻¹ ^ (n + 1)) * (lam.map (phi n)) U ≤ nu U := by
      rw [Measure.sum_apply _ hU.measurableSet]
      exact ENNReal.le_tsum n
    exact ne_of_gt (lt_of_lt_of_le hterm_pos hle)
  let mu : Measure C(E, E) :=
    ((m : ENNReal)⁻¹) • ∑ k ∈ Finset.range m, nu.map (T^[k])
  have hm_ne_zero : (m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm_pos)
  have hm_ne_top : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top m
  refine ⟨mu, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    simp only [mu, Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
    have h1 : ∀ k ∈ Finset.range m, (nu.map (T^[k])) Set.univ = 1 := fun k _ => by
      have _ := Measure.isProbabilityMeasure_map (μ := nu)
        (continuous_comp_iterate g k).measurable.aemeasurable
      exact measure_univ
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel hm_ne_zero hm_ne_top]
  · refine ⟨fun f => ?_⟩
    simp only [mu, Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
    have h0 : ∀ k ∈ Finset.range m, (nu.map (T^[k])) {f} = 0 := fun k _ => by
      rw [Measure.map_apply (continuous_comp_iterate g k).measurable (MeasurableSet.singleton f)]
      have hsub : (T^[k] ⁻¹' {f}).Subsingleton := by
        intro f₁ hf₁ f₂ hf₂
        exact hT_iter_inj k (hf₁.trans hf₂.symm)
      exact hsub.measure_zero nu
    rw [Finset.sum_eq_zero h0, mul_zero]
  · refine ⟨fun U hU hUne => ?_⟩
    simp only [mu, Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
    have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm_pos
    have hnuU : 0 < nu U := pos_iff_ne_zero.mpr (hnu_pos.open_pos U hU hUne)
    have hle : nu U ≤ ∑ k ∈ Finset.range m, (nu.map (T^[k])) U := by
      have h0eq : (nu.map (T^[0])) U = nu U := by simp
      rw [← h0eq]
      exact Finset.single_le_sum (f := fun k => (nu.map (T^[k])) U) (fun _ _ => bot_le) h0_mem
    exact ne_of_gt (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hm_ne_top)
      (ne_of_gt (lt_of_lt_of_le hnuU hle)))
  · refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hT_cont.measurable hs]
    simp only [mu, Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
    congr 1
    let a : ℕ → ENNReal := fun k => nu (T^[k] ⁻¹' s)
    have hterm_lhs : ∀ k ∈ Finset.range m, (nu.map (T^[k])) (T ⁻¹' s) = a (k + 1) := by
      intro k _
      rw [Measure.map_apply (continuous_comp_iterate g k).measurable (hs.preimage hT_cont.measurable)]
      have hpre : T^[k] ⁻¹' (T ⁻¹' s) = T^[k + 1] ⁻¹' s := by
        ext f
        simp only [Set.mem_preimage]
        rw [← Function.iterate_succ_apply' T k f]
      rw [hpre]
    have hterm_rhs : ∀ k ∈ Finset.range m, (nu.map (T^[k])) s = a k := by
      intro k _
      rw [Measure.map_apply (continuous_comp_iterate g k).measurable hs]
    rw [Finset.sum_congr rfl hterm_lhs, Finset.sum_congr rfl hterm_rhs]
    have ham : a m = a 0 := by
      simp only [a]
      congr 1
      ext f
      simp [hTm f]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm_pos)
    rw [Finset.sum_range_succ, ham, ← Finset.sum_range_succ']

private lemma attracting_rigidity {d : ℕ} (hd : 0 < d) :
    let E := Fin d → ℝ
    let _ : MeasurableSpace C(E, E) := borel C(E, E)
    ∀ (g : C(E, E)) (x₀ : E),
      (∀ x : E, Tendsto (fun n : ℕ => g^[n] x) atTop (nhds x₀)) →
      ∀ μ : Measure C(E, E), IsProbabilityMeasure μ →
        μ.map (fun f : C(E, E) => f.comp g) = μ →
        μ {f : C(E, E) | ∀ x : E, f x = f x₀} = 1 ∧ ¬ Measure.IsOpenPosMeasure μ := by
  intro E _ g x₀ hconv μ hprob hinv
  have _ : BorelSpace C(E, E) := ⟨rfl⟩
  let T : C(E, E) → C(E, E) := fun f => f.comp g
  have hT_cont : Continuous T := (ContinuousMap.compRightContinuousMap E g).continuous
  have hgx₀ : g x₀ = x₀ := by
    have h1 : Tendsto (fun n : ℕ => g^[n + 1] x₀) atTop (nhds x₀) :=
      (hconv x₀).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ => g (g^[n] x₀)) atTop (nhds (g x₀)) :=
      (g.continuous.tendsto x₀).comp (hconv x₀)
    have h2' : Tendsto (fun n : ℕ => g^[n + 1] x₀) atTop (nhds (g x₀)) := by
      simpa [Function.iterate_succ_apply'] using h2
    exact tendsto_nhds_unique h2' h1
  have hgx₀_iter : ∀ n : ℕ, g^[n] x₀ = x₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hgx₀]
  have hinv_iter : ∀ n : ℕ, μ.map (T^[n]) = μ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ', ← Measure.map_map hT_cont.measurable
        (continuous_comp_iterate g n).measurable, ih, hinv]
  have hnull_dist : ∀ (x : E) {ε : ℝ}, 0 < ε →
      μ {f : C(E, E) | ε ≤ dist (f x) (f x₀)} = 0 := by
    intro x ε hε
    let A : Set C(E, E) := {f : C(E, E) | ε ≤ dist (f x) (f x₀)}
    have hA_closed : IsClosed A :=
      isClosed_le continuous_const
        ((continuous_eval_const x).dist (continuous_eval_const x₀))
    have hA_meas : MeasurableSet A := hA_closed.measurableSet
    let B : ℕ → Set C(E, E) := fun n => {f : C(E, E) | ε ≤ dist (f (g^[n] x)) (f x₀)}
    have hpre : ∀ n : ℕ, T^[n] ⁻¹' A = B n := by
      intro n
      ext f
      simp only [Set.mem_preimage, A, B, Set.mem_ofPred_eq, T]
      rw [comp_iterate_apply, comp_iterate_apply, hgx₀_iter n]
    have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n => by
      rw [← hpre n]
      exact hA_meas.preimage (continuous_comp_iterate g n).measurable
    have hμB : ∀ n : ℕ, μ (B n) = μ A := fun n => by
      rw [← hpre n, ← Measure.map_apply (continuous_comp_iterate g n).measurable hA_meas,
        hinv_iter n]
    let D : ℕ → Set C(E, E) := fun N => ⋂ (n : ℕ) (_ : N ≤ n), (B n)ᶜ
    have hD_mono : Monotone D := by
      intro N₁ N₂ hN f hf
      simp only [D, Set.mem_iInter] at hf ⊢
      intro n hn
      exact hf n (le_trans hN hn)
    have hD_univ : (⋃ N : ℕ, D N) = Set.univ := by
      ext f
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hft : Tendsto (fun n : ℕ => dist (f (g^[n] x)) (f x₀)) atTop (nhds 0) :=
        tendsto_iff_dist_tendsto_zero.mp ((f.continuous.tendsto x₀).comp (hconv x))
      have hev : ∀ᶠ n : ℕ in atTop, dist (f (g^[n] x)) (f x₀) < ε :=
        hft.eventually (gt_mem_nhds hε)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine ⟨N, ?_⟩
      simp only [D, B, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
      exact hN
    have hD_le : ∀ N : ℕ, μ (D N) ≤ 1 - μ A := by
      intro N
      have hsub : D N ⊆ (B N)ᶜ := by
        intro f hf
        simp only [D, Set.mem_iInter] at hf
        exact hf N le_rfl
      calc μ (D N)
          ≤ μ ((B N)ᶜ) := measure_mono hsub
        _ = μ Set.univ - μ (B N) := measure_compl (hB_meas N) (measure_ne_top μ _)
        _ = 1 - μ A := by rw [measure_univ, hμB N]
    have hD_tend : Tendsto (fun N : ℕ => μ (D N)) atTop (nhds 1) := by
      rw [← measure_univ (μ := μ), ← hD_univ]
      exact tendsto_measure_iUnion_atTop hD_mono
    have h1_le : (1 : ENNReal) ≤ 1 - μ A :=
      le_of_tendsto hD_tend (Filter.Eventually.of_forall hD_le)
    by_contra hne
    have hlt : (1 : ENNReal) - μ A < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hne
    exact not_le_of_gt hlt h1_le
  constructor
  · let Cset : Set C(E, E) := {f : C(E, E) | ∀ x : E, f x = f x₀}
    have hC_eq : Cset = ⋂ x : E, {f : C(E, E) | f x = f x₀} := by
      ext f
      simp [Cset]
    have hC_closed : IsClosed Cset := by
      rw [hC_eq]
      exact isClosed_iInter fun x =>
        isClosed_eq (continuous_eval_const x) (continuous_eval_const x₀)
    obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq E
    have hcompl_sub : Csetᶜ ⊆
        ⋃ (n : ℕ) (k : ℕ), {f : C(E, E) | (1 : ℝ) / ((k : ℝ) + 1) ≤ dist (f (q n)) (f x₀)} := by
      intro f hf
      have hne_all : ∃ n : ℕ, f (q n) ≠ f x₀ := by
        by_contra hall
        push Not at hall
        apply hf
        have hsub : Set.range q ⊆ f ⁻¹' {f x₀} := by
          rintro _ ⟨n, rfl⟩
          exact hall n
        have hcl : Set.univ ⊆ f ⁻¹' {f x₀} := by
          rw [← hq.closure_eq]
          exact (isClosed_singleton.preimage f.continuous).closure_subset_iff.mpr hsub
        intro x
        exact hcl (Set.mem_univ x)
      obtain ⟨n, hn⟩ := hne_all
      have hdist_pos : 0 < dist (f (q n)) (f x₀) := dist_pos.mpr hn
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hdist_pos
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, le_of_lt hk⟩⟩
    have hcompl_zero : μ Csetᶜ = 0 := by
      refine measure_mono_null hcompl_sub ?_
      refine measure_iUnion_null fun n => measure_iUnion_null fun k => ?_
      exact hnull_dist (q n) (by positivity)
    have hsum := measure_add_measure_compl (μ := μ) hC_closed.measurableSet
    rw [hcompl_zero, add_zero, measure_univ] at hsum
    exact hsum
  · intro hpos
    let v₁ : E := x₀ + fun _ => (1 : ℝ)
    let U : Set C(E, E) := {f : C(E, E) | (1 : ℝ) < dist (f v₁) (f x₀)}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const
        ((continuous_eval_const v₁).dist (continuous_eval_const x₀))
    have hU_ne : U.Nonempty := by
      refine ⟨⟨fun x => (2 : ℝ) • x, continuous_const_smul (2 : ℝ)⟩, ?_⟩
      change (1 : ℝ) < dist ((2 : ℝ) • v₁) ((2 : ℝ) • x₀)
      rw [dist_eq_norm]
      have hcoord : (2 : ℝ) ≤ ‖((2 : ℝ) • v₁ - (2 : ℝ) • x₀) ⟨0, hd⟩‖ := by
        have hval : ((2 : ℝ) • v₁ - (2 : ℝ) • x₀) ⟨0, hd⟩ = 2 := by
          change (2 : ℝ) * (x₀ ⟨0, hd⟩ + 1) - (2 : ℝ) * x₀ ⟨0, hd⟩ = 2
          ring
        rw [hval, Real.norm_eq_abs]
        norm_num
      have hpi : ‖((2 : ℝ) • v₁ - (2 : ℝ) • x₀) ⟨0, hd⟩‖ ≤ ‖(2 : ℝ) • v₁ - (2 : ℝ) • x₀‖ :=
        norm_le_pi_norm ((2 : ℝ) • v₁ - (2 : ℝ) • x₀) ⟨0, hd⟩
      linarith
    have hU_zero : μ U = 0 :=
      measure_mono_null (fun f (hf : (1 : ℝ) < dist (f v₁) (f x₀)) => le_of_lt hf)
        (hnull_dist v₁ zero_lt_one)
    exact hpos.open_pos U hU_open hU_ne hU_zero

private lemma part3 :
    ∀ d : ℕ, 0 < d →
      let E := Fin d → ℝ
      let _ : MeasurableSpace C(E, E) := borel C(E, E)
      (∀ (g : C(E, E)) (x₀ : E),
        (∀ x : E, Tendsto (fun n : ℕ => g^[n] x) atTop (nhds x₀)) →
        ∀ μ : Measure C(E, E), IsProbabilityMeasure μ →
          μ.map (fun f : C(E, E) => f.comp g) = μ →
          μ {f : C(E, E) | ∀ x : E, f x = f x₀} = 1 ∧ ¬ Measure.IsOpenPosMeasure μ) ∧
      (let g : C(E, E) := ⟨fun x => (2 : ℝ) • x, continuous_const_smul (2 : ℝ)⟩
        ∀ μ : Measure C(E, E), IsProbabilityMeasure μ →
          μ.map (fun f : C(E, E) => f.comp g) = μ →
          μ {f : C(E, E) | ∀ x : E, f x = f 0} = 1 ∧ ¬ Measure.IsOpenPosMeasure μ) := by
  intro d hd E _
  have _ : BorelSpace C(E, E) := ⟨rfl⟩
  refine ⟨attracting_rigidity hd, ?_⟩
  intro g μ hprob hinv
  let h : C(E, E) := ⟨fun x => (2⁻¹ : ℝ) • x, continuous_const_smul (2⁻¹ : ℝ)⟩
  have hg_cont : Continuous (fun f : C(E, E) => f.comp g) :=
    (ContinuousMap.compRightContinuousMap E g).continuous
  have hh_cont : Continuous (fun f : C(E, E) => f.comp h) :=
    (ContinuousMap.compRightContinuousMap E h).continuous
  have hinv_h : μ.map (fun f : C(E, E) => f.comp h) = μ := by
    calc μ.map (fun f : C(E, E) => f.comp h)
        = (μ.map (fun f : C(E, E) => f.comp g)).map (fun f : C(E, E) => f.comp h) := by
          rw [hinv]
      _ = μ.map ((fun f : C(E, E) => f.comp h) ∘ (fun f : C(E, E) => f.comp g)) :=
          Measure.map_map hh_cont.measurable hg_cont.measurable
      _ = μ.map id := by
          congr 1
          ext f x i
          simp [g, h]
      _ = μ := Measure.map_id
  have hh_iter : ∀ (n : ℕ) (x : E), h^[n] x = ((2⁻¹ : ℝ) ^ n) • x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change (2⁻¹ : ℝ) • (((2⁻¹ : ℝ) ^ n) • x) = ((2⁻¹ : ℝ) ^ (n + 1)) • x
      rw [smul_smul, pow_succ']
  have hh_conv : ∀ x : E, Tendsto (fun n : ℕ => h^[n] x) atTop (nhds 0) := by
    intro x
    simp_rw [hh_iter]
    have hpow : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [zero_smul] using hpow.smul_const x
  exact attracting_rigidity hd h 0 hh_conv μ hprob hinv_h

end OMA.Mo345362C2

theorem OMA.solution : type_of% @OMA.S_mo_345362_c2.main :=
  ⟨OMA.Mo345362C2.part1, OMA.Mo345362C2.part2, OMA.Mo345362C2.part3⟩
