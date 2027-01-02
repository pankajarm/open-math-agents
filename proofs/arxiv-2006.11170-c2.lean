import OMAStatements.S_arxiv_2006_11170_c2
import Mathlib

namespace RobustRate

open OMA.S_arxiv_2006_11170_c2 MeasureTheory ProbabilityTheory Filter Topology

lemma meas_set {Ω : Type} [MeasurableSpace Ω] {W : ℕ → Ω → ℝ} (hW : ∀ n, Measurable (W n))
    (c : ℝ) :
    MeasurableSet {ω | ∃ j : ℕ, ∀ a : ℕ, ∃ n : ℕ, a ≤ n ∧ c + 1 / ((j : ℝ) + 1) < |W n ω|} := by
  have : {ω | ∃ j : ℕ, ∀ a : ℕ, ∃ n : ℕ, a ≤ n ∧ c + 1 / ((j : ℝ) + 1) < |W n ω|} =
      ⋃ j : ℕ, ⋂ a : ℕ, ⋃ n : ℕ, ⋃ _ : a ≤ n, {ω | c + 1 / ((j : ℝ) + 1) < |W n ω|} := by
    ext ω; simp
  rw [this]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iInter fun a => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const ?_
  exact (hW n).norm

lemma meas_tail {Ω : Type} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ} (N : ℕ) (m : ℝ)
    (h : ∀ k, N ≤ k → Measurable (Y k)) (n : ℕ) :
    Measurable (fun ω => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.Ico N n, (Y k ω - m)) :=
  (Finset.measurable_sum _ fun k hk =>
    (h k (Finset.mem_Ico.1 hk).1).sub measurable_const).const_mul _

/-- a frequent excess is not changed by a null perturbation -/
lemma freq_of_tendsto {u v : ℕ → ℝ} (h : Tendsto (fun n => u n - v n) atTop (𝓝 0)) (c : ℝ)
    (hu : ∃ j : ℕ, ∀ a : ℕ, ∃ n : ℕ, a ≤ n ∧ c + 1 / ((j : ℝ) + 1) < |u n|) :
    ∃ j : ℕ, ∀ a : ℕ, ∃ n : ℕ, a ≤ n ∧ c + 1 / ((j : ℝ) + 1) < |v n| := by
  obtain ⟨j, hj⟩ := hu
  refine ⟨2 * j + 1, fun a => ?_⟩
  have hpos : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
  obtain ⟨b, hb⟩ := (Metric.tendsto_atTop.1 h) _ hpos
  obtain ⟨n, hn, hn2⟩ := hj (max a b)
  refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
  have h1 := hb n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero] at h1
  have h2 : |u n| ≤ |u n - v n| + |v n| := by
    calc |u n| = |(u n - v n) + v n| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h3 : 1 / (((2 * j + 1 : ℕ) : ℝ) + 1) = 1 / (2 * ((j : ℝ) + 1)) := by
    push_cast; ring_nf
  have h4 : 1 / ((j : ℝ) + 1) = 2 * (1 / (2 * ((j : ℝ) + 1))) := by field_simp
  rw [h3]
  linarith

lemma clt_gen {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (Y : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Y i)) (hL : MemLp (Y 0) 2 ρ) (hi : iIndepFun Y ρ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) ρ ρ) (hv : Var[Y 0; ρ] ≠ 0) (c : ℝ) :
    ∃ p : ENNReal, 0 < p ∧ ∀ᶠ n : ℕ in atTop,
      p < ρ {ω | c < |(√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * (∫ ω, Y 0 ω ∂ρ))|} := by
  obtain ⟨g, hgdef⟩ : ∃ g : Measure ℝ, g = gaussianReal 0 Var[Y 0; ρ].toNNReal := ⟨_, rfl⟩
  have hgp : IsProbabilityMeasure g := by rw [hgdef]; infer_instance
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[Y 0; ρ].toNNReal) g :=
    ⟨aemeasurable_id, by rw [Measure.map_id, hgdef]⟩
  have h := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL hi hid).tendsto
  have hG : IsOpen {x : ℝ | c < |x|} := isOpen_lt continuous_const continuous_abs
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG
  have hvn : Var[Y 0; ρ].toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv))).ne'
  have hpos : 0 < g {x : ℝ | c < |x|} := by
    rw [pos_iff_ne_zero, hgdef]
    intro h0
    have h1 := gaussianReal_absolutelyContinuous' 0 hvn h0
    refine (hG.measure_pos volume ⟨|c| + 1, ?_⟩).ne' h1
    have := le_abs_self c
    show c < |(|c| + 1)|
    rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨p, hp0, hp⟩ := exists_between hpos
  refine ⟨p, hp0, ?_⟩
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hle
  have h4 := eventually_lt_of_lt_liminf (lt_of_lt_of_le hp hle)
  filter_upwards [h4] with n hn
  rw [Measure.map_apply ?_ hG.measurableSet] at hn
  · exact hn
  · exact ((Finset.measurable_sum _ fun k _ => hm k).sub_const _).const_mul _

section

variable {X : Type} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] {T : X → ℝ}

noncomputable def Q : Measure (ℕ → X) := Measure.infinitePi (fun _ : ℕ => P)

instance : IsProbabilityMeasure (Q P) := by unfold Q; infer_instance

lemma tm (hT : Measurable T) (i : ℕ) : Measurable (fun ω : ℕ → X => T (ω i)) :=
  hT.comp (measurable_pi_apply i)

lemma mp (i : ℕ) : MeasurePreserving (fun ω : ℕ → X => ω i) (Q P) P :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => P) i

lemma ident (hT : Measurable T) (i : ℕ) :
    IdentDistrib (fun ω : ℕ → X => T (ω i)) (fun ω : ℕ → X => T (ω 0)) (Q P) (Q P) := by
  have h (i : ℕ) : (Q P).map (fun ω : ℕ → X => T (ω i)) = P.map T := by
    have h1 := Measure.map_map (μ := Q P) hT (measurable_pi_apply (X := fun _ : ℕ => X) i)
    rw [show Measure.map (fun ω : ℕ → X => ω i) (Q P) = P from (mp P i).map_eq] at h1
    exact h1.symm
  exact ⟨(tm hT i).aemeasurable, (tm hT 0).aemeasurable, by rw [h, h]⟩

lemma indep (hT : Measurable T) : iIndepFun (fun (i : ℕ) (ω : ℕ → X) => T (ω i)) (Q P) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => T) (fun _ => hT)

lemma int_eq (hT : Measurable T) (i : ℕ) : ∫ ω, T (ω i) ∂(Q P) = ∫ x, T x ∂P := by
  have := integral_map (μ := Q P) (φ := fun ω : ℕ → X => ω i)
    (measurable_pi_apply i).aemeasurable
    (f := T) hT.aestronglyMeasurable
  rw [(mp P i).map_eq] at this
  exact this.symm

lemma var_eq (hT : Measurable T) (i : ℕ) :
    Var[fun ω : ℕ → X => T (ω i); Q P] = Var[T; P] := by
  rw [variance_eq_integral (tm hT i).aemeasurable, variance_eq_integral hT.aemeasurable,
    int_eq P hT]
  exact int_eq P (T := fun x => (T x - ∫ x, T x ∂P) ^ 2) ((hT.sub_const _).pow_const 2) i

noncomputable def Z (T : X → ℝ) (m : ℝ) (n : ℕ) (ω : ℕ → X) : ℝ :=
  (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, T (ω k) - n * m)

lemma Z_meas (hT : Measurable T) (m : ℝ) (n : ℕ) : Measurable (Z T m n) := by
  unfold Z
  refine ((Finset.measurable_sum _ fun k _ => ?_).sub_const _).const_mul _
  exact hT.comp (measurable_pi_apply k)

lemma clt (hT : Measurable T) (h2 : MemLp T 2 P) (hv : Var[T; P] ≠ 0) (c : ℝ) :
    ∃ p : ENNReal, 0 < p ∧
      ∀ᶠ n : ℕ in atTop, p < Q P {ω | c < |Z T (∫ x, T x ∂P) n ω|} := by
  have h := clt_gen (Q P) (fun (i : ℕ) (ω : ℕ → X) => T (ω i)) (tm hT)
    (h2.comp_measurePreserving (mp P 0)) (indep P hT) (ident P hT)
    (by rw [var_eq P hT]; exact hv) c
  rw [int_eq P hT] at h
  exact h

lemma Z_sub (T : X → ℝ) (m : ℝ) (N : ℕ) (ω : ℕ → X) :
    Tendsto (fun n : ℕ => Z T m n ω - (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.Ico N n, (T (ω k) - m))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range N, (T (ω k) - m))
      atTop (𝓝 (0 * ∑ k ∈ Finset.range N, (T (ω k) - m))) := by
    refine Tendsto.mul_const _ ?_
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have h2 := Finset.sum_range_add_sum_Ico (fun k => T (ω k) - m) hn
  have h3 : ∑ k ∈ Finset.range n, (T (ω k) - m) = ∑ k ∈ Finset.range n, T (ω k) - n * m := by
    rw [Finset.sum_sub_distrib]; simp
  rw [Z, ← h3, ← h2]; ring

lemma freq (hT : Measurable T) (h2 : MemLp T 2 P) (hv : Var[T; P] ≠ 0) (c : ℝ) :
    ∀ᵐ ω ∂(Q P), ∃ n : ℕ, 1 ≤ n ∧ c < |Z T (∫ x, T x ∂P) n ω| := by
  set m := ∫ x, T x ∂P with hm
  set F : Set (ℕ → X) :=
    {ω | ∃ j : ℕ, ∀ a : ℕ, ∃ n : ℕ, a ≤ n ∧ c + 1 / ((j : ℝ) + 1) < |Z T m n ω|} with hF
  have hFm : MeasurableSet F := meas_set (Z_meas hT m) c
  let s : ℕ → MeasurableSpace (ℕ → X) :=
    fun i => MeasurableSpace.comap (fun ω => T (ω i)) inferInstance
  have hs : ∀ i, s i ≤ MeasurableSpace.pi := fun i =>
    (hT.comp (measurable_pi_apply i)).comap_le
  have hind : iIndep s (Q P) := (indep P hT).iIndep
  have htail : MeasurableSet[limsup s atTop] F := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro N
    have hFN : F = {ω | ∃ j : ℕ, ∀ a : ℕ, ∃ n : ℕ, a ≤ n ∧ c + 1 / ((j : ℝ) + 1) <
        |(√(n : ℝ))⁻¹ * ∑ k ∈ Finset.Ico N n, (T (ω k) - m)|} := by
      ext ω
      refine ⟨freq_of_tendsto (Z_sub T m N ω) c, freq_of_tendsto ?_ c⟩
      have := (Z_sub T m N ω).neg
      simpa using this
    rw [hFN]
    refine @meas_set _ (⨆ i ≥ N, s i) _ (fun n => ?_) c
    refine @meas_tail _ (⨆ i ≥ N, s i) (fun k ω => T (ω k)) N m (fun k hk => ?_) n
    exact (comap_measurable (fun ω : ℕ → X => T (ω k))).mono
      (le_iSup₂ (f := fun i (_ : i ≥ N) => s i) k hk) le_rfl
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop hs hind htail
  have hne : Q P F ≠ 0 := by
    intro h0
    obtain ⟨p, hp, hev⟩ := clt P hT h2 hv (c + 1)
    have hae : ∀ᵐ ω ∂(Q P), ∀ᶠ n : ℕ in atTop,
        ω ∈ {ω | c + 1 < |Z T m n ω|} ↔ ω ∈ (∅ : Set (ℕ → X)) := by
      have h3 : ∀ᵐ ω ∂(Q P), ω ∉ F := measure_eq_zero_iff_ae_notMem.1 h0
      filter_upwards [h3] with ω hω
      by_contra hcon
      apply hω
      refine ⟨0, fun a => ?_⟩
      by_contra hno
      push Not at hno
      apply hcon
      filter_upwards [eventually_ge_atTop a] with n hn
      have := hno n hn
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      simpa using this
    have hlim := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := Q P) atTop
      MeasurableSet.empty
      (fun n => measurableSet_lt measurable_const (Z_meas hT m n).norm) hae
    rw [measure_empty] at hlim
    have h5 := hlim.eventually (gt_mem_nhds hp)
    obtain ⟨n, h6, h7⟩ := (hev.and h5).exists
    exact lt_asymm h6 h7
  have h1 : Q P F = 1 := h01.resolve_left hne
  have h3 : ∀ᵐ ω ∂(Q P), ω ∈ F := (prob_compl_eq_zero_iff hFm).2 h1
  filter_upwards [h3] with ω hω
  obtain ⟨j, hj⟩ := hω
  obtain ⟨n, hn, hn2⟩ := hj 1
  refine ⟨n, hn, lt_trans ?_ hn2⟩
  have : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  linarith

lemma Z_sq (T : X → ℝ) (m : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → X) :
    (n : ℝ) * (mle T n ω - m) ^ 2 = Z T m n ω ^ 2 := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt h0.le
  rw [Z, mle, mul_pow, inv_pow, h1]
  field_simp

lemma unbounded (hT : Measurable T) (h2 : MemLp T 2 P) (hv : Var[T; P] ≠ 0) (C : ℝ) :
    ∀ᵐ ω ∂(Q P), ∃ n : ℕ, 1 ≤ n ∧ C ≤ n * (mle T n ω - ∫ x, T x ∂P) ^ 2 := by
  filter_upwards [freq P hT h2 hv (|C| + 1)] with ω ⟨n, hn, h⟩
  refine ⟨n, hn, ?_⟩
  rw [Z_sq T _ hn, ← sq_abs]
  have h1 := le_abs_self C
  have h3 := abs_nonneg C
  nlinarith

lemma risk (hT : Measurable T) (h2 : MemLp T 2 P) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (mle T n ω - ∫ x, T x ∂P) ^ 2 ∂(Q P) = Var[T; P] / n := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have hL (i : ℕ) : MemLp (fun ω : ℕ → X => T (ω i)) 2 (Q P) := h2.comp_measurePreserving (mp P i)
  have hmean : ∫ ω, mle T n ω ∂(Q P) = ∫ x, T x ∂P := by
    unfold mle
    rw [integral_div, integral_finsetSum _ fun i _ => (hL i).integrable (by norm_num)]
    simp only [int_eq P hT, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hmeas : Measurable (mle T n) := by
    unfold mle
    exact (Finset.measurable_sum _ fun k _ => hT.comp (measurable_pi_apply k)).div_const _
  rw [← hmean, ← variance_eq_integral hmeas.aemeasurable]
  have h3 : mle T n = fun ω => (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, fun ω : ℕ → X => T (ω i)) ω := by
    ext ω; simp [mle, div_eq_inv_mul]
  rw [h3, variance_const_mul, IndepFun.variance_sum (fun i _ => hL i)
    (fun i _ j _ hij => (indep P hT).indepFun hij)]
  simp only [var_eq P hT, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end

end RobustRate

open RobustRate MeasureTheory ProbabilityTheory OMA.S_arxiv_2006_11170_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_11170_c2.main := by
  intro X _ ν T η hT hconst hη
  have hint : Integrable (fun x => Real.exp (η * T x)) ν :=
    interior_subset (s := integrableExpSet T ν) hη
  have hν : NeZero ν := ⟨by rintro rfl; exact hconst ⟨0, by simp⟩⟩
  have hP : IsProbabilityMeasure (expFam ν T η) := isProbabilityMeasure_tilted hint
  have h2 : MemLp T 2 (expFam ν T η) := by
    have := memLp_tilted_mul hη 2
    exact_mod_cast this
  have hv : Var[T; expFam ν T η] ≠ 0 := by
    intro h0
    have h1 := ae_eq_integral_of_variance_eq_zero h2 h0
    exact hconst ⟨_, (absolutelyContinuous_tilted hint).ae_le h1⟩
  have hU := unbounded (expFam ν T η) hT h2 hv
  refine ⟨⟨Var[T; expFam ν T η], lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv),
    fun n hn => risk (expFam ν T η) hT h2 hn⟩, fun C => ?_, ?_⟩
  · classical
    let S : (ℕ → X) → ℕ → Prop := fun ω n =>
      1 ≤ n ∧ C ≤ n * (mle T n ω - meanParam ν T η) ^ 2
    let τ : (ℕ → X) → ℕ∞ := fun ω => if h : ∃ n, S ω n then ((Nat.find h : ℕ) : ℕ∞) else ⊤
    have hτ : ∀ ω (n : ℕ), τ ω ≤ n ↔ ∃ k ≤ n, S ω k := by
      intro ω n
      by_cases h : ∃ n, S ω n
      · have h1 : τ ω = ((Nat.find h : ℕ) : ℕ∞) := dif_pos h
        rw [h1, Nat.cast_le, Nat.find_le_iff]
      · have h1 : τ ω = ⊤ := dif_neg h
        rw [h1]
        constructor
        · intro h1; exact absurd h1 (by simp)
        · rintro ⟨k, -, hk⟩; exact absurd ⟨k, hk⟩ h
    refine ⟨τ, fun n => ⟨?_, ?_⟩, ?_⟩
    · have : {ω | τ ω ≤ n} = ⋃ k : ℕ, ⋃ _ : k ≤ n, ⋃ _ : 1 ≤ k,
          {ω | C ≤ k * (mle T k ω - meanParam ν T η) ^ 2} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hτ, S, Set.mem_iUnion, exists_prop]
      rw [this]
      refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
        MeasurableSet.iUnion fun _ => measurableSet_le measurable_const ?_
      have hm : Measurable (mle T k) := by
        unfold mle
        exact (Finset.measurable_sum _ fun i _ => hT.comp (measurable_pi_apply i)).div_const _
      exact ((hm.sub_const _).pow_const 2).const_mul _
    · intro ω ω' hω h
      rw [hτ] at h ⊢
      obtain ⟨k, hk, h1, h3⟩ := h
      refine ⟨k, hk, h1, ?_⟩
      have : mle T k ω' = mle T k ω := by
        unfold mle
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hω i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)]
      rw [this]; exact h3
    · filter_upwards [hU C] with ω hω
      have h : ∃ n, S ω n := hω
      exact ⟨Nat.find h, dif_pos h, (Nat.find_spec h).1, (Nat.find_spec h).2⟩
  · have hall : ∀ᵐ ω ∂(sampleLaw ν T η), ∀ K : ℕ, ∃ n : ℕ, 1 ≤ n ∧
        (K : ℝ) ≤ n * (mle T n ω - meanParam ν T η) ^ 2 := ae_all_iff.2 fun K => hU K
    have htop : (fun ω => ⨆ n : ℕ, ENNReal.ofReal (n * (mle T n ω - meanParam ν T η) ^ 2))
        =ᵐ[sampleLaw ν T η] fun _ => ⊤ := by
      filter_upwards [hall] with ω hω
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      obtain ⟨K, hK⟩ := exists_nat_ge (r : ℝ)
      obtain ⟨n, -, hn⟩ := hω K
      refine le_trans ?_ (le_iSup _ n)
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (hK.trans hn)
    have hpr : IsProbabilityMeasure (sampleLaw ν T η) := by unfold sampleLaw; infer_instance
    rw [lintegral_congr_ae htop, lintegral_const, measure_univ, mul_one]
