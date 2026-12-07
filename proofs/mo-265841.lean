import OMAStatements.S_mo_265841
import Mathlib

namespace OMA.W202

open MeasureTheory ProbabilityTheory Filter Topology

/-- Lemma A. -/
theorem lemA {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (h : E → ℝ) (hi : Integrable h ν) (B : ℝ)
    (hB : ∀ x, |h x| ≤ B)
    (H : ∀ g : BoundedContinuousFunction E ℝ, (∀ x, 0 ≤ g x) → ∫ x, g x * h x ∂ν ≤ 0) :
    h ≤ᵐ[ν] 0 := by
  -- closed sets
  have hcl : ∀ F : Set E, IsClosed F → ∫ x in F, h x ∂ν ≤ 0 := by
    intro F hF
    have hlim : Tendsto (fun n => ∫ x, ((hF.apprSeq n x : NNReal) : ℝ) * h x ∂ν)
        atTop (𝓝 (∫ x, F.indicator h x ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |h x|) (fun n => ?_)
        hi.abs (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · exact ((NNReal.continuous_coe.comp (hF.apprSeq n).continuous).measurable.aestronglyMeasurable).mul hi.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        have h1 := HasOuterApproxClosed.apprSeq_apply_le_one hF n x
        have h0 : (0:ℝ) ≤ ((hF.apprSeq n x : NNReal) : ℝ) := NNReal.coe_nonneg _
        rw [abs_of_nonneg h0]
        have : ((hF.apprSeq n x : NNReal) : ℝ) ≤ 1 := by exact_mod_cast h1
        nlinarith [abs_nonneg (h x)]
      · have := (HasOuterApproxClosed.tendsto_apprSeq hF)
        rw [tendsto_pi_nhds] at this
        have hx := ((NNReal.continuous_coe.tendsto _).comp (this x)).mul_const (h x)
        convert hx using 2
        all_goals (by_cases hxF : x ∈ F <;> simp [hxF])
    rw [← integral_indicator hF.measurableSet]
    refine le_of_tendsto' hlim (fun n => H (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => ((hF.apprSeq n x : NNReal) : ℝ)) (NNReal.continuous_coe.comp (hF.apprSeq n).continuous) 1
      (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n x)) (fun x => NNReal.coe_nonneg _))
  set B' := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hBB : ∀ x, ‖h x‖ ≤ B' := fun x => (Real.norm_eq_abs _).le.trans ((hB x).trans (le_max_left _ _))
  refine ae_le_of_forall_setIntegral_le hi (integrable_zero _ _ _) fun s hs _ => ?_
  simp only [Pi.zero_apply, integral_zero]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hδ' : 0 < δ / (B' + 1) := div_pos hδ (by linarith)
  obtain ⟨F, hFs, hFc, hFν⟩ := hs.exists_isClosed_sdiff_lt (μ := ν) (measure_ne_top ν s)
    (ε := ENNReal.ofReal (δ / (B' + 1))) (by simpa using hδ')
  have hsplit : ∫ x in s, h x ∂ν = ∫ x in F, h x ∂ν + ∫ x in s \ F, h x ∂ν := by
    conv_lhs => rw [← Set.union_sdiff_cancel hFs]
    exact setIntegral_union Set.disjoint_sdiff_right (hs.diff hFc.measurableSet)
      hi.integrableOn hi.integrableOn
  have hr : ν.real (s \ F) < δ / (B' + 1) := ENNReal.toReal_lt_of_lt_ofReal hFν
  have hn := norm_setIntegral_le_of_norm_le_const (μ := ν) (s := s \ F) (f := h)
    (measure_lt_top _ _) (fun x _ => hBB x)
  have h3 : B' * ν.real (s \ F) ≤ δ := by
    calc B' * ν.real (s \ F) ≤ B' * (δ / (B' + 1)) := by
          exact mul_le_mul_of_nonneg_left hr.le hB'0
      _ ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  have h4 := hcl F hFc
  have h5 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans hn)
  linarith

end OMA.W202

namespace OMA.W202

open MeasureTheory ProbabilityTheory Filter Topology

def phi {E : Type*} [MetricSpace E] (xs : ℕ → E) (l : List ℚ) : ℕ → E → ℝ
  | 0, y => (l.getD 0 0 : ℝ) + dist y (xs 0)
  | (n+1), y => min (phi xs l n y) ((l.getD (n+1) 0 : ℝ) + dist y (xs (n+1)))

theorem phi_lip {E : Type*} [MetricSpace E] (xs : ℕ → E) (l : List ℚ) (n : ℕ) :
    LipschitzWith 1 (phi xs l n) := by
  apply LipschitzWith.of_le_add
  intro x y
  induction n with
  | zero =>
    simp only [phi]
    linarith [dist_triangle x y (xs 0)]
  | succ n ih =>
    simp only [phi]
    rw [← min_add_add_right]
    exact min_le_min ih (by linarith [dist_triangle x y (xs (n+1))])

theorem phi_le {E : Type*} [MetricSpace E] (xs : ℕ → E) (l : List ℚ) (y : E) :
    ∀ n i, i ≤ n → phi xs l n y ≤ (l.getD i 0 : ℝ) + dist y (xs i) := by
  intro n
  induction n with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            simp [phi]
  | succ n ih =>
    intro i hi
    simp only [phi]
    rcases Nat.lt_or_ge i (n+1) with h | h
    · exact (min_le_left _ _).trans (ih i (by omega))
    · obtain rfl : i = n + 1 := by omega
      exact min_le_right _ _

theorem le_phi {E : Type*} [MetricSpace E] (xs : ℕ → E) (l : List ℚ) (f : E → ℝ)
    (hf : LipschitzWith 1 f) (η : ℝ) (y : E) :
    ∀ n, (∀ i ≤ n, f (xs i) - η ≤ (l.getD i 0 : ℝ)) → f y - η ≤ phi xs l n y := by
  have key : ∀ i, f y ≤ f (xs i) + dist y (xs i) := by
    intro i
    have := hf.dist_le_mul y (xs i)
    rw [Real.dist_eq] at this
    simp only [NNReal.coe_one, one_mul] at this
    linarith [le_abs_self (f y - f (xs i))]
  intro n
  induction n with
  | zero => intro h; simp only [phi]; linarith [h 0 le_rfl, key 0]
  | succ n ih =>
    intro h
    simp only [phi]
    exact le_min (ih fun i hi => h i (by omega)) (by linarith [h (n+1) le_rfl, key (n+1)])

theorem lip_abs_le {E : Type*} [MetricSpace E] (C : ℝ) (hC : ∀ x y : E, dist x y ≤ C)
    (f : E → ℝ) (hf : LipschitzWith 1 f) (x0 y : E) : |f y| ≤ |f x0| + C := by
  have := hf.dist_le_mul y x0
  rw [Real.dist_eq] at this
  simp only [NNReal.coe_one, one_mul] at this
  have h2 := hC y x0
  have h3 := abs_sub_abs_le_abs_sub (f y) (f x0)
  linarith

theorem lemB {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (xs : ℕ → E) (hxs : DenseRange xs) (C : ℝ) (hC : ∀ x y : E, dist x y ≤ C) (ε : ℝ)
    (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (H : ∀ (n : ℕ) (l : List ℚ), ∫ y, phi xs l n y ∂α - ∫ y, phi xs l n y ∂β ≤ ε) :
    ∀ f : E → ℝ, LipschitzWith 1 f → ∫ y, f y ∂α - ∫ y, f y ∂β ≤ ε := by
  intro f hf
  let r : ℕ → ℕ → ℚ := fun m i => (⌊f (xs i) * (m+1)⌋ : ℚ) / (m+1)
  let lm : ℕ → List ℚ := fun m => List.ofFn (fun i : Fin (m+1) => r m i)
  have hget : ∀ m i, i ≤ m → ((lm m).getD i 0 : ℝ) = (⌊f (xs i) * (m+1)⌋ : ℝ) / (m+1) := by
    intro m i hi
    simp only [lm, r, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [show i < m + 1 by omega]
  have hup : ∀ m i, i ≤ m → ((lm m).getD i 0 : ℝ) ≤ f (xs i) := by
    intro m i hi
    rw [hget m i hi, div_le_iff₀ (by positivity)]
    exact Int.floor_le _
  have hlow : ∀ m i, i ≤ m → f (xs i) - 1 / ((m:ℝ)+1) ≤ ((lm m).getD i 0 : ℝ) := by
    intro m i hi
    rw [hget m i hi, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    have := Int.lt_floor_add_one (f (xs i) * (m+1))
    have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
    rw [sub_mul, div_mul_cancel₀ _ hm.ne']
    linarith
  let F : ℕ → E → ℝ := fun m => phi xs (lm m) m
  have hFlim : ∀ y, Tendsto (fun m => F m y) atTop (𝓝 (f y)) := by
    intro y
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨i, hi⟩ := hxs.exists_dist_lt y (show 0 < δ / 3 by positivity)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by positivity)
    refine ⟨max i k, fun m hm => ?_⟩
    have h1 := le_phi xs (lm m) f hf (1 / ((m:ℝ)+1)) y m (fun j hj => hlow m j hj)
    have h2 := phi_le xs (lm m) y m i (le_of_max_le_left hm)
    have h3 := hup m i (le_of_max_le_left hm)
    have h4 : f (xs i) ≤ f y + dist y (xs i) := by
      have := hf.dist_le_mul (xs i) y
      rw [Real.dist_eq] at this
      simp only [NNReal.coe_one, one_mul] at this
      rw [dist_comm] at this
      linarith [le_abs_self (f (xs i) - f y)]
    have h5 : 1 / ((m:ℝ)+1) ≤ 1 / ((k:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : k ≤ m := le_of_max_le_right hm
      exact_mod_cast Nat.add_le_add_right this 1
    rw [Real.dist_eq, abs_lt]
    have hd : dist y (xs i) < δ / 3 := hi
    constructor <;> simp only [F] <;> linarith
  have hFb : ∀ m y, ‖F m y‖ ≤ |f (xs 0)| + 3 * C + 1 := by
    intro m y
    have h1 := le_phi xs (lm m) f hf (1 / ((m:ℝ)+1)) y m (fun j hj => hlow m j hj)
    have h2 := phi_le xs (lm m) y m 0 (Nat.zero_le _)
    have h3 := hup m 0 (Nat.zero_le _)
    have h4 := lip_abs_le C hC f hf (xs 0) y
    have h5 := hC y (xs 0)
    have h6 : 1 / ((m:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    have h7 : 0 < 1 / ((m:ℝ)+1) := by positivity
    have h8 : f (xs 0) ≤ |f (xs 0)| := le_abs_self _
    rw [Real.norm_eq_abs, abs_le]
    have h9 := (abs_le.mp h4).1
    have h10 : (0:ℝ) ≤ dist y (xs 0) := dist_nonneg
    constructor <;> simp only [F] <;> linarith
  have hmeas : ∀ m, AEStronglyMeasurable (F m) α ∧ AEStronglyMeasurable (F m) β := fun m =>
    ⟨(phi_lip xs (lm m) m).continuous.aestronglyMeasurable,
     (phi_lip xs (lm m) m).continuous.aestronglyMeasurable⟩
  have tα : Tendsto (fun m => ∫ y, F m y ∂α) atTop (𝓝 (∫ y, f y ∂α)) :=
    tendsto_integral_of_dominated_convergence (fun _ => |f (xs 0)| + 3 * C + 1)
      (fun m => (hmeas m).1) (integrable_const _) (fun m => Eventually.of_forall (hFb m))
      (Eventually.of_forall hFlim)
  have tβ : Tendsto (fun m => ∫ y, F m y ∂β) atTop (𝓝 (∫ y, f y ∂β)) :=
    tendsto_integral_of_dominated_convergence (fun _ => |f (xs 0)| + 3 * C + 1)
      (fun m => (hmeas m).2) (integrable_const _) (fun m => Eventually.of_forall (hFb m))
      (Eventually.of_forall hFlim)
  exact le_of_tendsto' (tα.sub tβ) (fun m => H m (lm m))

end OMA.W202

namespace OMA.W202

open MeasureTheory ProbabilityTheory Filter Topology

theorem H1 {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ν : Measure E) [IsProbabilityMeasure ν] (K : Kernel E E) [IsMarkovKernel K]
    (g φ P : BoundedContinuousFunction E ℝ) (ε : ℝ) :
    ∫ p, g p.1 * (φ p.2 - P p.1 - ε) ∂(ν.compProd K) =
      ∫ x, g x * (∫ y, φ y ∂(K x) - P x - ε) ∂ν := by
  have hint : Integrable (fun p : E × E => g p.1 * (φ p.2 - P p.1 - ε)) (ν.compProd K) := by
    refine Integrable.of_bound (C := ‖g‖ * (‖φ‖ + ‖P‖ + |ε|)) ?_ ?_
    · exact ((g.continuous.comp continuous_fst).mul (((φ.continuous.comp continuous_snd).sub
        (P.continuous.comp continuous_fst)).sub continuous_const)).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      rw [norm_mul]
      refine mul_le_mul (g.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
      have h1 := φ.norm_coe_le_norm p.2
      have h2 := P.norm_coe_le_norm p.1
      calc ‖φ p.2 - P p.1 - ε‖ ≤ ‖φ p.2 - P p.1‖ + ‖ε‖ := norm_sub_le _ _
        _ ≤ ‖φ p.2‖ + ‖P p.1‖ + ‖ε‖ := by linarith [norm_sub_le (φ p.2) (P p.1)]
        _ ≤ ‖φ‖ + ‖P‖ + |ε| := by rw [Real.norm_eq_abs ε]; linarith
  rw [Measure.integral_compProd hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul, integral_sub, integral_sub]
  · simp
  · exact φ.integrable _
  · exact integrable_const _
  · exact (φ.integrable _).sub (integrable_const _)
  · exact integrable_const _

end OMA.W202

open MeasureTheory ProbabilityTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_265841.main := by
  intro E _ _ _ _ _ hbd ε hε θ π _ hπ
  obtain ⟨C, hC⟩ := hbd
  rcases isEmpty_or_nonempty E with hE | hE
  · refine isClosed_of_closure_subset fun μ _ => ?_
    exfalso
    have h1 := measure_univ (μ := (μ : Measure (E × E)))
    rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
    exact zero_ne_one h1
  haveI : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  obtain ⟨xs, hxs⟩ := TopologicalSpace.exists_dense_seq E
  -- bounded continuous versions
  let lipB : ∀ f : E → ℝ, LipschitzWith 1 f → BoundedContinuousFunction E ℝ := fun f hf =>
    BoundedContinuousFunction.ofNormedAddCommGroup f hf.continuous (|f (xs 0)| + C)
      (fun y => by rw [Real.norm_eq_abs]; exact OMA.W202.lip_abs_le C hC f hf (xs 0) y)
  let Φ : ℕ → List ℚ → BoundedContinuousFunction E ℝ := fun n l =>
    lipB (OMA.W202.phi xs l n) (OMA.W202.phi_lip xs l n)
  have hPcont : ∀ φ : BoundedContinuousFunction E ℝ, Continuous fun x => ∫ y, φ y ∂(π x) :=
    fun φ => (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).comp hπ
  let PB : BoundedContinuousFunction E ℝ → BoundedContinuousFunction E ℝ := fun φ =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ∫ y, φ y ∂(π x)) (hPcont φ) ‖φ‖
      (fun x => by
        have := norm_integral_le_of_norm_le_const (μ := π x) (f := fun y => φ y) (C := ‖φ‖)
          (Eventually.of_forall fun y => φ.norm_coe_le_norm y)
        simpa using this)
  let T : Set (ProbabilityMeasure (E × E)) :=
    {μ | (∀ f : E → ℝ, LipschitzWith 1 f → ∫ p, f p.1 ∂(μ : Measure (E × E)) - ∫ x, f x ∂(θ : Measure E) ≤ ε) ∧
      ∀ (n : ℕ) (l : List ℚ) (g : BoundedContinuousFunction E ℝ), (∀ x, 0 ≤ g x) →
        ∫ p, g p.1 * (Φ n l p.2 - PB (Φ n l) p.1 - ε) ∂(μ : Measure (E × E)) ≤ 0}
  have hfstint : ∀ (ρ : Measure (E × E)) (f : E → ℝ), Continuous f →
      ∫ x, f x ∂ρ.fst = ∫ p, f p.1 ∂ρ := by
    intro ρ f hf
    rw [Measure.fst, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have hTclosed : IsClosed T := by
    simp only [T, Set.setOf_and, Set.setOf_forall]
    refine IsClosed.inter (isClosed_iInter fun f => isClosed_iInter fun hf => isClosed_le ?_ continuous_const)
      (isClosed_iInter fun n => isClosed_iInter fun l => isClosed_iInter fun g =>
        isClosed_iInter fun hg => isClosed_le ?_ continuous_const)
    · exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        ((lipB f hf).compContinuous (ContinuousMap.fst))).sub continuous_const
    · exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        ((g.compContinuous ContinuousMap.fst) * ((Φ n l).compContinuous ContinuousMap.snd
          - (PB (Φ n l)).compContinuous ContinuousMap.fst - BoundedContinuousFunction.const _ ε))
  suffices hST : OMA.S_mo_265841.Admissible θ π ε = T by rw [hST]; exact hTclosed
  ext μ
  constructor
  · intro hμ
    let ρ : Measure (E × E) := μ
    let μ₁ : ProbabilityMeasure E := ⟨ρ.fst, inferInstance⟩
    have hdis : (μ : Measure (E × E)) = (μ₁ : Measure E).compProd ρ.condKernel :=
      (Measure.disintegrate ρ ρ.condKernel).symm
    obtain ⟨hW, hae⟩ := hμ μ₁ ρ.condKernel inferInstance hdis
    refine ⟨fun f hf => ?_, fun n l g hg => ?_⟩
    · have := hW f hf
      rw [← hfstint ρ f hf.continuous]
      exact this
    · rw [hdis, OMA.W202.H1]
      refine integral_nonpos_of_ae ?_
      filter_upwards [hae] with x hx
      have := hx (Φ n l) (OMA.W202.phi_lip xs l n)
      exact mul_nonpos_of_nonneg_of_nonpos (hg x) (by
        change ∫ y, Φ n l y ∂(ρ.condKernel x) - ∫ y, Φ n l y ∂(π x) - ε ≤ 0
        linarith)
  · intro hT μ₁ K hK hμK
    haveI := hK
    have hfst : (μ : Measure (E × E)).fst = μ₁ := by rw [hμK, Measure.fst_compProd]
    refine ⟨fun f hf => ?_, ?_⟩
    · have := hT.1 f hf
      rw [← hfstint _ f hf.continuous, hfst] at this
      exact this
    have hall : ∀ᵐ x ∂(μ₁ : Measure E), ∀ n l,
        ∫ y, Φ n l y ∂(K x) - ∫ y, Φ n l y ∂(π x) ≤ ε := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro l
      have hmeasK : Measurable fun x => ∫ y, Φ n l y ∂(K x) :=
        ((Φ n l).continuous.stronglyMeasurable.integral_kernel (κ := K)).measurable
      have hbd : ∀ x, ‖∫ y, Φ n l y ∂(K x) - PB (Φ n l) x - ε‖ ≤ ‖Φ n l‖ + ‖PB (Φ n l)‖ + |ε| := by
        intro x
        have h1 : ‖∫ y, Φ n l y ∂(K x)‖ ≤ ‖Φ n l‖ := by
          have := norm_integral_le_of_norm_le_const (μ := K x) (f := fun y => Φ n l y) (C := ‖Φ n l‖)
            (Eventually.of_forall fun y => (Φ n l).norm_coe_le_norm y)
          simpa using this
        have h2 := (PB (Φ n l)).norm_coe_le_norm x
        calc ‖∫ y, Φ n l y ∂(K x) - PB (Φ n l) x - ε‖
            ≤ ‖∫ y, Φ n l y ∂(K x) - PB (Φ n l) x‖ + ‖ε‖ := norm_sub_le _ _
          _ ≤ ‖∫ y, Φ n l y ∂(K x)‖ + ‖PB (Φ n l) x‖ + ‖ε‖ := by
              linarith [norm_sub_le (∫ y, Φ n l y ∂(K x)) (PB (Φ n l) x)]
          _ ≤ _ := by rw [Real.norm_eq_abs ε]; linarith
      have hle := OMA.W202.lemA (μ₁ : Measure E)
        (fun x => ∫ y, Φ n l y ∂(K x) - PB (Φ n l) x - ε)
        (Integrable.of_bound ((hmeasK.sub (PB (Φ n l)).continuous.measurable).sub
            measurable_const).aestronglyMeasurable (‖Φ n l‖ + ‖PB (Φ n l)‖ + |ε|)
          (Eventually.of_forall hbd))
        (‖Φ n l‖ + ‖PB (Φ n l)‖ + |ε|) (fun x => (Real.norm_eq_abs _).symm.le.trans (hbd x))
        (fun g hg => by
          have := hT.2 n l g hg
          rw [hμK, OMA.W202.H1] at this
          exact this)
      filter_upwards [hle] with x hx
      change ∫ y, Φ n l y ∂(K x) - ∫ y, Φ n l y ∂(π x) - ε ≤ 0 at hx
      linarith
    filter_upwards [hall] with x hx
    exact OMA.W202.lemB xs hxs C hC ε (K x) (π x) hx
