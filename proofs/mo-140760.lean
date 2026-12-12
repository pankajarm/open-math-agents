import OMAStatements.S_mo_140760
import Mathlib

-- Credit: @pankajarm
-- Proof strategy follows Bogachev, Measure Theory II, Thm 8.6.2 (signed Prokhorov):
-- backward via Mathlib's Prokhorov theorem on padded Jordan parts, forward via
-- Banach-Steinhaus (boundedness) and a sliding-hump argument (tightness).

namespace OMA.P140760

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

lemma eval_eq_of_eq (s : SignedMeasure X) (A B : Measure X) [IsFiniteMeasure A]
    [IsFiniteMeasure B] (h : s = A.toSignedMeasure - B.toSignedMeasure) (f : X →ᵇ ℝ) :
    OMA.S_mo_140760.evaluate s f = (∫ x, f x ∂A) - ∫ x, f x ∂B := by
  set P := s.toJordanDecomposition.posPart
  set N := s.toJordanDecomposition.negPart
  have hs : s = P.toSignedMeasure - N.toSignedMeasure := by
    conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition]
    rfl
  have key : P + B = A + N := by
    ext i hi
    have h1 := congrArg (fun t : SignedMeasure X => t i) (hs.symm.trans h)
    rw [Measure.toSignedMeasure_sub_apply hi, Measure.toSignedMeasure_sub_apply hi] at h1
    rw [Measure.add_apply, Measure.add_apply]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [Measure.real] at h1
    linarith
  have hi := congrArg (fun m : Measure X => ∫ x, f x ∂m) key
  rw [integral_add_measure (f.integrable _) (f.integrable _),
    integral_add_measure (f.integrable _) (f.integrable _)] at hi
  unfold OMA.S_mo_140760.evaluate
  change (∫ x, f x ∂P) - ∫ x, f x ∂N = _
  linarith

/-- normalized measure with a point mass added -/
noncomputable def padded (ν : Measure X) (M : ℝ≥0) (x0 : X) : Measure X :=
  ((M : ℝ≥0∞) + 1)⁻¹ • (ν + ((M : ℝ≥0∞) + 1 - ν univ) • Measure.dirac x0)

lemma padded_univ (ν : Measure X) (M : ℝ≥0) (x0 : X) (h : ν univ ≤ M) :
    padded ν M x0 univ = 1 := by
  unfold padded
  rw [Measure.smul_apply, Measure.add_apply, Measure.smul_apply,
    measure_univ (μ := Measure.dirac x0), smul_eq_mul,
    smul_eq_mul, mul_one, add_tsub_cancel_of_le (h.trans le_self_add)]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

lemma integral_padded (ν : Measure X) [IsFiniteMeasure ν] (M : ℝ≥0) (x0 : X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂ν = ((M : ℝ) + 1) * (∫ x, f x ∂(padded ν M x0))
      - ((M : ℝ≥0∞) + 1 - ν univ).toReal * f x0 := by
  unfold padded
  rw [integral_smul_measure, integral_add_measure (f.integrable _), integral_smul_measure,
    integral_dirac]
  · rw [ENNReal.toReal_inv, smul_eq_mul, smul_eq_mul]
    have : ((M : ℝ≥0∞) + 1).toReal = (M : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]; simp
    rw [this]
    field_simp
    ring
  · have : IsFiniteMeasure (((M : ℝ≥0∞) + 1 - ν univ) • Measure.dirac x0) := by
      constructor
      rw [Measure.smul_apply, measure_univ (μ := Measure.dirac x0), smul_eq_mul, mul_one]
      exact lt_of_le_of_lt tsub_le_self (by simp)
    exact f.integrable _

lemma padded_compl_le (ν : Measure X) (M : ℝ≥0) (x0 : X) (K : Set X) :
    padded ν M x0 (K ∪ {x0})ᶜ ≤ ν Kᶜ := by
  unfold padded
  rw [Measure.smul_apply, Measure.add_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [Measure.dirac_apply]
  have h0 : (K ∪ {x0})ᶜ.indicator (1 : X → ℝ≥0∞) x0 = 0 := by
    apply Set.indicator_of_notMem; simp
  rw [h0, mul_zero, add_zero]
  calc ((M : ℝ≥0∞) + 1)⁻¹ * ν (K ∪ {x0})ᶜ ≤ 1 * ν (K ∪ {x0})ᶜ := by
        gcongr
        exact ENNReal.inv_le_one.2 le_add_self
    _ ≤ ν Kᶜ := by rw [one_mul]; exact measure_mono (fun x hx => by simp only [mem_compl_iff, mem_union, not_or] at hx ⊢; exact hx.1)

end OMA.P140760

namespace OMA.P140760

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

lemma fin_smul {μ : Measure X} [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsFiniteMeasure (c • μ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩

lemma extract_two [TopologicalSpace.SeparableSpace X] (x0 : X) (ν ν' : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (ν n)] [∀ n, IsFiniteMeasure (ν' n)] (M : ℝ≥0)
    (hM : ∀ n, ν n univ ≤ M ∧ ν' n univ ≤ M)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ n, ν n Kᶜ ≤ ε ∧ ν' n Kᶜ ≤ ε) :
    ∃ (A B : Measure X), IsFiniteMeasure A ∧ IsFiniteMeasure B ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ f : X →ᵇ ℝ, Tendsto (fun n => (∫ x, f x ∂(ν (φ n))) - ∫ x, f x ∂(ν' (φ n))) atTop
        (𝓝 ((∫ x, f x ∂A) - ∫ x, f x ∂B)) := by
  let p : ℕ → ProbabilityMeasure X := fun n =>
    ⟨padded (ν n) M x0, ⟨padded_univ _ _ _ (hM n).1⟩⟩
  let q : ℕ → ProbabilityMeasure X := fun n =>
    ⟨padded (ν' n) M x0, ⟨padded_univ _ _ _ (hM n).2⟩⟩
  let c : ℕ → ℝ := fun n => ((M : ℝ≥0∞) + 1 - ν n univ).toReal
  let c' : ℕ → ℝ := fun n => ((M : ℝ≥0∞) + 1 - ν' n univ).toReal
  have hc : ∀ n, c n ∈ Icc (0 : ℝ) ((M : ℝ) + 1) := by
    intro n
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have : ((M : ℝ≥0∞) + 1).toReal = (M : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]; simp
    rw [← this]
    exact ENNReal.toReal_mono (by simp) tsub_le_self
  have hc' : ∀ n, c' n ∈ Icc (0 : ℝ) ((M : ℝ) + 1) := by
    intro n
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have : ((M : ℝ≥0∞) + 1).toReal = (M : ℝ) + 1 := by
      rw [ENNReal.toReal_add (by simp) (by simp)]; simp
    rw [← this]
    exact ENNReal.toReal_mono (by simp) tsub_le_self
  have tightP : ∀ (r : ℕ → ProbabilityMeasure X),
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ n, (r n : Measure X) Kᶜ ≤ ε) →
      IsCompact (closure (range r)) := by
    intro r hr
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hKr⟩ := hr ε hε
    refine ⟨K, hK, ?_⟩
    rintro μ ⟨μ', ⟨n, rfl⟩, rfl⟩
    exact hKr n
  have hp : IsCompact (closure (range p)) := by
    apply tightP
    intro ε hε
    obtain ⟨K, hK, hKn⟩ := ht ε hε
    refine ⟨K ∪ {x0}, hK.union isCompact_singleton, fun n => ?_⟩
    exact (padded_compl_le _ _ _ _).trans (hKn n).1
  have hq : IsCompact (closure (range q)) := by
    apply tightP
    intro ε hε
    obtain ⟨K, hK, hKn⟩ := ht ε hε
    refine ⟨K ∪ {x0}, hK.union isCompact_singleton, fun n => ?_⟩
    exact (padded_compl_le _ _ _ _).trans (hKn n).2
  let Z := closure (range p) ×ˢ closure (range q) ×ˢ Icc (0 : ℝ) ((M : ℝ) + 1) ×ˢ
    Icc (0 : ℝ) ((M : ℝ) + 1)
  have hZ : IsCompact Z := hp.prod (hq.prod (isCompact_Icc.prod isCompact_Icc))
  have hmem : ∀ n, (p n, q n, c n, c' n) ∈ Z := fun n =>
    ⟨subset_closure ⟨n, rfl⟩, subset_closure ⟨n, rfl⟩, hc n, hc' n⟩
  obtain ⟨zl, hzl, φ, hφ, hlim⟩ := hZ.isSeqCompact hmem
  obtain ⟨pl, ql, cl, cl'⟩ := zl
  have hcl : 0 ≤ cl := hzl.2.2.1.1
  have hcl' : 0 ≤ cl' := hzl.2.2.2.1
  have l1 : Tendsto (fun n => p (φ n)) atTop (𝓝 pl) :=
    (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun n => q (φ n)) atTop (𝓝 ql) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have l3 : Tendsto (fun n => c (φ n)) atTop (𝓝 cl) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  have l4 : Tendsto (fun n => c' (φ n)) atTop (𝓝 cl') :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp hlim
  haveI : IsFiniteMeasure (((M : ℝ≥0∞) + 1) • (pl : Measure X)) := fin_smul (by simp)
  haveI : IsFiniteMeasure (((M : ℝ≥0∞) + 1) • (ql : Measure X)) := fin_smul (by simp)
  haveI : IsFiniteMeasure (ENNReal.ofReal cl • Measure.dirac x0) := fin_smul (by simp)
  haveI : IsFiniteMeasure (ENNReal.ofReal cl' • Measure.dirac x0) := fin_smul (by simp)
  refine ⟨((M : ℝ≥0∞) + 1) • (pl : Measure X) + ENNReal.ofReal cl' • Measure.dirac x0,
    ((M : ℝ≥0∞) + 1) • (ql : Measure X) + ENNReal.ofReal cl • Measure.dirac x0,
    inferInstance, inferInstance, φ, hφ, fun f => ?_⟩
  have e1 : ∀ n, (∫ x, f x ∂(ν (φ n))) - ∫ x, f x ∂(ν' (φ n)) =
      ((M : ℝ) + 1) * (∫ x, f x ∂(p (φ n) : Measure X)) - c (φ n) * f x0 -
      (((M : ℝ) + 1) * (∫ x, f x ∂(q (φ n) : Measure X)) - c' (φ n) * f x0) := by
    intro n
    rw [integral_padded (ν (φ n)) M x0 f, integral_padded (ν' (φ n)) M x0 f]
    rfl
  have hMr : ((M : ℝ≥0∞) + 1).toReal = (M : ℝ) + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]; simp
  have e2 : (∫ x, f x ∂(((M : ℝ≥0∞) + 1) • (pl : Measure X) +
      ENNReal.ofReal cl' • Measure.dirac x0)) -
      ∫ x, f x ∂(((M : ℝ≥0∞) + 1) • (ql : Measure X) + ENNReal.ofReal cl • Measure.dirac x0) =
      ((M : ℝ) + 1) * (∫ x, f x ∂(pl : Measure X)) - cl * f x0 -
      (((M : ℝ) + 1) * (∫ x, f x ∂(ql : Measure X)) - cl' * f x0) := by
    rw [integral_add_measure (f.integrable _) (f.integrable _),
      integral_add_measure (f.integrable _) (f.integrable _),
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac, hMr, ENNReal.toReal_ofReal hcl,
      ENNReal.toReal_ofReal hcl', smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [e1]
  rw [e2]
  have i1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 l1) f
  have i2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 l2) f
  exact ((i1.const_mul _).sub (l3.mul_const _)).sub ((i2.const_mul _).sub (l4.mul_const _))

end OMA.P140760

namespace OMA.P140760

open MeasureTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal NNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

lemma integral_le_real_of_vanish (P : Measure X) [IsFiniteMeasure P] (h : X →ᵇ ℝ)
    (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (O : Set X) (hO : MeasurableSet O)
    (hv : ∀ x ∈ O, h x = 0) : 0 ≤ ∫ x, h x ∂P ∧ ∫ x, h x ∂P ≤ P.real Oᶜ := by
  refine ⟨integral_nonneg (fun x => (h01 x).1), ?_⟩
  rw [← integral_indicator_one hO.compl]
  apply integral_mono (h.integrable _) ((integrable_const (1 : ℝ)).indicator hO.compl)
  intro x
  by_cases hx : x ∈ O
  · rw [hv x hx, indicator_of_notMem (by simpa using hx)]
  · rw [indicator_of_mem (by simpa using hx)]; exact (h01 x).2

lemma abs_eval_le_of_vanish (P N : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure N]
    (h : X →ᵇ ℝ) (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (O : Set X) (hO : MeasurableSet O)
    (hv : ∀ x ∈ O, h x = 0) :
    |(∫ x, h x ∂P) - ∫ x, h x ∂N| ≤ P.real Oᶜ + N.real Oᶜ := by
  have a := integral_le_real_of_vanish P h h01 O hO hv
  have b := integral_le_real_of_vanish N h h01 O hO hv
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

lemma big_compact [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (P N : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure N]
    (hs : P ⟂ₘ N) (G : Set X) (hG : MeasurableSet G) (η : ℝ) (hη : 0 < η) :
    ∃ C ⊆ G, IsCompact C ∧ N C = 0 ∧ P.real G - η < P.real C := by
  set E := G ∩ hs.nullSetᶜ
  have hE : MeasurableSet E := hG.inter hs.measurableSet_nullSet.compl
  obtain ⟨C, hCE, hC, hPC⟩ := hE.exists_isCompact_sdiff_lt (μ := P) (by finiteness)
    (ε := ENNReal.ofReal η) (by simpa using hη)
  refine ⟨C, hCE.trans inter_subset_left, hC, ?_, ?_⟩
  · exact measure_mono_null (hCE.trans inter_subset_right) hs.measure_compl_nullSet
  · have h1 : P.real G = P.real E := by
      have : P.real G = P.real E + P.real (G \ hs.nullSetᶜ) := by
        rw [← measureReal_union _ (hG.diff hs.measurableSet_nullSet.compl)]
        · congr 1; ext x; simp only [E, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
        · exact disjoint_left.2 (fun x h1 h2 => h2.2 h1.2)
      have h0 : P.real (G \ hs.nullSetᶜ) = 0 := by
        rw [measureReal_eq_zero_iff]
        exact measure_mono_null (fun x hx => by simpa using hx.2) hs.measure_nullSet
      linarith
    have h2 : P.real E ≤ P.real C + P.real (E \ C) := by
      rw [← measureReal_union disjoint_sdiff_right (hE.diff hC.measurableSet)]
      exact measureReal_mono (fun x hx => by by_cases h : x ∈ C <;> simp [h, hx])
    have h3 : P.real (E \ C) < η := by
      rw [Measure.real]
      exact (ENNReal.toReal_lt_toReal (by finiteness) (by simp)).2 hPC |>.trans_le
        (by simp [hη.le])
    linarith

lemma hump (P N : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure N]
    (C U : Set X) (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) (hN : N C = 0)
    (η : ℝ) (hη : 0 < η) :
    ∃ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x ∉ U, g x = 0) ∧
      P.real C - η ≤ (∫ x, g x ∂P) - ∫ x, g x ∂N := by
  obtain ⟨r0, hr0, hr0U⟩ := hC.exists_thickening_subset_open hU hCU
  have ht := tendsto_measure_thickening_of_isClosed (μ := N) (s := C)
    ⟨1, one_pos, by finiteness⟩ hC.isClosed
  rw [hN] at ht
  have ev1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), N (thickening r C) < ENNReal.ofReal η :=
    ht.eventually (gt_mem_nhds (by simpa using hη))
  have ev2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < r0 :=
    nhdsWithin_le_nhds (gt_mem_nhds hr0)
  have ev3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, h1, h2, h3⟩ := (ev1.and (ev2.and ev3)).exists
  have hsub : thickening r C ⊆ U := (thickening_mono h2.le C).trans hr0U
  let t := thickenedIndicator h3 C
  have t01 : ∀ x, 0 ≤ (t x : ℝ) ∧ (t x : ℝ) ≤ 1 :=
    fun x => ⟨(t x).2, by exact_mod_cast thickenedIndicator_le_one h3 C x⟩
  let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => (t x : ℝ), NNReal.continuous_coe.comp t.continuous⟩ 1 (by
      intro x y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]; constructor <;> linarith [t01 x, t01 y])
  have gx : ∀ x, g x = (t x : ℝ) := fun x => rfl
  refine ⟨g, fun x => by rw [gx]; exact t01 x, fun x hx => ?_, ?_⟩
  · rw [gx]
    have : t x = 0 := thickenedIndicator_zero h3 C (fun h => hx (hsub h))
    simp [this]
  · have hT : MeasurableSet (thickening r C) := isOpen_thickening.measurableSet
    have a1 : P.real C ≤ ∫ x, g x ∂P := by
      rw [← integral_indicator_one hC.measurableSet]
      apply integral_mono ((integrable_const (1 : ℝ)).indicator hC.measurableSet)
        (g.integrable _)
      intro x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx, gx, thickenedIndicator_one h3 C hx]; simp
      · rw [indicator_of_notMem hx]; exact (t01 x).1
    have a2 : ∫ x, g x ∂N ≤ N.real (thickening r C) := by
      have := integral_le_real_of_vanish N g (fun x => by rw [gx]; exact t01 x)
        (thickening r C)ᶜ hT.compl (fun x hx => by
          rw [gx]
          have : t x = 0 := thickenedIndicator_zero h3 C hx
          simp [this])
      simpa using this.2
    have a3 : N.real (thickening r C) < η := by
      rw [Measure.real]
      exact (ENNReal.toReal_lt_toReal (by finiteness) (by simp)).2 h1 |>.trans_le
        (by simp [hη.le])
    linarith

lemma tendsto_real_compl (m : Measure X) [IsFiniteMeasure m] (B : ℕ → Set X)
    (hB : Monotone B) (hBm : ∀ k, MeasurableSet (B k)) (hcov : ∀ x, ∃ k, x ∈ B k) :
    Tendsto (fun k => m.real (B k)ᶜ) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := m) (s := fun k => (B k)ᶜ)
    (fun k => (hBm k).compl.nullMeasurableSet) (fun i j hij => compl_subset_compl.2 (hB hij))
    ⟨0, by finiteness⟩
  have he : (⋂ k, (B k)ᶜ) = ∅ := by
    ext x; simp only [mem_iInter, mem_compl_iff, mem_empty_iff_false, iff_false, not_forall,
      not_not]; exact hcov x
  rw [he, measure_empty] at h
  have := (ENNReal.tendsto_toReal (by simp)).comp h
  simpa [Function.comp_def, Measure.real] using this

end OMA.P140760

namespace OMA.P140760

open MeasureTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal NNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

noncomputable def evalCLM (s : SignedMeasure X) : (X →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => OMA.S_mo_140760.evaluate s f
      map_add' := by
        intro f g
        unfold OMA.S_mo_140760.evaluate
        simp only [coe_add, Pi.add_apply]
        rw [integral_add (f.integrable _) (g.integrable _),
          integral_add (f.integrable _) (g.integrable _)]
        ring
      map_smul' := by
        intro c f
        unfold OMA.S_mo_140760.evaluate
        simp only [coe_smul, smul_eq_mul, RingHom.id_apply]
        rw [integral_const_mul, integral_const_mul]
        ring }
    (s.toJordanDecomposition.posPart.real univ + s.toJordanDecomposition.negPart.real univ)
    (by
      intro f
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      unfold OMA.S_mo_140760.evaluate
      have a := norm_integral_le_mul_norm s.toJordanDecomposition.posPart f
      have b := norm_integral_le_mul_norm s.toJordanDecomposition.negPart f
      rw [Real.norm_eq_abs] at a b ⊢
      calc _ ≤ |∫ x, f x ∂s.toJordanDecomposition.posPart| +
            |∫ x, f x ∂s.toJordanDecomposition.negPart| := abs_sub _ _
        _ ≤ _ := by rw [add_mul]; exact add_le_add a b)

lemma evalCLM_apply (s : SignedMeasure X) (f : X →ᵇ ℝ) :
    evalCLM s f = OMA.S_mo_140760.evaluate s f := rfl

lemma tv_toReal (s : SignedMeasure X) (A : Set X) :
    (s.totalVariation A).toReal =
      s.toJordanDecomposition.posPart.real A + s.toJordanDecomposition.negPart.real A := by
  change (s.toJordanDecomposition.posPart A + s.toJordanDecomposition.negPart A).toReal = _
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  rfl

lemma tv_le_norm [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (s : SignedMeasure X) :
    (s.totalVariation univ).toReal ≤ 2 * ‖evalCLM s‖ + 4 := by
  rw [tv_toReal]
  set P := s.toJordanDecomposition.posPart
  set N := s.toJordanDecomposition.negPart
  have hs : P ⟂ₘ N := s.toJordanDecomposition.mutuallySingular
  have hnorm : ∀ g : X →ᵇ ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) → |evalCLM s g| ≤ ‖evalCLM s‖ := by
    intro g g01
    have hg : ‖g‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2
      (fun x => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [g01 x])
    have := (evalCLM s).le_opNorm g
    rw [Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (evalCLM s)]
  have k1 : P.real univ ≤ ‖evalCLM s‖ + 2 := by
    obtain ⟨C, -, hC, hNC, hPC⟩ := big_compact P N hs univ MeasurableSet.univ 1 one_pos
    obtain ⟨g, g01, -, hg⟩ := hump P N C univ hC isOpen_univ (subset_univ _) hNC 1 one_pos
    have e : evalCLM s g = (∫ x, g x ∂P) - ∫ x, g x ∂N := rfl
    have := hnorm g g01
    rw [e, abs_le] at this
    linarith
  have k2 : N.real univ ≤ ‖evalCLM s‖ + 2 := by
    obtain ⟨C, -, hC, hNC, hPC⟩ := big_compact N P hs.symm univ MeasurableSet.univ 1 one_pos
    obtain ⟨g, g01, -, hg⟩ := hump N P C univ hC isOpen_univ (subset_univ _) hNC 1 one_pos
    have e : evalCLM s g = (∫ x, g x ∂P) - ∫ x, g x ∂N := rfl
    have := hnorm g g01
    rw [e, abs_le] at this
    linarith
  linarith

lemma bounded_of_seq [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (S : Set (SignedMeasure X))
    (hseq : ∀ a : ℕ → SignedMeasure X, (∀ n, a n ∈ S) →
        ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
          ∀ f : X →ᵇ ℝ, Tendsto (fun n => OMA.S_mo_140760.evaluate (a (φ n)) f) atTop
            (𝓝 (OMA.S_mo_140760.evaluate μ f))) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ μ ∈ S, μ.totalVariation univ ≤ M := by
  by_contra hcon
  push Not at hcon
  have : ∀ n : ℕ, ∃ s ∈ S, (n : ℝ≥0∞) < s.totalVariation univ :=
    fun n => hcon n (by simp)
  choose a haS ha using this
  obtain ⟨μ, φ, hφ, hlim⟩ := hseq a haS
  have pb : ∀ f, ∃ C, ∀ n, ‖evalCLM (a (φ n)) f‖ ≤ C := by
    intro f
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (hlim f))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  obtain ⟨C', hC'⟩ := banach_steinhaus pb
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C' + 4)
  have h1 := ha (φ n)
  have h2 := (tv_le_norm (a (φ n))).trans (by linarith [hC' n] :
    2 * ‖evalCLM (a (φ n))‖ + 4 ≤ 2 * C' + 4)
  have h3 : ((φ n : ℕ) : ℝ) < ((a (φ n)).totalVariation univ).toReal := by
    have := (ENNReal.toReal_lt_toReal (by simp) (by finiteness)).2 h1
    simpa using this
  have h4 : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ.id_le n
  linarith

lemma backward [TopologicalSpace.SeparableSpace X] (S : Set (SignedMeasure X))
    (hb : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ μ ∈ S, μ.totalVariation univ ≤ M)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ.totalVariation Kᶜ ≤ ε) :
    ∀ a : ℕ → SignedMeasure X, (∀ n, a n ∈ S) →
        ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
          ∀ f : X →ᵇ ℝ, Tendsto (fun n => OMA.S_mo_140760.evaluate (a (φ n)) f) atTop
            (𝓝 (OMA.S_mo_140760.evaluate μ f)) := by
  intro a haS
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨0, id, strictMono_id, fun f => ?_⟩
    have : ∀ s : SignedMeasure X, OMA.S_mo_140760.evaluate s f = 0 := by
      intro s
      unfold OMA.S_mo_140760.evaluate
      simp [Measure.eq_zero_of_isEmpty]
    simp only [this]
    exact tendsto_const_nhds
  obtain ⟨x0⟩ := hX
  obtain ⟨M, hMt, hM⟩ := hb
  lift M to ℝ≥0 using hMt.ne
  let ν : ℕ → Measure X := fun n => (a n).toJordanDecomposition.posPart
  let ν' : ℕ → Measure X := fun n => (a n).toJordanDecomposition.negPart
  have hbd : ∀ n, ν n univ ≤ M ∧ ν' n univ ≤ M := by
    intro n
    have := hM (a n) (haS n)
    change (a n).toJordanDecomposition.posPart univ +
      (a n).toJordanDecomposition.negPart univ ≤ M at this
    exact ⟨le_trans le_self_add this, le_trans le_add_self this⟩
  have htt : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ n, ν n Kᶜ ≤ ε ∧ ν' n Kᶜ ≤ ε := by
    intro ε hε
    obtain ⟨K, hK, hKS⟩ := ht ε hε
    refine ⟨K, hK, fun n => ?_⟩
    have := hKS (a n) (haS n)
    change (a n).toJordanDecomposition.posPart Kᶜ +
      (a n).toJordanDecomposition.negPart Kᶜ ≤ ε at this
    exact ⟨le_trans le_self_add this, le_trans le_add_self this⟩
  obtain ⟨A, B, hA, hB, φ, hφ, hlim⟩ := extract_two x0 ν ν' M hbd htt
  refine ⟨A.toSignedMeasure - B.toSignedMeasure, φ, hφ, fun f => ?_⟩
  rw [eval_eq_of_eq _ A B rfl f]
  exact hlim f

end OMA.P140760

namespace OMA.P140760

open MeasureTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal NNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

lemma isClosed_finite_closedBalls (D : ℕ → X) (r : ℝ) (m : ℕ) :
    IsClosed (⋃ i ≤ m, closedBall (D i) r) := by
  simp_rw [← Set.mem_Iic]
  exact Finite.isClosed_biUnion (finite_Iic _) (fun _ _ => isClosed_closedBall)

lemma tight_of_balls [CompleteSpace X] (D : ℕ → X) (S : Set (SignedMeasure X))
    (H : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ m, ∀ s ∈ S,
      s.totalVariation (⋃ i ≤ m, ball (D i) δ)ᶜ ≤ ε) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ s ∈ S, s.totalVariation Kᶜ ≤ ε := by
  intro ε hε
  have hk : ∀ k : ℕ, ∃ m, ∀ s ∈ S, s.totalVariation
      (⋃ i ≤ m, ball (D i) (1 / ((k : ℝ) + 1)))ᶜ ≤ ε * 2 ^ (-1 - k : ℤ) := by
    intro k
    apply H _ (by positivity)
    exact ENNReal.mul_pos hε.ne' (ENNReal.zpow_pos (by simp) (by simp) _).ne'
  choose km hkm using hk
  let K := ⋂ k : ℕ, ⋃ i ≤ km k, closedBall (D i) (1 / ((k : ℝ) + 1))
  refine ⟨K, ?_, fun s hs => ?_⟩
  · apply TotallyBounded.isCompact_of_isClosed
    · rw [Metric.totallyBounded_iff]
      intro r hr
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
      refine ⟨D '' Iic (km k), (finite_Iic _).image _, ?_⟩
      intro x hx
      have hx' := mem_iInter.1 hx k
      simp only [mem_iUnion, mem_closedBall, exists_prop] at hx'
      obtain ⟨i, hi, hxi⟩ := hx'
      simp only [mem_image, mem_Iic, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right,
        mem_iUnion, mem_ball, exists_prop]
      exact ⟨i, hi, lt_of_le_of_lt hxi hk⟩
    · exact isClosed_iInter fun k => isClosed_finite_closedBalls D _ _
  · calc s.totalVariation Kᶜ
        = s.totalVariation (⋃ k : ℕ, (⋃ i ≤ km k, closedBall (D i) (1 / ((k : ℝ) + 1)))ᶜ) := by
          simp only [K, compl_iInter]
      _ ≤ ∑' k : ℕ, s.totalVariation (⋃ i ≤ km k, closedBall (D i) (1 / ((k : ℝ) + 1)))ᶜ :=
          measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ε * 2 ^ (-1 - k : ℤ) := by
          refine ENNReal.tsum_le_tsum fun k => le_trans (measure_mono ?_) (hkm k s hs)
          apply compl_subset_compl.2
          exact iUnion₂_mono fun i _ => ball_subset_closedBall
      _ = ε := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_two_zpow_neg_add_one, mul_one]

end OMA.P140760

namespace OMA.P140760

open MeasureTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal NNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

lemma hump_claim [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (D : ℕ → X) (hD : DenseRange D) (δ : ℝ) (hδ : 0 < δ) (ε η : ℝ) (hη : 0 < η)
    (P N : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure N] (hs : P ⟂ₘ N) (m : ℕ)
    (hP : ε / 2 < P.real (⋃ i ≤ m, ball (D i) δ)ᶜ) :
    ∃ f : X →ᵇ ℝ, ∃ m', m < m' ∧ ε / 2 - η ≤ (∫ x, f x ∂P) - ∫ x, f x ∂N ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ x ∈ ⋃ i ≤ m, ball (D i) (δ / 2), f x = 0) ∧
      (∀ x ∉ ⋃ i ≤ m', ball (D i) (δ / 2), f x = 0) ∧
      P.real (⋃ i ≤ m', ball (D i) (δ / 2))ᶜ + N.real (⋃ i ≤ m', ball (D i) (δ / 2))ᶜ < η := by
  let B : ℕ → Set X := fun k => ⋃ i ≤ k, ball (D i) (δ / 2)
  have hBo : ∀ k, IsOpen (B k) := fun k => isOpen_biUnion fun _ _ => isOpen_ball
  have hBm : Monotone B := fun a b hab => iUnion₂_mono' fun i hi => ⟨i, hi.trans hab, le_rfl⟩
  have hBc : ∀ x, ∃ k, x ∈ B k := by
    intro x
    obtain ⟨i, hi⟩ := hD.exists_dist_lt x (half_pos hδ)
    exact ⟨i, mem_iUnion₂.2 ⟨i, le_rfl, by rw [mem_ball]; exact hi⟩⟩
  have hAo : IsOpen (⋃ i ≤ m, ball (D i) δ) := isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨C, hCA, hC, hNC, hPC⟩ := big_compact P N hs _ hAo.measurableSet.compl (η / 2)
    (half_pos hη)
  obtain ⟨k0, hk0⟩ : ∃ k, C ⊆ B k := by
    apply hC.elim_directed_cover B hBo
    · intro x _; exact mem_iUnion.2 (hBc x)
    · exact hBm.directed_le
  have ev : ∀ᶠ k in atTop, m < k ∧ C ⊆ B k ∧ P.real (B k)ᶜ + N.real (B k)ᶜ < η := by
    have t := (tendsto_real_compl P B hBm (fun k => (hBo k).measurableSet) hBc).add
      (tendsto_real_compl N B hBm (fun k => (hBo k).measurableSet) hBc)
    rw [add_zero] at t
    filter_upwards [eventually_gt_atTop m, eventually_ge_atTop k0,
      t.eventually (gt_mem_nhds hη)] with k h1 h2 h3
    exact ⟨h1, hk0.trans (hBm h2), h3⟩
  obtain ⟨k, hk1, hk2, hk3⟩ := ev.exists
  let Cm := ⋃ i ≤ m, closedBall (D i) (δ / 2)
  have hCm : IsClosed Cm := isClosed_finite_closedBalls D _ _
  have hBCm : B m ⊆ Cm := iUnion₂_mono fun i _ => ball_subset_closedBall
  have hCmA : Cm ⊆ ⋃ i ≤ m, ball (D i) δ :=
    iUnion₂_mono fun i _ => closedBall_subset_ball (by linarith)
  let U := B k ∩ Cmᶜ
  have hU : IsOpen U := (hBo k).inter hCm.isOpen_compl
  have hCU : C ⊆ U := fun x hx => ⟨hk2 hx, fun h => hCA hx (hCmA h)⟩
  obtain ⟨g, g01, gv, hg⟩ := hump P N C U hC hU hCU hNC (η / 2) (half_pos hη)
  refine ⟨g, k, hk1, by linarith, g01, fun x hx => gv x (fun h => h.2 (hBCm hx)),
    fun x hx => gv x (fun h => hx h.1), hk3⟩

end OMA.P140760

namespace OMA.P140760

open MeasureTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal NNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

lemma eval_def (s : SignedMeasure X) (f : X →ᵇ ℝ) :
    OMA.S_mo_140760.evaluate s f = (∫ x, f x ∂s.toJordanDecomposition.posPart) -
      ∫ x, f x ∂s.toJordanDecomposition.negPart := rfl

set_option maxHeartbeats 1000000 in
lemma hump_contra (B : ℕ → Set X) (hBm : Monotone B) (hBo : ∀ k, IsOpen (B k))
    (hBc : ∀ x, ∃ k, x ∈ B k) (ε η : ℝ) (hε : 0 < ε) (hη : η = ε / 16)
    (b : ℕ → SignedMeasure X) (μ : SignedMeasure X)
    (hconv : ∀ f : X →ᵇ ℝ, Tendsto (fun n => OMA.S_mo_140760.evaluate (b n) f) atTop
      (𝓝 (OMA.S_mo_140760.evaluate μ f)))
    (M Nn : ℕ → ℕ) (hM : StrictMono M) (hN : StrictMono Nn) (Fj G : ℕ → X →ᵇ ℝ)
    (hG0 : G 0 = 0) (hGs : ∀ j, G (j + 1) = G j + Fj j)
    (P1 : ∀ j, |OMA.S_mo_140760.evaluate (b (Nn j)) (G j) -
      OMA.S_mo_140760.evaluate μ (G j)| < η)
    (P2 : ∀ j, ε / 2 - η ≤ |OMA.S_mo_140760.evaluate (b (Nn j)) (Fj j)|)
    (P3 : ∀ j x, 0 ≤ Fj j x ∧ Fj j x ≤ 1)
    (P4 : ∀ j, ∀ x ∈ B (M j), Fj j x = 0)
    (P5 : ∀ j, ∀ x ∉ B (M (j + 1)), Fj j x = 0)
    (P6 : ∀ j, (b (Nn j)).toJordanDecomposition.posPart.real (B (M (j + 1)))ᶜ +
      (b (Nn j)).toJordanDecomposition.negPart.real (B (M (j + 1)))ᶜ < η) : False := by
  have supp : ∀ j x, Fj j x ≠ 0 → x ∈ B (M (j + 1)) ∧ x ∉ B (M j) := by
    intro j x hx
    exact ⟨by_contra fun h => hx (P5 j x h), fun h => hx (P4 j x h)⟩
  have uniq : ∀ j k x, Fj j x ≠ 0 → Fj k x ≠ 0 → j = k := by
    have aux : ∀ j k x, j < k → Fj j x ≠ 0 → Fj k x ≠ 0 → False := by
      intro j k x hjk hj hk
      exact (supp k x hk).2 (hBm (hM.monotone (Nat.succ_le_of_lt hjk)) (supp j x hj).1)
    intro j k x hj hk
    rcases lt_trichotomy j k with h | h | h
    · exact (aux j k x h hj hk).elim
    · exact h
    · exact (aux k j x h hk hj).elim
  have locfin : LocallyFinite fun j => Function.support (Fj j) := by
    intro x
    obtain ⟨k, hk⟩ := hBc x
    refine ⟨B k, (hBo k).mem_nhds hk, (finite_lt_nat k).subset ?_⟩
    rintro j ⟨y, hy1, hy2⟩
    simp only [mem_ofPred_eq]
    by_contra hjk
    push Not at hjk
    have : k ≤ M j := hjk.trans (hM.id_le j)
    exact hy1 (P4 j y (hBm this hy2))
  have value : ∀ x, (∃ k, Fj k x ≠ 0 ∧ (∑ᶠ j, Fj j x) = Fj k x ∧ ∀ j ≠ k, Fj j x = 0) ∨
      ((∑ᶠ j, Fj j x) = 0 ∧ ∀ j, Fj j x = 0) := by
    intro x
    by_cases h : ∃ k, Fj k x ≠ 0
    · obtain ⟨k, hk⟩ := h
      have hz : ∀ j ≠ k, Fj j x = 0 := by
        intro j hj
        by_contra hne
        exact hj (uniq j k x hne hk)
      exact Or.inl ⟨k, hk, finsum_eq_single _ k hz, hz⟩
    · push Not at h
      exact Or.inr ⟨by simp [h], h⟩
  have F01 : ∀ x, 0 ≤ (∑ᶠ j, Fj j x) ∧ (∑ᶠ j, Fj j x) ≤ 1 := by
    intro x
    rcases value x with ⟨k, -, h, -⟩ | ⟨h, -⟩
    · rw [h]; exact P3 k x
    · rw [h]; exact ⟨le_rfl, zero_le_one⟩
  have Fcont : Continuous fun x => ∑ᶠ j, Fj j x :=
    continuous_finsum (fun j => (Fj j).continuous) locfin
  let F : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨fun x => ∑ᶠ j, Fj j x, Fcont⟩ 1 (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    rw [abs_le]; constructor <;> linarith [F01 x, F01 y])
  have hFx : ∀ x, F x = ∑ᶠ j, Fj j x := fun x => rfl
  have Gsum : ∀ j x, G j x = ∑ l ∈ Finset.range j, Fj l x := by
    intro j
    induction j with
    | zero => intro x; simp [hG0]
    | succ j ih => intro x; rw [hGs, coe_add, Pi.add_apply, ih, Finset.sum_range_succ]
  let H : ℕ → X →ᵇ ℝ := fun j => F - G (j + 1)
  have H01 : ∀ j x, (0 ≤ H j x ∧ H j x ≤ 1) ∧ (x ∈ B (M (j + 1)) → H j x = 0) := by
    intro j x
    have hHx : H j x = F x - ∑ l ∈ Finset.range (j + 1), Fj l x := by
      simp only [H, coe_sub, Pi.sub_apply, Gsum]
    rcases value x with ⟨k, hk, hv, hz⟩ | ⟨hv, hz⟩
    · rw [hFx, hv] at hHx
      by_cases hkj : k < j + 1
      · have : ∑ l ∈ Finset.range (j + 1), Fj l x = Fj k x :=
          Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hkj) (fun l _ hl => hz l hl)
        rw [this, sub_self] at hHx
        rw [hHx]; exact ⟨⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩
      · have : ∑ l ∈ Finset.range (j + 1), Fj l x = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          apply hz l
          intro hlk; rw [hlk] at hl; exact hkj (Finset.mem_range.1 hl)
        rw [this, sub_zero] at hHx
        rw [hHx]
        refine ⟨P3 k x, fun hx => ?_⟩
        push Not at hkj
        exact absurd (hBm (hM.monotone hkj) hx) (supp k x hk).2
    · rw [hFx, hv, Finset.sum_eq_zero (fun l _ => hz l), sub_zero] at hHx
      rw [hHx]; exact ⟨⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩
  have decomp : ∀ (s : SignedMeasure X) j,
      OMA.S_mo_140760.evaluate s F = OMA.S_mo_140760.evaluate s (G j) +
        OMA.S_mo_140760.evaluate s (Fj j) + OMA.S_mo_140760.evaluate s (H j) := by
    intro s j
    rw [← evalCLM_apply, ← evalCLM_apply, ← evalCLM_apply, ← evalCLM_apply,
      ← map_add, ← map_add]
    congr 1
    simp only [H, hGs]
    abel
  have vanish : ∀ (s : SignedMeasure X) (h : X →ᵇ ℝ) (O : Set X), IsOpen O →
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) → (∀ x ∈ O, h x = 0) →
      |OMA.S_mo_140760.evaluate s h| ≤ s.toJordanDecomposition.posPart.real Oᶜ +
        s.toJordanDecomposition.negPart.real Oᶜ := by
    intro s h O hO h01 hv
    rw [eval_def]
    exact abs_eval_le_of_vanish _ _ h h01 O hO.measurableSet hv
  -- limits
  have lim_e : Tendsto (fun j => OMA.S_mo_140760.evaluate (b (Nn j)) F -
      OMA.S_mo_140760.evaluate μ F) atTop (𝓝 0) := by
    have := ((hconv F).comp hN.tendsto_atTop).sub_const (OMA.S_mo_140760.evaluate μ F)
    simpa using this
  have lim_t : Tendsto (fun j => μ.toJordanDecomposition.posPart.real (B (M j))ᶜ +
      μ.toJordanDecomposition.negPart.real (B (M j))ᶜ) atTop (𝓝 0) := by
    have t := (tendsto_real_compl μ.toJordanDecomposition.posPart B hBm
      (fun k => (hBo k).measurableSet) hBc).add
      (tendsto_real_compl μ.toJordanDecomposition.negPart B hBm
        (fun k => (hBo k).measurableSet) hBc)
    rw [add_zero] at t
    exact t.comp hM.tendsto_atTop
  have lim_t1 := lim_t.comp (tendsto_add_atTop_nat 1)
  have hε8 : 0 < ε / 8 := by positivity
  have hε16 : 0 < ε / 16 := by positivity
  obtain ⟨j, hj1, hj2, hj3⟩ := ((lim_e.eventually (Metric.ball_mem_nhds _ hε8)).and
    ((lim_t.eventually (gt_mem_nhds hε16)).and (lim_t1.eventually (gt_mem_nhds hε16)))).exists
  simp only [Function.comp_apply, Real.dist_eq, sub_zero] at hj1 hj2 hj3
  have d1 := decomp (b (Nn j)) j
  have d2 := decomp μ j
  have v1 := vanish μ (Fj j) (B (M j)) (hBo _) (P3 j) (P4 j)
  have v2 := vanish μ (H j) (B (M (j + 1))) (hBo _) (fun x => (H01 j x).1)
    (fun x hx => (H01 j x).2 hx)
  have v3 := vanish (b (Nn j)) (H j) (B (M (j + 1))) (hBo _) (fun x => (H01 j x).1)
    (fun x hx => (H01 j x).2 hx)
  have p1 := P1 j
  have p2 := P2 j
  have p6 := P6 j
  rw [abs_lt] at hj1 p1
  rw [abs_le] at v1 v2 v3
  rcases le_abs'.1 p2 with h | h <;> linarith

end OMA.P140760

namespace OMA.P140760

open MeasureTheory Set Filter Topology BoundedContinuousFunction Metric
open scoped ENNReal NNReal

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

set_option maxHeartbeats 1000000 in
lemma no_escape [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (D : ℕ → X) (hD : DenseRange D) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε)
    (b : ℕ → SignedMeasure X) (μ : SignedMeasure X)
    (hconv : ∀ f : X →ᵇ ℝ, Tendsto (fun n => OMA.S_mo_140760.evaluate (b n) f) atTop
      (𝓝 (OMA.S_mo_140760.evaluate μ f)))
    (hbig : ∀ n, ε < ((b n).totalVariation (⋃ i ≤ n, ball (D i) δ)ᶜ).toReal) : False := by
  set η := ε / 16 with hη
  have hηpos : 0 < η := by positivity
  let B : ℕ → Set X := fun k => ⋃ i ≤ k, ball (D i) (δ / 2)
  have hBo : ∀ k, IsOpen (B k) := fun k => isOpen_biUnion fun _ _ => isOpen_ball
  have hBm : Monotone B := fun a b hab => iUnion₂_mono' fun i hi => ⟨i, hi.trans hab, le_rfl⟩
  have hBc : ∀ x, ∃ k, x ∈ B k := by
    intro x
    obtain ⟨i, hi⟩ := hD.exists_dist_lt x (half_pos hδ)
    exact ⟨i, mem_iUnion₂.2 ⟨i, le_rfl, by rw [mem_ball]; exact hi⟩⟩
  have hAm : Monotone (fun k => ⋃ i ≤ k, ball (D i) δ) :=
    fun a b hab => iUnion₂_mono' fun i hi => ⟨i, hi.trans hab, le_rfl⟩
  have step : ∀ (m n0 : ℕ) (G : X →ᵇ ℝ), ∃ n, n0 < n ∧ ∃ f : X →ᵇ ℝ, ∃ m', m < m' ∧
      |OMA.S_mo_140760.evaluate (b n) G - OMA.S_mo_140760.evaluate μ G| < η ∧
      ε / 2 - η ≤ |OMA.S_mo_140760.evaluate (b n) f| ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x ∈ B m, f x = 0) ∧ (∀ x ∉ B m', f x = 0) ∧
      (b n).toJordanDecomposition.posPart.real (B m')ᶜ +
        (b n).toJordanDecomposition.negPart.real (B m')ᶜ < η := by
    intro m n0 G
    have ev := (hconv G).eventually (Metric.ball_mem_nhds _ hηpos)
    obtain ⟨n, hn1, hn2⟩ := (ev.and (eventually_ge_atTop (max (n0 + 1) m))).exists
    simp only [Real.dist_eq] at hn1
    refine ⟨n, by omega, ?_⟩
    set P := (b n).toJordanDecomposition.posPart
    set N := (b n).toJordanDecomposition.negPart
    have hs : P ⟂ₘ N := (b n).toJordanDecomposition.mutuallySingular
    have hbig' : ε < P.real (⋃ i ≤ m, ball (D i) δ)ᶜ + N.real (⋃ i ≤ m, ball (D i) δ)ᶜ := by
      have := hbig n
      rw [tv_toReal] at this
      have hsub : (⋃ i ≤ n, ball (D i) δ)ᶜ ⊆ (⋃ i ≤ m, ball (D i) δ)ᶜ :=
        compl_subset_compl.2 (hAm (le_of_max_le_right hn2))
      have e1 : P.real (⋃ i ≤ n, ball (D i) δ)ᶜ ≤ P.real (⋃ i ≤ m, ball (D i) δ)ᶜ :=
        measureReal_mono hsub
      have e2 : N.real (⋃ i ≤ n, ball (D i) δ)ᶜ ≤ N.real (⋃ i ≤ m, ball (D i) δ)ᶜ :=
        measureReal_mono hsub
      linarith
    by_cases hPc : ε / 2 < P.real (⋃ i ≤ m, ball (D i) δ)ᶜ
    · obtain ⟨f, m', hm', hf, f01, fv1, fv2, ft⟩ :=
        hump_claim D hD δ hδ ε η hηpos P N hs m hPc
      exact ⟨f, m', hm', hn1, by rw [eval_def]; exact hf.trans (le_abs_self _), f01, fv1, fv2, ft⟩
    · have hNc : ε / 2 < N.real (⋃ i ≤ m, ball (D i) δ)ᶜ := by linarith
      obtain ⟨f, m', hm', hf, f01, fv1, fv2, ft⟩ :=
        hump_claim D hD δ hδ ε η hηpos N P hs.symm m hNc
      refine ⟨f, m', hm', hn1, ?_, f01, fv1, fv2, by linarith⟩
      rw [eval_def, abs_sub_comm]
      exact hf.trans (le_abs_self _)
  choose nf hnf ff mf hmf h1 h2 h3 h4 h5 h6 using step
  obtain ⟨st, hst0, hstS⟩ : ∃ st : ℕ → ℕ × ℕ × (X →ᵇ ℝ), st 0 = (0, 0, 0) ∧
      ∀ j, st (j + 1) = (mf (st j).1 (st j).2.1 (st j).2.2, nf (st j).1 (st j).2.1 (st j).2.2,
        (st j).2.2 + ff (st j).1 (st j).2.1 (st j).2.2) :=
    ⟨fun j => Nat.rec (0, 0, 0) (fun _ s => (mf s.1 s.2.1 s.2.2, nf s.1 s.2.1 s.2.2,
      s.2.2 + ff s.1 s.2.1 s.2.2)) j, rfl, fun j => rfl⟩
  let M : ℕ → ℕ := fun j => (st j).1
  let Nn : ℕ → ℕ := fun j => nf (st j).1 (st j).2.1 (st j).2.2
  let Fj : ℕ → X →ᵇ ℝ := fun j => ff (st j).1 (st j).2.1 (st j).2.2
  let G : ℕ → X →ᵇ ℝ := fun j => (st j).2.2
  have hMs : ∀ j, M (j + 1) = mf (st j).1 (st j).2.1 (st j).2.2 := fun j => by
    simp only [M, hstS]
  have hNs : ∀ j, (st (j + 1)).2.1 = Nn j := fun j => by simp only [Nn, hstS]
  have hMm : StrictMono M := strictMono_nat_of_lt_succ fun j => by
    rw [hMs]; exact hmf _ _ _
  have hNm : StrictMono Nn := strictMono_nat_of_lt_succ fun j =>
    calc Nn j = (st (j + 1)).2.1 := (hNs j).symm
      _ < Nn (j + 1) := hnf _ _ _
  have hG0 : G 0 = 0 := by simp only [G, hst0]
  have hGs : ∀ j, G (j + 1) = G j + Fj j := fun j => by simp only [G, Fj, hstS]
  exact hump_contra B hBm hBo hBc ε η hε rfl b μ hconv M Nn hMm hNm Fj G hG0 hGs
    (fun j => h1 _ _ _) (fun j => h2 _ _ _) (fun j => h3 _ _ _) (fun j => h4 _ _ _)
    (fun j x hx => h5 _ _ _ x (by rw [← hMs]; exact hx))
    (fun j => by rw [hMs]; exact h6 _ _ _)

lemma forward [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (S : Set (SignedMeasure X))
    (hseq : ∀ a : ℕ → SignedMeasure X, (∀ n, a n ∈ S) →
        ∃ (μ : SignedMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
          ∀ f : X →ᵇ ℝ, Tendsto (fun n => OMA.S_mo_140760.evaluate (a (φ n)) f) atTop
            (𝓝 (OMA.S_mo_140760.evaluate μ f))) :
    (∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ μ ∈ S, μ.totalVariation univ ≤ M) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ.totalVariation Kᶜ ≤ ε) := by
  refine ⟨bounded_of_seq S hseq, ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · intro ε hε
    refine ⟨∅, isCompact_empty, fun μ _ => ?_⟩
    have : (∅ : Set X)ᶜ = ∅ := by ext x; exact hX.elim x
    rw [this, measure_empty]
    exact hε.le
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq X
  apply tight_of_balls D S
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, ε, hε, h⟩ := hcon
  choose a haS ha using h
  obtain ⟨μ, φ, hφ, hlim⟩ := hseq a haS
  have hAm : Monotone (fun k => ⋃ i ≤ k, ball (D i) δ) :=
    fun a b hab => iUnion₂_mono' fun i hi => ⟨i, hi.trans hab, le_rfl⟩
  have hε1 : min ε 1 ≠ ⊤ := (min_le_right ε 1).trans_lt ENNReal.one_lt_top |>.ne
  have hε' : 0 < (min ε 1).toReal :=
    ENNReal.toReal_pos (lt_min hε one_pos).ne' hε1
  apply no_escape D hD δ hδ _ hε' (fun n => a (φ n)) μ hlim
  intro n
  have e1 := ha (φ n)
  have e2 : (a (φ n)).totalVariation (⋃ i ≤ φ n, ball (D i) δ)ᶜ ≤
      (a (φ n)).totalVariation (⋃ i ≤ n, ball (D i) δ)ᶜ :=
    measure_mono (compl_subset_compl.2 (hAm (hφ.id_le n)))
  have e3 : min ε 1 < (a (φ n)).totalVariation (⋃ i ≤ n, ball (D i) δ)ᶜ :=
    (min_le_left ε 1).trans_lt (e1.trans_le e2)
  exact (ENNReal.toReal_lt_toReal hε1 (by finiteness)).2 e3

end OMA.P140760

theorem OMA.solution : type_of% @OMA.S_mo_140760.main := by
  intro X _ _ _ _ _ S
  exact ⟨fun h => OMA.P140760.forward S h, fun h => OMA.P140760.backward S h.1 h.2⟩
