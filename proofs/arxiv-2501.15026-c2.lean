import OMAStatements.S_arxiv_2501_15026_c2
import Mathlib

namespace PlateU

open MeasureTheory Topology Filter OMA.S_arxiv_2501_15026_c2

variable {N : ℕ}

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

noncomputable def dens (s : ℝ) (rho u : (E N) → ℝ) (x : E N) : ℝ :=
  2 * rho x * u x - lap u x ^ 2 + s * ‖fderiv ℝ u x‖ ^ 2

lemma lap_cont {u : (E N) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) : Continuous (lap u) := by
  unfold lap
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const

lemma lap_supp {u : (E N) → ℝ} (hc : HasCompactSupport u) : HasCompactSupport (lap u) := by
  refine hc.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  have h0 : u =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hn
  have h1 : ∀ i : Fin N, (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] fun _ => 0 := by
    intro i
    filter_upwards [h0.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]; simp
  simp only [lap]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(h1 i).fderiv_eq]; simp

lemma dens_int {s : ℝ} {rho u : (E N) → ℝ} (hr : Measurable rho) (hb : ∀ x, |rho x| ≤ 1)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hc : HasCompactSupport u) : Integrable (dens s rho u) := by
  have h1 : Integrable (fun x => 2 * rho x * u x) := by
    have hi : Integrable u := hu.continuous.integrable_of_hasCompactSupport hc
    have hm : AEStronglyMeasurable (fun x => 2 * rho x) (volume : Measure (E N)) :=
      (hr.const_mul 2).aestronglyMeasurable
    have hbd : ∀ᵐ x ∂(volume : Measure (E N)), ‖2 * rho x‖ ≤ 2 := by
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_two]; linarith [hb x]
    exact Integrable.bdd_mul hi hm hbd
  have h2 : Integrable (fun x => lap u x ^ 2) := by
    have h : HasCompactSupport (fun x => lap u x ^ 2) :=
      (lap_supp hc).comp_left (g := fun y : ℝ => y ^ 2) (by simp)
    exact ((lap_cont hu).pow 2).integrable_of_hasCompactSupport h
  have h3 : Integrable (fun x => s * ‖fderiv ℝ u x‖ ^ 2) := by
    have h : HasCompactSupport (fun x => s * ‖fderiv ℝ u x‖ ^ 2) :=
      (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun y => s * ‖y‖ ^ 2) (by simp)
    have h' : Continuous (fun x => s * ‖fderiv ℝ u x‖ ^ 2) :=
      continuous_const.mul ((hu.continuous_fderiv (by simp)).norm.pow 2)
    exact h'.integrable_of_hasCompactSupport h
  exact (h1.sub h2).add h3

lemma fderiv_scale {u : (E N) → ℝ} (hu : Differentiable ℝ u) (a t : ℝ) (c x : E N) :
    fderiv ℝ (fun y => a * u (c + t • y)) x = (a * t) • fderiv ℝ u (c + t • x) := by
  have h1 : HasFDerivAt (fun y : E N => c + t • y) (t • ContinuousLinearMap.id ℝ (E N)) x :=
    ((hasFDerivAt_id x).const_smul t).const_add c
  have h2 := ((hu (c + t • x)).hasFDerivAt.comp x h1).const_mul a
  have h3 := h2.fderiv
  simp only [Function.comp_def] at h3
  rw [h3]
  ext v
  simp [mul_assoc]

lemma lap_scale {u : (E N) → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a t : ℝ) (c x : E N) :
    lap (fun y => a * u (c + t • y)) x = a * t ^ 2 * lap u (c + t • x) := by
  unfold lap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fun y => fderiv ℝ (fun y => a * u (c + t • y)) y (EuclideanSpace.single i 1)) =
      fun y => (a * t) * (fun z => fderiv ℝ u z (EuclideanSpace.single i 1)) (c + t • y) := by
    funext y
    rw [fderiv_scale (hu.differentiable (by simp))]; simp
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  rw [e, fderiv_scale (h1.differentiable (by simp))]
  simp only [smul_apply, smul_eq_mul]; ring

lemma change {t R : ℝ} (ht : 0 < t) (c : E N) (h : (E N) → ℝ) :
    ∫ x in Metric.ball c (t * R), h x = t ^ N * ∫ x in Metric.ball (0 : E N) R, h (c + t • x) := by
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    ← integral_indicator Metric.isOpen_ball.measurableSet]
  have e : ∀ x : E N, (Metric.ball (0 : E N) R).indicator (fun x => h (c + t • x)) x =
      (fun y => (Metric.ball c (t * R)).indicator h (c + y)) (t • x) := by
    intro x
    have : x ∈ Metric.ball (0 : E N) R ↔ c + t • x ∈ Metric.ball c (t * R) := by
      simp [mem_ball_iff_norm, norm_smul, abs_of_pos ht, ht]
    by_cases hx : x ∈ Metric.ball (0 : E N) R
    · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (this.1 hx)]
    · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx (this.2 h'))]
  rw [integral_congr_ae (Eventually.of_forall e),
    Measure.integral_comp_smul volume (fun y => (Metric.ball c (t * R)).indicator h (c + y)) t,
    integral_add_left_eq_self, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
    abs_of_pos (by positivity)]
  field_simp

/-- One ball, by scaling. -/
lemma one_ball {t R s M : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hM : 0 ≤ M) (c : E N)
    {rho u : (E N) → ℝ} (hr : Measurable rho) (hb : ∀ x, |rho x| ≤ 1)
    (hu : IsTest (Metric.ball c (t * R)) u)
    (H : ∀ v, IsTest (Metric.ball (0 : E N) R) v →
      energy (Metric.ball 0 R) s (fun x => rho (c + t • x)) v ≤ M) :
    ∫ x in Metric.ball c (t * R), dens s rho u x ≤ t ^ N * M := by
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hg : Continuous fun x : E N => c + t • x := by fun_prop
  set a : ℝ := (t ^ 4)⁻¹ with ha
  have hv1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : E N => a * u (c + t • y)) := by
    refine contDiff_const.mul (hu1.comp ?_)
    fun_prop
  have hsub : tsupport (fun y : E N => a * u (c + t • y)) ⊆ (fun x : E N => c + t • x) ⁻¹' tsupport u := by
    refine closure_minimal ?_ ((isClosed_tsupport u).preimage hg)
    intro x hx
    refine subset_tsupport u ?_
    rw [Function.mem_support] at hx ⊢
    exact right_ne_zero_of_mul hx
  have hsub2 : tsupport (fun y : E N => a * u (c + t • y)) ⊆ Metric.ball 0 R := by
    intro x hx
    have := hu3 (hsub hx)
    simpa [mem_ball_iff_norm, norm_smul, abs_of_pos ht, ht] using this
  have hv2 : HasCompactSupport (fun y : E N => a * u (c + t • y)) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ?_
    exact Metric.isBounded_ball.subset hsub2
  have hr' : Measurable fun x : E N => rho (c + t • x) := hr.comp hg.measurable
  have key := H _ ⟨hv1, hv2, hsub2⟩
  have hcomp : Integrable fun x : E N => dens s rho u (c + t • x) := by
    have h1 := (dens_int (s := s) hr hb hu1 hu2).comp_add_left c
    exact h1.comp_smul ht.ne'
  have hle : ∫ x in Metric.ball (0 : E N) R, a * dens s rho u (c + t • x) ≤
      energy (Metric.ball 0 R) s (fun x => rho (c + t • x)) (fun y : E N => a * u (c + t • y)) := by
    refine setIntegral_mono (hcomp.const_mul a).integrableOn
      (dens_int hr' (fun x => hb _) hv1 hv2).integrableOn fun x => ?_
    simp only [dens]
    rw [lap_scale hu1, fderiv_scale (hu1.differentiable (by simp)), norm_smul, Real.norm_eq_abs,
      mul_pow |a * t|, sq_abs]
    have e1 : a * t ^ 2 * (a * t ^ 2) = a := by rw [ha]; field_simp
    have e2 : a ≤ (a * t) ^ 2 := by
      have : (a * t) ^ 2 * t ^ 2 = a := by linear_combination e1
      have h2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
      nlinarith [sq_nonneg (a * t)]
    have e3 : s * (a * ‖fderiv ℝ u (c + t • x)‖ ^ 2) ≤
        s * ((a * t) ^ 2 * ‖fderiv ℝ u (c + t • x)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (sq_nonneg _)) hs
    have e4 : (a * t ^ 2 * lap u (c + t • x)) ^ 2 = a * lap u (c + t • x) ^ 2 := by
      calc _ = (a * t ^ 2 * (a * t ^ 2)) * lap u (c + t • x) ^ 2 := by ring
        _ = _ := by rw [e1]
    rw [e4]
    linarith
  rw [integral_const_mul] at hle
  rw [change ht]
  have hfin : ∫ x in Metric.ball (0 : E N) R, dens s rho u (c + t • x) ≤ M := by
    have h1 := hle.trans key
    have h2 : (∫ x in Metric.ball (0 : E N) R, dens s rho u (c + t • x)) ≤ t ^ 4 * M := by
      rw [ha, inv_mul_le_iff₀ (by positivity)] at h1; exact h1
    have h3 : t ^ 4 ≤ 1 := pow_le_one₀ ht.le ht1
    nlinarith
  exact mul_le_mul_of_nonneg_left hfin (by positivity)

/-- The restriction of a test function to one of the balls. -/
lemma piece {k : ℕ} {B : Fin k → Set (E N)} (hB : ∀ i, IsOpen (B i))
    (hd : Pairwise fun i j => Disjoint (B i) (B j)) {u : (E N) → ℝ} (hu : IsTest (⋃ i, B i) u)
    (i : Fin k) : IsTest (B i) ((B i).indicator u) := by
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hon : ∀ x ∈ B i, (B i).indicator u =ᶠ[𝓝 x] u := by
    intro x hx
    filter_upwards [(hB i).mem_nhds hx] with y hy using Set.indicator_of_mem hy u
  have hoff : ∀ x, x ∉ B i → (B i).indicator u =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    by_cases hxs : x ∈ tsupport u
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hu3 hxs)
      have hij : i ≠ j := by rintro rfl; exact hx hj
      filter_upwards [(hB j).mem_nhds hj] with y hy
      exact Set.indicator_of_notMem (fun h => Set.disjoint_left.1 (hd hij) h hy) u
    · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxs] with y hy
      by_cases h : y ∈ B i
      · rw [Set.indicator_of_mem h, hy]; rfl
      · rw [Set.indicator_of_notMem h]
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ B i
    · exact hu1.contDiffAt.congr_of_eventuallyEq (hon x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff x hx)
  · refine hu2.mono ?_
    intro x hx
    by_cases h : x ∈ B i
    · rw [Function.mem_support, Set.indicator_of_mem h] at hx; exact hx
    · rw [Function.mem_support, Set.indicator_of_notMem h] at hx; exact absurd rfl hx
  · intro x hx
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.2 (hoff x h)) hx

lemma dens_congr {s : ℝ} {rho u v : (E N) → ℝ} {x : E N} (h : u =ᶠ[𝓝 x] v) :
    dens s rho u x = dens s rho v x := by
  have h1 : lap u x = lap v x := by
    unfold lap
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
        fun y => fderiv ℝ v y (EuclideanSpace.single i 1) := by
      filter_upwards [h.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]
    rw [this.fderiv_eq]
  rw [dens, dens, h1, h.fderiv_eq, h.eq_of_nhds]

lemma sum_pow {k : ℕ} (c : Fin k → E N) (r : Fin k → ℝ) (R : ℝ)
    (hr : ∀ i, 0 < r i) (hR : 0 < R)
    (hd : Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))))
    (hv : volume (⋃ i, Metric.ball (c i) (r i)) = volume (Metric.ball (0 : E N) R)) :
    ∑ i, (r i / R) ^ N = 1 := by
  rw [measure_iUnion hd fun i => Metric.isOpen_ball.measurableSet, tsum_fintype,
    Measure.addHaar_ball_of_pos _ _ hR] at hv
  simp_rw [fun i => Measure.addHaar_ball_of_pos volume (c i) (hr i)] at hv
  rw [← Finset.sum_mul, finrank_euclideanSpace, Fintype.card_fin,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => (pow_pos (hr i) N).le] at hv
  have h0 : volume (Metric.ball (0 : E N) 1) ≠ 0 := (Metric.measure_ball_pos _ _ one_pos).ne'
  have h1 : volume (Metric.ball (0 : E N) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.mul_left_inj h0 h1,
    ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ => (pow_pos (hr i) N).le)
      (by positivity)] at hv
  simp_rw [div_pow]
  rw [← Finset.sum_div, hv, div_self (by positivity)]

lemma union_le {k : ℕ} (c : Fin k → E N) (r : Fin k → ℝ) (R s M : ℝ) (hN : 1 ≤ N)
    (hr : ∀ i, 0 < r i) (hR : 0 < R) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hd : Pairwise (fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))))
    (hv : volume (⋃ i, Metric.ball (c i) (r i)) = volume (Metric.ball (0 : E N) R))
    {rho u : (E N) → ℝ} (hrho : Measurable rho) (hb : ∀ x, |rho x| ≤ 1)
    (hu : IsTest (⋃ i, Metric.ball (c i) (r i)) u)
    (H : ∀ i v, IsTest (Metric.ball (0 : E N) R) v →
      energy (Metric.ball 0 R) s (fun x => rho (c i + (r i / R) • x)) v ≤ M) :
    energy (⋃ i, Metric.ball (c i) (r i)) s rho u ≤ M := by
  have hsum := sum_pow c r R hr hR hd hv
  have e : energy (⋃ i, Metric.ball (c i) (r i)) s rho u =
      ∑ i, ∫ x in Metric.ball (c i) (r i), dens s rho u x :=
    integral_iUnion_fintype (fun i => Metric.isOpen_ball.measurableSet) hd
      fun i => (dens_int hrho hb hu.1 hu.2.1).integrableOn
  rw [e]
  calc _ ≤ ∑ i, (r i / R) ^ N * M := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hp := piece (fun i => Metric.isOpen_ball) hd hu i
        have hc : ∫ x in Metric.ball (c i) (r i), dens s rho u x =
            ∫ x in Metric.ball (c i) (r i),
              dens s rho ((Metric.ball (c i) (r i)).indicator u) x := by
          refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
          refine dens_congr ?_
          filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
          exact (Set.indicator_of_mem hy u).symm
        have ht : 0 < r i / R := div_pos (hr i) hR
        have ht1 : r i / R ≤ 1 := by
          have h1 : (r i / R) ^ N ≤ 1 := by
            rw [← hsum]
            exact Finset.single_le_sum (f := fun i => (r i / R) ^ N)
              (fun j _ => (pow_pos (div_pos (hr j) hR) N).le) (Finset.mem_univ i)
          exact (pow_le_one_iff_of_nonneg ht.le (by omega)).1 h1
        have hrR : r i = r i / R * R := by field_simp
        rw [hc]
        have hp2 : IsTest (Metric.ball (c i) (r i / R * R))
            ((Metric.ball (c i) (r i)).indicator u) := by rw [← hrR]; exact hp
        have := one_ball ht ht1 hs hM (c i) hrho hb hp2 (H i)
        rwa [← hrR] at this
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

lemma zero_test (R : ℝ) : IsTest (Metric.ball (0 : E N) R) (fun _ => 0) := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  have : tsupport (fun _ : E N => (0 : ℝ)) = ∅ := tsupport_eq_empty_iff.2 rfl
  rw [this]; exact Set.empty_subset _

lemma zero_energy (Om : Set (E N)) (s : ℝ) (rho : (E N) → ℝ) : energy Om s rho (fun _ => 0) = 0 := by
  simp [energy, lap]

lemma ereal_case {X : EReal} (h0 : 0 ≤ X) {Y : ℝ}
    (h : ∀ M : ℝ, 0 ≤ M → X = (M : EReal) → Y ≤ M) : (Y : EReal) ≤ X := by
  induction X with
  | bot => simp at h0
  | top => exact le_top
  | coe M => exact EReal.coe_le_coe_iff.2 (h M (by exact_mod_cast h0) rfl)

end PlateU

open PlateU in
theorem OMA.solution : type_of% @OMA.S_arxiv_2501_15026_c2.main := by
  intro N k c r R s hN hr hR hs hd hv
  have pos : ∀ rho : EuclideanSpace ℝ (Fin N) → ℝ,
      0 ≤ OMA.S_arxiv_2501_15026_c2.compliance (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) s rho := by
    intro rho
    refine le_trans ?_ (le_iSup₂ (f := fun u (_ : OMA.S_arxiv_2501_15026_c2.IsTest (Metric.ball 0 R) u) =>
      (OMA.S_arxiv_2501_15026_c2.energy (Metric.ball 0 R) s rho u : EReal)) (fun _ => 0) (zero_test R))
    rw [zero_energy]; rfl
  constructor
  · refine iSup₂_le fun u hu => ereal_case (pos _) fun M hM e => ?_
    refine union_le c r R s M hN hr hR hs hM hd hv measurable_const (by simp) hu fun i v hv' => ?_
    refine EReal.coe_le_coe_iff.1 ?_
    rw [← e]
    exact le_iSup₂ (f := fun u (_ : OMA.S_arxiv_2501_15026_c2.IsTest (Metric.ball 0 R) u) =>
      (OMA.S_arxiv_2501_15026_c2.energy (Metric.ball 0 R) s (fun _ => 1) u : EReal)) v hv'
  · refine iSup₂_le fun rho hrho => iSup₂_le fun u hu => ereal_case ?_ fun M hM e => ?_
    · exact (pos (fun _ => 0)).trans
        (le_iSup₂ (f := fun rho (_ : Measurable rho ∧ ∀ x, |rho x| ≤ 1) =>
          OMA.S_arxiv_2501_15026_c2.compliance (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) s rho) (fun _ => 0) ⟨measurable_const, by simp⟩)
    · refine union_le c r R s M hN hr hR hs hM hd hv hrho.1 hrho.2 hu fun i v hv' => ?_
      refine EReal.coe_le_coe_iff.1 ?_
      rw [← e]
      refine le_trans (le_iSup₂ (f := fun u (_ : OMA.S_arxiv_2501_15026_c2.IsTest (Metric.ball 0 R) u) =>
      (OMA.S_arxiv_2501_15026_c2.energy (Metric.ball 0 R) s (fun x => rho (c i + (r i / R) • x)) u : EReal)) v hv')
        (le_iSup₂ (f := fun rho (_ : Measurable rho ∧ ∀ x, |rho x| ≤ 1) =>
          OMA.S_arxiv_2501_15026_c2.compliance (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R) s rho) (fun x => rho (c i + (r i / R) • x)) ⟨?_, fun x => hrho.2 _⟩)
      exact hrho.1.comp (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin N) =>
        c i + (r i / R) • x).measurable
