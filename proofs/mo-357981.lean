import OMAStatements.S_mo_357981
import Mathlib

namespace W252
open MeasureTheory OMA.S_mo_357981
open scoped ENNReal NNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma lower {n : ℕ} (μ : Measure (E n)) (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (E n)))
    (h : ∀ C ∈ 𝒞, μ C ≤ φ (Metric.ediam C).toNNReal) (A : Set (E n)) :
    μ A ≤ hausdorffGauge φ 𝒞 A := by
  refine le_trans ?_ (le_iSup₂ (f := fun (δ : ℝ) (_ : 0 < δ) => hausdorffApprox φ 𝒞 δ A) 1 one_pos)
  unfold hausdorffApprox
  refine le_iInf fun s => le_iInf fun hs => le_iInf fun hsub => le_iInf fun _ => le_iInf fun hcov => ?_
  calc μ A ≤ μ (⋃ C ∈ s, C) := measure_mono hcov
    _ ≤ ∑' C : s, μ C := measure_biUnion_le μ hs _
    _ ≤ _ := ENNReal.tsum_le_tsum fun C => h C.1 (hsub C.2)

lemma approx_le {n : ℕ} (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (E n))) (δ : ℝ) (A : Set (E n))
    (s : Set (Set (E n))) (hs : s.Countable) (hsub : s ⊆ 𝒞)
    (hd : ∀ C ∈ s, Metric.ediam C < ENNReal.ofReal δ) (hcov : A ⊆ ⋃ C ∈ s, C) :
    hausdorffApprox φ 𝒞 δ A ≤ ∑' C : s, φ (Metric.ediam C.1).toNNReal := by
  unfold hausdorffApprox
  exact iInf_le_of_le s (iInf_le_of_le hs (iInf_le_of_le hsub (iInf_le_of_le hd
    (iInf_le_of_le hcov le_rfl))))

lemma fin_sum {α ι : Type*} (F : Finset ι) (C : ι → α) (g : α → ℝ≥0∞) :
    ∑' c : (⋃ i ∈ F, ({C i} : Set α)), g c ≤ ∑ i ∈ F, g (C i) := by
  refine le_trans (ENNReal.tsum_biUnion_le g F fun i => {C i}) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact tsum_singleton (C i) g

lemma upper_of {n : ℕ} (φ : ℝ≥0 → ℝ≥0∞) (𝒞 : Set (Set (E n))) (A : Set (E n)) (m : ℝ≥0∞)
    (h : ∀ δ : ℝ, 0 < δ → hausdorffApprox φ 𝒞 δ A ≤ m) : hausdorffGauge φ 𝒞 A ≤ m :=
  iSup₂_le h


lemma infinite_top {n : ℕ} (μ : Measure (E n)) (a : ℝ≥0∞) (ha : a ≠ 0) (hμ : ∀ x, μ {x} = a)
    (A : Set (E n)) (hA : A.Infinite) : μ A = ⊤ := by
  let f := hA.natEmbedding
  have h1 : (∑' i : ℕ, μ {(f i : E n)}) ≤ μ (⋃ i, {(f i : E n)}) :=
    tsum_meas_le_meas_iUnion_of_disjoint μ (fun i => measurableSet_singleton _) (by
      intro i j hij
      simp only [Function.onFun, Set.disjoint_singleton]
      intro h
      exact hij (f.injective (Subtype.ext h)))
  have h2 : μ (⋃ i, {(f i : E n)}) ≤ μ A := measure_mono (by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (f i).2)
  simp only [hμ, ENNReal.tsum_const_eq_top_of_ne_zero ha] at h1
  exact top_le_iff.mp (h1.trans h2)

lemma single_case {n : ℕ} (μ : Measure (E n)) (a : ℝ≥0∞) (hμ : ∀ x, μ {x} = a)
    (hinf : ∀ A : Set (E n), A.Infinite → μ A = ⊤) (A : Set (E n)) :
    μ A = hausdorffGauge (fun _ => a) (Set.range fun x : E n => ({x} : Set (E n))) A := by
  apply le_antisymm
  · apply lower
    rintro C ⟨x, rfl⟩
    exact (hμ x).le
  · by_cases hA : A.Finite
    · apply upper_of
      intro δ hδ
      let F := hA.toFinset
      refine le_trans (approx_le _ _ δ A (⋃ x ∈ F, {({x} : Set (E n))}) ?_ ?_ ?_ ?_) ?_
      · exact (Set.Finite.biUnion F.finite_toSet fun _ _ => Set.finite_singleton _).countable
      · intro C hC
        simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hC
        obtain ⟨x, _, rfl⟩ := hC
        exact ⟨x, rfl⟩
      · intro C hC
        simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hC
        obtain ⟨x, _, rfl⟩ := hC
        simp [hδ]
      · intro x hx
        simp only [Set.mem_iUnion]
        exact ⟨{x}, ⟨x, by simp [F, hx], rfl⟩, rfl⟩
      · refine le_trans (fin_sum F (fun x => ({x} : Set (E n))) (fun _ => a)) (le_of_eq ?_)
        have : A = ⋃ x ∈ F, ({x} : Set (E n)) := by
          ext y; simp [F]
        rw [this, measure_biUnion_finset]
        · exact Finset.sum_congr rfl fun x _ => (hμ x).symm
        · intro x _ y _ hxy
          exact Set.disjoint_singleton.mpr hxy
        · intro x _; exact measurableSet_singleton x
    · rw [hinf A hA]; exact le_top


lemma small {n : ℕ} (μ : Measure (E n)) (A : Set (E n)) (hfin : μ A ≠ ⊤) (R : ℝ)
    (hR : A ⊆ Metric.closedBall 0 R) (h0 : ∀ x, μ {x} = 0) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ ρ > 0, ∀ x, μ (A ∩ Metric.closedBall x ρ) < η := by
  by_contra H
  push Not at H
  choose xs hxs using H
  let x : ℕ → E n := fun k => xs (1 / ((k : ℝ) + 1)) (by positivity)
  have hx : ∀ k, η ≤ μ (A ∩ Metric.closedBall (x k) (1 / ((k : ℝ) + 1))) := fun k => hxs _ _
  have hmem : ∀ k, x k ∈ Metric.closedBall (0 : E n) (R + 1) := by
    intro k
    by_contra hk
    have : A ∩ Metric.closedBall (x k) (1 / ((k : ℝ) + 1)) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hyA hy
      apply hk
      have h1 := hR hyA
      simp only [Metric.mem_closedBall, dist_zero_right] at h1 hy ⊢
      have h2 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have := norm_le_of_mem_closedBall (show x k ∈ Metric.closedBall y (1 / ((k : ℝ) + 1)) by
        rw [Metric.mem_closedBall, dist_comm]; exact hy)
      calc ‖x k‖ = ‖y + (x k - y)‖ := by rw [add_sub_cancel]
        _ ≤ ‖y‖ + ‖x k - y‖ := norm_add_le _ _
        _ ≤ R + 1 := by
          rw [← dist_eq_norm]
          have := dist_comm (x k) y
          linarith
    have h3 := hx k
    rw [this, measure_empty] at h3
    exact absurd h3 (not_le.mpr hη)
  obtain ⟨x0, _, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : E n) (R + 1)).tendsto_subseq hmem
  have key : ∀ r > 0, η ≤ μ (A ∩ Metric.closedBall x0 r) := by
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hr)
    have ev1 : ∀ᶠ k in Filter.atTop, dist (x (φ k)) x0 < r / 2 :=
      (Metric.tendsto_nhds.mp hlim) _ (half_pos hr)
    obtain ⟨k, hk1, hk2⟩ := (ev1.and (Filter.eventually_ge_atTop N)).exists
    refine le_trans (hx (φ k)) (measure_mono (Set.inter_subset_inter_right _ ?_))
    intro y hy
    simp only [Metric.mem_closedBall] at hy ⊢
    have hφk : (N : ℝ) ≤ φ k := by exact_mod_cast hk2.trans (hφ.id_le k)
    have : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    calc dist y x0 ≤ dist y (x (φ k)) + dist (x (φ k)) x0 := dist_triangle _ _ _
      _ ≤ r := by linarith
  have hT := tendsto_measure_cthickening_of_isClosed (μ := μ.restrict A) (s := {x0})
    ⟨1, one_pos, by
      have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hfin
      exact measure_ne_top _ _⟩ isClosed_singleton
  have hz : (μ.restrict A) {x0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (h0 x0)
  rw [hz] at hT
  obtain ⟨ε, hε, hεT⟩ := Metric.eventually_nhds_iff.mp (hT.eventually (gt_mem_nhds hη))
  have := hεT (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  rw [Metric.cthickening_singleton _ (half_pos hε).le,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, Set.inter_comm] at this
  exact absurd (key _ (half_pos hε)) (not_le.mpr this)


lemma diam_aug {n : ℕ} (P : Set (E n)) (c e : E n) (he : ‖e‖ = 1) (D : ℝ) (hD : 0 ≤ D)
    (hP : ∀ y ∈ P, dist y c ≤ D / 2) :
    Metric.ediam (P ∪ {c + (D / 2) • e, c - (D / 2) • e}) = ENNReal.ofReal D := by
  have hall : ∀ y ∈ P ∪ {c + (D / 2) • e, c - (D / 2) • e}, dist y c ≤ D / 2 := by
    intro y hy
    rcases hy with hy | hy | hy
    · exact hP y hy
    · rw [hy, dist_eq_norm, add_sub_cancel_left, norm_smul, he, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]; ring_nf; rfl
    · rw [Set.mem_singleton_iff.mp hy, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]; ring_nf; rfl
  apply le_antisymm
  · apply Metric.ediam_le
    intro x hx y hy
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have := dist_triangle_right x y c
    linarith [hall x hx, hall y hy]
  · have := Metric.edist_le_ediam_of_mem (s := P ∪ {c + (D / 2) • e, c - (D / 2) • e})
      (x := c + (D / 2) • e) (y := c - (D / 2) • e) (by simp) (by simp)
    refine le_trans (le_of_eq ?_) this
    rw [edist_dist, dist_eq_norm, add_sub_sub_cancel, ← two_smul ℝ, smul_smul, norm_smul, he,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    ring_nf

lemma coord_meas {n : ℕ} (i : Fin n) : Measurable fun x : E n => x i := by fun_prop


def Cc (n : ℕ) (μ : Measure (E n)) : Set (Set (E n)) :=
  {C | MeasurableSet C ∧ Metric.ediam C ≠ ⊤ ∧
    μ C ≤ ((Metric.ediam C).toNNReal : ℝ≥0∞) ^ (n + 1)}

lemma bounded_cover {n : ℕ} (hn : 0 < n) (μ : Measure (E n)) (h0 : ∀ x, μ {x} = 0)
    (A : Set (E n)) (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) (R : ℝ) (hR0 : 0 ≤ R)
    (hR : A ⊆ Metric.closedBall 0 R) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Set (Set (E n)), s.Countable ∧ s ⊆ Cc n μ ∧
      (∀ C ∈ s, Metric.ediam C < ENNReal.ofReal δ) ∧ A ⊆ ⋃ C ∈ s, C ∧
      ∑' C : s, ((Metric.ediam C.1).toNNReal : ℝ≥0∞) ^ (n + 1) ≤ μ A + ENNReal.ofReal ε := by
  classical
  obtain ⟨ρ, hρ, hsmall⟩ := small μ A hfin R hR h0 (ENNReal.ofReal (δ ^ (n + 1)))
    (ENNReal.ofReal_pos.mpr (by positivity))
  set B : ℝ := (2 * R + 5) ^ n * (2 * n) ^ (n + 1) with hB
  obtain ⟨k, hk⟩ := exists_nat_gt (max (max (B / ε) (n / ρ)) (max (2 * n / δ) 1))
  have hk1 : (1:ℝ) < k := lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_right _ _)) hk
  have hkpos : (0:ℝ) < k := by linarith
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set sz : ℝ := n / k with hsz_def
  have hsz0 : 0 ≤ sz := by positivity
  have hsz : sz ≤ ρ := by
    have : (n:ℝ) / ρ < k := lt_of_le_of_lt (le_max_right _ _ |>.trans (le_max_left _ _)) hk
    rw [div_lt_iff₀ hρ] at this
    rw [hsz_def, div_le_iff₀ hkpos]; linarith
  have h2sz : 2 * sz < δ := by
    have : 2 * (n:ℝ) / δ < k := lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_right _ _)) hk
    rw [div_lt_iff₀ hδ] at this
    rw [hsz_def, mul_div_assoc', div_lt_iff₀ hkpos]; linarith
  set M : ℕ := ⌈(k:ℝ) * R⌉₊ + 1 with hM
  have hcount : ((2 * M + 1 : ℕ) : ℝ) ^ n * (2 * sz) ^ (n + 1) ≤ ε := by
    have hc1 : ((2 * M + 1 : ℕ) : ℝ) ≤ k * (2 * R + 5) := by
      have := Nat.ceil_lt_add_one (mul_nonneg hkpos.le hR0)
      push_cast [hM]
      nlinarith
    have hBk : B / k < ε := by
      have : B / ε < k := lt_of_le_of_lt (le_max_left _ _ |>.trans (le_max_left _ _)) hk
      rw [div_lt_iff₀ hε] at this
      rw [div_lt_iff₀ hkpos]; linarith
    calc ((2 * M + 1 : ℕ) : ℝ) ^ n * (2 * sz) ^ (n + 1)
        ≤ (k * (2 * R + 5)) ^ n * (2 * sz) ^ (n + 1) := by
          gcongr
      _ = B / k := by
          rw [hB, hsz_def, mul_pow, show 2 * ((n:ℝ) / k) = (2 * n) / k by ring, div_pow,
            pow_succ (k:ℝ) n]
          field_simp
      _ ≤ ε := hBk.le
  let g : E n → (Fin n → ℤ) := fun x i => ⌊(k:ℝ) * x i⌋
  have hg : Measurable g :=
    measurable_pi_lambda _ fun i => Int.measurable_floor.comp (measurable_const.mul (coord_meas i))
  let P : (Fin n → ℤ) → Set (E n) := fun z => A ∩ g ⁻¹' {z}
  have hPmeas : ∀ z, MeasurableSet (P z) := fun z => hA.inter (hg (measurableSet_singleton z))
  let F : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M:ℤ)) M
  let e : E n := PiLp.single 2 (⟨0, hn⟩ : Fin n) (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let m : (Fin n → ℤ) → ℝ := fun z => (μ (P z)).toReal
  have hPfin : ∀ z, μ (P z) ≠ ⊤ := fun z => ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have hPm : ∀ z, μ (P z) = ENNReal.ofReal (m z) := fun z => (ENNReal.ofReal_toReal (hPfin z)).symm
  have hm0 : ∀ z, 0 ≤ m z := fun z => ENNReal.toReal_nonneg
  let t : (Fin n → ℤ) → ℝ := fun z => m z ^ (((n + 1 : ℕ) : ℝ)⁻¹)
  have ht0 : ∀ z, 0 ≤ t z := fun z => Real.rpow_nonneg (hm0 z) _
  have htm : ∀ z, t z ^ (n + 1) = m z := fun z => Real.rpow_inv_natCast_pow (hm0 z) (by omega)
  let D : (Fin n → ℤ) → ℝ := fun z => max (2 * sz) (t z)
  have hD0 : ∀ z, 0 ≤ D z := fun z => le_max_of_le_left (by linarith)
  have hPdist : ∀ z, ∀ x ∈ P z, ∀ y ∈ P z, dist x y ≤ sz := by
    intro z x hx y hy
    have hxy : ∀ i, |x i - y i| ≤ 1 / k := by
      intro i
      have h1 : g x i = g y i := by rw [hx.2, hy.2]
      have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
      rw [← mul_sub, abs_mul, abs_of_pos hkpos] at h2
      rw [le_div_iff₀ hkpos]; linarith
    rw [EuclideanSpace.dist_eq]
    calc √(∑ i, dist (x i) (y i) ^ 2) ≤ √((sz) ^ 2) := by
          apply Real.sqrt_le_sqrt
          calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin n, (1 / (k:ℝ)) ^ 2 := by
                apply Finset.sum_le_sum; intro i _
                rw [Real.dist_eq]
                exact pow_le_pow_left₀ (abs_nonneg _) (hxy i) 2
            _ = n * (1 / (k:ℝ)) ^ 2 := by simp
            _ ≤ sz ^ 2 := by
                rw [hsz_def, div_pow, div_pow, one_pow, ← mul_div_assoc, mul_one]
                apply div_le_div_of_nonneg_right _ (by positivity)
                have : (1:ℝ) ≤ n := by exact_mod_cast hn
                nlinarith
      _ = sz := Real.sqrt_sq hsz0
  let C : (Fin n → ℤ) → Set (E n) := fun z =>
    if h : (P z).Nonempty then P z ∪ {h.some + (D z / 2) • e, h.some - (D z / 2) • e} else ∅
  have hgood : ∀ z, C z ∈ Cc n μ ∧ Metric.ediam (C z) < ENNReal.ofReal δ ∧
      ((Metric.ediam (C z)).toNNReal : ℝ≥0∞) ^ (n + 1) ≤
        ENNReal.ofReal ((2 * sz) ^ (n + 1)) + μ (P z) := by
    intro z
    by_cases h : (P z).Nonempty
    · have hC : C z = P z ∪ {h.some + (D z / 2) • e, h.some - (D z / 2) • e} := dif_pos h
      have hdiam : Metric.ediam (C z) = ENNReal.ofReal (D z) := by
        rw [hC]
        apply diam_aug _ _ _ he _ (hD0 z)
        intro y hy
        have := hPdist z y hy _ h.some_mem
        have : 2 * sz ≤ D z := le_max_left _ _
        linarith
      have hμC : μ (C z) ≤ μ (P z) := by
        rw [hC]
        refine le_trans (measure_union_le _ _) (le_of_eq ?_)
        rw [Set.insert_eq, measure_union_null (h0 _) (h0 _), add_zero]
      have hcost : ((Metric.ediam (C z)).toNNReal : ℝ≥0∞) ^ (n + 1) =
          ENNReal.ofReal (D z ^ (n + 1)) := by
        rw [hdiam, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, ENNReal.ofReal_pow (hD0 z)]
      have hmD : m z ≤ D z ^ (n + 1) := by
        rw [← htm z]; exact pow_le_pow_left₀ (ht0 z) (le_max_right _ _) _
      have hmδ : m z < δ ^ (n + 1) := by
        have h1 : μ (P z) < ENNReal.ofReal (δ ^ (n + 1)) := by
          refine lt_of_le_of_lt (measure_mono ?_) (hsmall h.some)
          intro y hy
          refine ⟨hy.1, ?_⟩
          rw [Metric.mem_closedBall]
          exact (hPdist z y hy _ h.some_mem).trans hsz
        rw [hPm z] at h1
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hm0 z)).mp h1
      have htδ : t z < δ := by
        by_contra hc
        push Not at hc
        have := pow_le_pow_left₀ hδ.le hc (n + 1)
        rw [htm z] at this
        linarith
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [hC]
        exact (hPmeas z).union ((Set.toFinite _).measurableSet)
      · rw [hdiam]; exact ENNReal.ofReal_ne_top
      · rw [hcost]
        refine hμC.trans ?_
        rw [hPm z]
        exact ENNReal.ofReal_le_ofReal hmD
      · rw [hdiam, ENNReal.ofReal_lt_ofReal_iff hδ]
        exact max_lt (by linarith) htδ
      · rw [hcost, hPm z, ← ENNReal.ofReal_add (by positivity) (hm0 z)]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total (2 * sz) (t z) with h' | h'
        · have : D z = t z := max_eq_right h'
          rw [this, htm z]
          have : 0 ≤ (2 * sz) ^ (n + 1) := by positivity
          linarith
        · have : D z = 2 * sz := max_eq_left h'
          rw [this]
          linarith [hm0 z]
    · have hC : C z = ∅ := dif_neg h
      rw [hC]
      refine ⟨⟨MeasurableSet.empty, by simp, by simp⟩, by simp [hδ], ?_⟩
      simp
  refine ⟨⋃ z ∈ F, {C z}, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.Finite.biUnion F.finite_toSet fun _ _ => Set.finite_singleton _).countable
  · intro c hc
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hc
    obtain ⟨z, _, rfl⟩ := hc
    exact (hgood z).1
  · intro c hc
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hc
    obtain ⟨z, _, rfl⟩ := hc
    exact (hgood z).2.1
  · intro x hx
    have hxP : x ∈ P (g x) := ⟨hx, rfl⟩
    have hF : g x ∈ F := by
      simp only [F, Fintype.mem_piFinset, Finset.mem_Icc]
      intro i
      have hxi : |x i| ≤ R := by
        have h1 := PiLp.norm_apply_le x i
        have h2 := hR hx
        rw [Metric.mem_closedBall, dist_zero_right] at h2
        rw [Real.norm_eq_abs] at h1
        linarith
      have hkx : |(k:ℝ) * x i| ≤ k * R := by
        rw [abs_mul, abs_of_pos hkpos]; exact mul_le_mul_of_nonneg_left hxi hkpos.le
      have hc := Nat.le_ceil ((k:ℝ) * R)
      have hl1 := Int.floor_le ((k:ℝ) * x i)
      have hl2 := Int.lt_floor_add_one ((k:ℝ) * x i)
      have ha := abs_le.mp hkx
      have u1 : ((⌊(k:ℝ) * x i⌋ : ℤ) : ℝ) < ((⌈(k:ℝ) * R⌉₊ : ℤ) : ℝ) + 1 := by
        push_cast; linarith
      have u2 : (-((⌈(k:ℝ) * R⌉₊ : ℤ) : ℝ)) - 1 < ((⌊(k:ℝ) * x i⌋ : ℤ) : ℝ) := by
        push_cast; linarith
      have v1 : (⌊(k:ℝ) * x i⌋ : ℤ) < (⌈(k:ℝ) * R⌉₊ : ℤ) + 1 := by exact_mod_cast u1
      have v2 : -((⌈(k:ℝ) * R⌉₊ : ℤ)) - 1 < (⌊(k:ℝ) * x i⌋ : ℤ) := by exact_mod_cast u2
      show -(M:ℤ) ≤ g x i ∧ g x i ≤ M
      simp only [g, hM]
      push_cast
      constructor <;> omega
    simp only [Set.mem_iUnion]
    refine ⟨C (g x), ⟨g x, hF, rfl⟩, ?_⟩
    have h : (P (g x)).Nonempty := ⟨x, hxP⟩
    show x ∈ C (g x)
    simp only [C, dif_pos h]
    exact Or.inl hxP
  · refine le_trans (fin_sum F C (fun c => ((Metric.ediam c).toNNReal : ℝ≥0∞) ^ (n + 1))) ?_
    refine le_trans (Finset.sum_le_sum fun z _ => (hgood z).2.2) ?_
    rw [Finset.sum_add_distrib, add_comm]
    gcongr
    · rw [← measure_biUnion_finset]
      · exact measure_mono (Set.iUnion₂_subset fun z _ => Set.inter_subset_left)
      · intro z _ w _ hzw
        rw [Function.onFun, Set.disjoint_left]
        intro x hx hx'
        exact hzw (hx.2.symm.trans hx'.2)
      · intro z _; exact hPmeas z
    · have hcardF : F.card = (2 * M + 1) ^ n := by
        simp only [F, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Int.card_Icc]
        congr 1
        omega
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans (le_of_eq ?_) hcount
      rw [hcardF]
      push_cast
      ring

lemma hard_case {n : ℕ} (hn : 0 < n) (μ : Measure (E n)) (h0 : ∀ x, μ {x} = 0)
    (A : Set (E n)) (hA : MeasurableSet A) :
    μ A = hausdorffGauge (fun r : ℝ≥0 => (r : ℝ≥0∞) ^ (n + 1)) (Cc n μ) A := by
  apply le_antisymm
  · exact lower μ _ _ (fun C hC => hC.2.2) A
  · by_cases htop : μ A = ⊤
    · rw [htop]; exact le_top
    apply upper_of
    intro δ hδ
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable
      (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
    let As : ℕ → Set (E n) := fun j => A ∩ {x | (j : ℝ) ≤ ‖x‖ ∧ ‖x‖ < j + 1}
    have hAsm : ∀ j, MeasurableSet (As j) := fun j =>
      hA.inter ((measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const))
    have hAsb : ∀ j, As j ⊆ Metric.closedBall 0 (j + 1) := by
      intro j x hx
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2.2.le
    have hAsU : A = ⋃ j, As j := by
      ext x
      simp only [As, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hx
        exact ⟨⌊‖x‖⌋₊, hx, Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one _⟩
      · rintro ⟨j, hx, _⟩; exact hx
    have hAsd : Pairwise (Function.onFun Disjoint As) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hx hx'
      have h1 : (i : ℝ) < j + 1 := lt_of_le_of_lt hx.2.1 hx'.2.2
      have h2 : (j : ℝ) < i + 1 := lt_of_le_of_lt hx'.2.1 hx.2.2
      have h1' : i < j + 1 := by exact_mod_cast h1
      have h2' : j < i + 1 := by exact_mod_cast h2
      omega
    have hAsfin : ∀ j, μ (As j) ≠ ⊤ := fun j =>
      ne_top_of_le_ne_top htop (measure_mono Set.inter_subset_left)
    have hcov := fun j => bounded_cover hn μ h0 (As j) (hAsm j) (hAsfin j) (j + 1) (by positivity)
      (hAsb j) δ hδ (ε' j) (by exact_mod_cast hε'pos j)
    choose s hsc hsC hsd hscov hssum using hcov
    refine le_trans (approx_le _ _ δ A (⋃ j, s j) (Set.countable_iUnion hsc)
      (Set.iUnion_subset hsC) ?_ ?_) ?_
    · intro C hC
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hC
      exact hsd j C hj
    · intro x hx
      rw [hAsU] at hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      have := hscov j hj
      simp only [Set.mem_iUnion] at this ⊢
      obtain ⟨C, hC, hxC⟩ := this
      exact ⟨C, ⟨j, hC⟩, hxC⟩
    · refine le_trans (ENNReal.tsum_iUnion_le_tsum
        (fun c => ((Metric.ediam c).toNNReal : ℝ≥0∞) ^ (n + 1)) s) ?_
      refine le_trans (ENNReal.tsum_le_tsum hssum) ?_
      rw [ENNReal.tsum_add]
      conv_rhs => rw [hAsU]
      rw [measure_iUnion hAsd hAsm]
      gcongr
      simp only [ENNReal.ofReal_coe_nnreal]
      exact hε'sum.le

end W252

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_357981.main := by
  intro n μ hinv
  set a := μ {0} with ha
  have hμ : ∀ x, μ {x} = a := by
    intro x
    have := hinv (IsometryEquiv.addRight x) {0} (measurableSet_singleton 0)
    rw [Set.image_singleton] at this
    simpa using this
  by_cases hcase : a ≠ 0 ∨ n = 0
  · refine ⟨fun _ => a, Set.range fun x => ({x} : Set (EuclideanSpace ℝ (Fin n))), ?_, ?_, ?_⟩
    · rintro C ⟨x, rfl⟩; exact measurableSet_singleton x
    · rintro Λ C ⟨x, rfl⟩
      exact ⟨Λ x, (Set.image_singleton).symm⟩
    · intro A _
      apply W252.single_case μ a hμ
      intro B hB
      rcases hcase with h | h
      · exact W252.infinite_top μ a h hμ B hB
      · subst h
        exact absurd (Set.subsingleton_of_subsingleton (s := B)).finite hB
  · push Not at hcase
    obtain ⟨ha0, hn⟩ := hcase
    have h0 : ∀ x, μ {x} = 0 := fun x => (hμ x).trans ha0
    refine ⟨fun r => (r : ENNReal) ^ (n + 1), W252.Cc n μ, fun C hC => hC.1, ?_, ?_⟩
    · intro Λ C hC
      refine ⟨?_, ?_, ?_⟩
      · exact Λ.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hC.1
      · rw [Λ.ediam_image]; exact hC.2.1
      · rw [Λ.ediam_image, hinv Λ C hC.1]; exact hC.2.2
    · intro A hA
      exact W252.hard_case (Nat.pos_of_ne_zero hn) μ h0 A hA
