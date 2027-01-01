import OMAStatements.S_arxiv_2106_08084_c2
import Mathlib

namespace Z4Cell
open OMA.S_arxiv_2106_08084_c2 MeasureTheory ProbabilityTheory

instance : IsProbabilityMeasure sigma := by
  constructor
  simp only [sigma, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, smul_eq_mul]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

lemma sigma_zero : sigma {0} = 0 := by
  simp [sigma]

lemma sigma_ae : ∀ᵐ z ∂sigma, |z| ≤ 1 := by
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  exact abs_le.2 hz

lemma sigma_half : sigma (Set.Ioi 0) = sigma (Set.Iio 0) := by
  simp only [sigma, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioi,
    Measure.restrict_apply measurableSet_Iio]
  have h1 : Set.Ioi (0 : ℝ) ∩ Set.Icc (-1) 1 = Set.Ioc 0 1 := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨h, _, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by linarith, h'⟩
  have h2 : Set.Iio (0 : ℝ) ∩ Set.Icc (-1) 1 = Set.Ico (-1) 0 := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h, h', _⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨h, h', by linarith⟩
  rw [h1, h2]
  simp

lemma coup_prob {nu : Measure ℝ} {lam : Measure (ℝ × ℝ)} (h : IsCellCoupling nu lam) :
    IsProbabilityMeasure lam := by
  constructor
  have := congrArg (fun m => m Set.univ) h.1
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this

lemma coup_int {g : ℝ → ℝ} (hg : Antitone g) {a b : ℝ} {nu : Measure ℝ}
    (hnu : ∀ᵐ y ∂nu, y ∈ Set.Icc a b) {lam : Measure (ℝ × ℝ)} (h : IsCellCoupling nu lam) :
    Integrable (fun p : ℝ × ℝ => g p.2 * p.1) lam := by
  have := coup_prob h
  have h1 : ∀ᵐ p ∂lam, |p.1| ≤ 1 := by
    have := sigma_ae; rw [← h.1] at this
    exact ae_of_ae_map measurable_fst.aemeasurable this
  have h2 : ∀ᵐ p ∂lam, p.2 ∈ Set.Icc a b := by
    rw [← h.2] at hnu
    exact ae_of_ae_map measurable_snd.aemeasurable hnu
  refine Integrable.of_bound (C := max |g a| |g b|)
    (((hg.measurable.comp measurable_snd).mul measurable_fst).aestronglyMeasurable) ?_
  filter_upwards [h1, h2] with p hp hq
  have k1 := hg hq.1
  have k2 := hg hq.2
  have : |g p.2| ≤ max |g a| |g b| := by
    rw [abs_le]
    constructor
    · have := neg_abs_le (g b); have := le_max_right |g a| |g b|; linarith
    · have := le_abs_self (g a); have := le_max_left |g a| |g b|; linarith
  rw [Real.norm_eq_abs, abs_mul]
  calc |g p.2| * |p.1| ≤ |g p.2| * 1 := by gcongr
    _ ≤ _ := by simpa using this

lemma maxmin (P : Measure ((ℝ × ℝ) × (ℝ × ℝ))) :
    P.map (fun p => max p.1.2 p.2.2) + P.map (fun p => min p.1.2 p.2.2) =
      P.map (fun p => p.1.2) + P.map (fun p => p.2.2) := by
  ext A hA
  have m1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) := by fun_prop
  have m2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) := by fun_prop
  have hi : Measurable (A.indicator (1 : ℝ → ENNReal)) := measurable_one.indicator hA
  simp only [Measure.add_apply]
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one hA, lintegral_map hi (m1.max m2), lintegral_map hi (m1.min m2),
    lintegral_map hi m1, lintegral_map hi m2]
  have i1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => A.indicator (1 : ℝ → ENNReal) (max p.1.2 p.2.2)) :=
    hi.comp (m1.max m2)
  have i2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => A.indicator (1 : ℝ → ENNReal) p.1.2) :=
    hi.comp m1
  rw [← lintegral_add_left i1, ← lintegral_add_left i2]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1.2 p.2.2 with h | h
  · simp only [max_eq_right h, min_eq_left h]; rw [add_comm]
  · simp only [max_eq_left h, min_eq_right h]

lemma dirac_of_ae {nu : Measure ℝ} [IsProbabilityMeasure nu]
    (h : ∀ᵐ y ∂nu, ∀ᵐ y' ∂nu, y' ≤ y) : ∃ y, nu = Measure.dirac y := by
  have h' : ∀ᵐ y ∂nu, ∀ᵐ y' ∂nu, y ≤ y' := by
    have := (Measure.ae_ae_comm (μ := nu) (ν := nu) (p := fun y y' => y' ≤ y)
      (measurableSet_le measurable_snd measurable_fst)).1 h
    exact this
  obtain ⟨y, h1, h2⟩ := (h.and h').exists
  refine ⟨y, ?_⟩
  have h3 : (id : ℝ → ℝ) =ᵐ[nu] fun _ => y := by
    filter_upwards [h1, h2] with z hz hz'
    exact le_antisymm hz hz'
  have : nu.map id = nu.map (fun _ => y) := Measure.map_congr h3
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at this
  exact this

lemma dirac_of_min {h : ℝ → ℝ} {x : ℝ} (hg : StrictAnti (fun y => deriv h (x - y))) {a b : ℝ}
    {nu : Measure ℝ} [IsProbabilityMeasure nu] (hnu : ∀ᵐ y ∂nu, y ∈ Set.Icc a b)
    {lam : Measure (ℝ × ℝ)} (hm : IsCellMinimizer h x nu lam) (hz : ZeroMomentum lam) :
    ∃ y, nu = Measure.dirac y := by
  have := coup_prob hm.1
  set g : ℝ → ℝ := fun y => deriv h (x - y) with hgdef
  set P0 := lam.restrict (Set.Ioi 0 ×ˢ Set.univ) with hP0
  set P1 := lam.restrict (Set.Iio 0 ×ˢ Set.univ) with hP1
  have hsnd : P0.map Prod.snd = P1.map Prod.snd := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA, Measure.map_apply measurable_snd hA,
      Measure.restrict_apply (measurable_snd hA), Measure.restrict_apply (measurable_snd hA)]
    have := hz A hA
    convert this using 2 <;> (ext p; simp [and_comm])
  have hzero : lam ({0} ×ˢ Set.univ) = 0 := by
    have := sigma_zero
    rw [← hm.1.1, Measure.map_apply measurable_fst (measurableSet_singleton 0)] at this
    convert this using 2
    ext p; simp
  have hsum : lam = P0 + P1 := by
    rw [hP0, hP1, ← Measure.restrict_union ?_ (measurableSet_Iio.prod MeasurableSet.univ)]
    · symm
      refine Measure.restrict_eq_self_of_ae_mem ?_
      have : ∀ᵐ p ∂lam, p ∉ ({0} ×ˢ Set.univ : Set (ℝ × ℝ)) := measure_eq_zero_iff_ae_notMem.1 hzero
      filter_upwards [this] with p hp
      rcases lt_trichotomy p.1 0 with h | h | h
      · right; exact ⟨h, trivial⟩
      · exact absurd ⟨h, trivial⟩ hp
      · left; exact ⟨h, trivial⟩
    · rw [Set.disjoint_left]
      rintro p ⟨hp, _⟩ ⟨hq, _⟩
      exact lt_asymm (show (0 : ℝ) < p.1 from hp) (show p.1 < 0 from hq)
  have hmass : P0 Set.univ = P1 Set.univ := by
    have := congrArg (fun m => m Set.univ) hsnd
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ] using this
  have htot : P0 Set.univ + P1 Set.univ = 1 := by
    have := congrArg (fun m => m Set.univ) hsum
    simpa using this.symm
  have h2 : 2 * P1 Set.univ = 1 := by rw [two_mul]; nth_rw 1 [← hmass]; exact htot
  set P := P0.prod P1 with hP
  have hlam : lam = (2 : ENNReal) • (P.map Prod.fst + P.map Prod.snd) := by
    rw [hP, Measure.map_fst_prod, Measure.map_snd_prod, smul_add, smul_smul, smul_smul, hmass, h2,
      one_smul, one_smul]
    exact hsum
  let F1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p => (p.1.1, max p.1.2 p.2.2)
  let F2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p => (p.2.1, min p.1.2 p.2.2)
  have mF1 : Measurable F1 := by fun_prop
  have mF2 : Measurable F2 := by fun_prop
  let lam' : Measure (ℝ × ℝ) := (2 : ENNReal) • (P.map F1 + P.map F2)
  have hc' : IsCellCoupling nu lam' := by
    constructor
    · rw [← hm.1.1, hlam]
      simp only [lam', Measure.map_smul, Measure.map_add _ _ measurable_fst]
      rw [Measure.map_map measurable_fst mF1, Measure.map_map measurable_fst mF2,
        Measure.map_map measurable_fst measurable_fst, Measure.map_map measurable_fst measurable_snd]
      rfl
    · rw [← hm.1.2, hlam]
      simp only [lam', Measure.map_smul, Measure.map_add _ _ measurable_snd]
      rw [Measure.map_map measurable_snd mF1, Measure.map_map measurable_snd mF2,
        Measure.map_map measurable_snd measurable_fst, Measure.map_map measurable_snd measurable_snd]
      congr 1
      exact maxmin P
  let f : ℝ × ℝ → ℝ := fun p => g p.2 * p.1
  have mf : Measurable f := (hg.antitone.measurable.comp measurable_snd).mul measurable_fst
  have key : ∀ (G1 G2 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ), Measurable G1 → Measurable G2 →
      IsCellCoupling nu ((2 : ENNReal) • (P.map G1 + P.map G2)) →
      Integrable (fun p => f (G1 p) + f (G2 p)) P ∧
      cellCost h x ((2 : ENNReal) • (P.map G1 + P.map G2)) = 2 * ∫ p, (f (G1 p) + f (G2 p)) ∂P := by
    intro G1 G2 m1 m2 hc
    have hi : Integrable f ((2 : ENNReal) • (P.map G1 + P.map G2)) := coup_int hg.antitone hnu hc
    have hi' : Integrable f (P.map G1 + P.map G2) :=
      (integrable_smul_measure (by norm_num) (by norm_num)).1 hi
    have hi1 : Integrable f (P.map G1) := hi'.left_of_add_measure
    have hi2 : Integrable f (P.map G2) := hi'.right_of_add_measure
    have j1 : Integrable (fun p => f (G1 p)) P := (integrable_map_measure mf.aestronglyMeasurable m1.aemeasurable).1 hi1
    have j2 : Integrable (fun p => f (G2 p)) P := (integrable_map_measure mf.aestronglyMeasurable m2.aemeasurable).1 hi2
    refine ⟨j1.add j2, ?_⟩
    have : cellCost h x ((2 : ENNReal) • (P.map G1 + P.map G2)) =
      ∫ p, f p ∂((2 : ENNReal) • (P.map G1 + P.map G2)) := rfl
    rw [this, integral_smul_measure, integral_add_measure hi1 hi2,
      integral_map m1.aemeasurable mf.aestronglyMeasurable,
      integral_map m2.aemeasurable mf.aestronglyMeasurable, ← integral_add j1 j2]
    simp
  have k1 := key Prod.fst Prod.snd measurable_fst measurable_snd (by rw [← hlam]; exact hm.1)
  have k2 := key F1 F2 mF1 mF2 hc'
  have hle := hm.2 lam' hc'
  rw [← hlam] at k1
  rw [k1.2, show cellCost h x lam' = _ from k2.2] at hle
  have hpos : ∀ᵐ p ∂P, 0 < p.1.1 ∧ p.2.1 < 0 := by
    have a1 : ∀ᵐ p ∂P0, 0 < p.1 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
      exact hp.1
    have a2 : ∀ᵐ p ∂P1, p.1 < 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_Iio.prod MeasurableSet.univ)] with p hp
      exact hp.1
    exact (Measure.quasiMeasurePreserving_fst.ae a1).and (Measure.quasiMeasurePreserving_snd.ae a2)
  let D : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    (f p.1 + f p.2) - (f (F1 p) + f (F2 p))
  have hD : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), 0 < p.1.1 ∧ p.2.1 < 0 →
      0 ≤ D p ∧ (p.1.2 < p.2.2 → 0 < D p) := by
    intro p hp
    rcases lt_or_ge p.1.2 p.2.2 with h | h
    · have e : D p = (p.1.1 - p.2.1) * (g p.1.2 - g p.2.2) := by
        simp only [D, f, F1, F2, max_eq_right h.le, min_eq_left h.le]; ring
      have : 0 < D p := by
        rw [e]; exact mul_pos (by linarith [hp.1, hp.2]) (sub_pos.2 (hg h))
      exact ⟨this.le, fun _ => this⟩
    · have e : D p = 0 := by
        simp only [D, f, F1, F2, max_eq_left h, min_eq_right h]; ring
      exact ⟨e.ge, fun h' => absurd h' (not_lt.2 h)⟩
  have hDi : Integrable D P := k1.1.sub k2.1
  have hDn : 0 ≤ᵐ[P] D := by
    filter_upwards [hpos] with p hp using (hD p hp).1
  have hD0 : ∫ p, D p ∂P = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hDn)
    have : ∫ p, D p ∂P = _ := integral_sub k1.1 k2.1
    rw [this]; linarith
  have hDz := (integral_eq_zero_iff_of_nonneg_ae hDn hDi).1 hD0
  have hB : ∀ᵐ p ∂P, p.2.2 ≤ p.1.2 := by
    filter_upwards [hpos, hDz] with p hp hz
    by_contra hcon
    have := (hD p hp).2 (not_le.1 hcon)
    rw [hz] at this
    exact lt_irrefl _ this
  have hB' : ∀ᵐ p ∂P0, ∀ᵐ q ∂P1, q.2 ≤ p.2 := Measure.ae_ae_of_ae_prod hB
  have hnu2 : nu = (2 : ENNReal) • P1.map Prod.snd := by
    rw [← hm.1.2, hsum, Measure.map_add _ _ measurable_snd, hsnd, two_smul]
  refine dirac_of_ae ?_
  have hc1 : ∀ y : ℝ, (∀ᵐ q ∂P1, q.2 ≤ y) → ∀ᵐ y' ∂nu, y' ≤ y := by
    intro y hy
    rw [hnu2]
    exact Measure.ae_smul_measure ((ae_map_iff measurable_snd.aemeasurable measurableSet_Iic).2 hy) _
  have hB2 : ∀ᵐ p ∂P0, ∀ᵐ y' ∂nu, y' ≤ p.2 := hB'.mono fun p hp => hc1 p.2 hp
  have hms : MeasurableSet {y : ℝ | ∀ᵐ y' ∂nu, y' ≤ y} := by
    refine Set.OrdConnected.measurableSet ⟨?_⟩
    intro u hu v hv w hw
    have hu' : ∀ᵐ y' ∂nu, y' ≤ u := hu
    exact hu'.mono fun y' hy' => le_trans hy' hw.1
  have hfin : ∀ᵐ y ∂((2 : ENNReal) • P1.map Prod.snd), ∀ᵐ y' ∂nu, y' ≤ y := by
    rw [← hsnd]
    exact Measure.ae_smul_measure ((ae_map_iff measurable_snd.aemeasurable hms).2 hB2) _
  rw [← hnu2] at hfin
  exact hfin

lemma min_of_dirac (h : ℝ → ℝ) (x y : ℝ) :
    ∃ lam, IsCellMinimizer h x (Measure.dirac y) lam ∧ ZeroMomentum lam := by
  have mi : Measurable (fun z : ℝ => (z, y)) := by fun_prop
  have cost : ∀ lam, IsCellCoupling (Measure.dirac y) lam →
      cellCost h x lam = deriv h (x - y) * ∫ z, z ∂sigma := by
    intro lam hl
    have h1 : ∀ᵐ p ∂lam, p.2 = y := by
      have : ∀ᵐ t ∂(lam.map Prod.snd), t = y := by
        rw [hl.2]
        exact (ae_dirac_iff (measurableSet_singleton y)).2 rfl
      exact ae_of_ae_map measurable_snd.aemeasurable this
    have h2 : cellCost h x lam = ∫ p, deriv h (x - y) * p.1 ∂lam := by
      refine integral_congr_ae ?_
      filter_upwards [h1] with p hp
      rw [hp]
    have h3 : ∫ z, z ∂(lam.map Prod.fst) = ∫ p, p.1 ∂lam :=
      integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable
    rw [h2, integral_const_mul, ← hl.1, h3]
  have hc : IsCellCoupling (Measure.dirac y) (sigma.map (fun z => (z, y))) := by
    constructor
    · rw [Measure.map_map measurable_fst mi]
      exact Measure.map_id
    · rw [Measure.map_map measurable_snd mi]
      change sigma.map (fun _ => y) = _
      rw [Measure.map_const, measure_univ, one_smul]
  refine ⟨_, ⟨hc, fun lam' hl' => ?_⟩, ?_⟩
  · rw [cost _ hc, cost _ hl']
  · intro A hA
    rw [Measure.map_apply mi (measurableSet_Ioi.prod hA), Measure.map_apply mi (measurableSet_Iio.prod hA)]
    by_cases hy : y ∈ A
    · convert sigma_half using 2 <;> (ext z; simp [hy])
    · have e1 : (fun z : ℝ => (z, y)) ⁻¹' (Set.Ioi 0 ×ˢ A) = ∅ := by ext z; simp [hy]
      have e2 : (fun z : ℝ => (z, y)) ⁻¹' (Set.Iio 0 ×ˢ A) = ∅ := by ext z; simp [hy]
      rw [e1, e2]

end Z4Cell

open Z4Cell OMA.S_arxiv_2106_08084_c2 MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084_c2.main := by
  intro h hd hc mu _ a b fib _ hsupp
  have hmono : StrictMono (deriv h) := by
    have := hc.strictMonoOn_deriv (fun x _ => hd x)
    exact strictMonoOn_univ.1 this
  constructor
  · intro H
    have hdir : ∀ᵐ x ∂mu, ∃ y, fib x = Measure.dirac y := by
      filter_upwards [H] with x hx
      obtain ⟨lam, hm, hz⟩ := hx
      refine dirac_of_min (a := a) (b := b) ?_ ?_ hm hz
      · intro u v huv
        exact hmono (by linarith)
      · rw [ae_iff]
        exact (prob_compl_eq_zero_iff measurableSet_Icc).2 (hsupp x)
    have mT : Measurable (fun x => ∫ y, y ∂(fib x)) :=
      (StronglyMeasurable.integral_kernel (κ := fib) (f := fun y : ℝ => y)
        measurable_id.stronglyMeasurable).measurable
    refine ⟨fun x => ∫ y, y ∂(fib x), mT, ?_⟩
    rw [← Measure.compProd_deterministic mT]
    refine Measure.compProd_congr ?_
    filter_upwards [hdir] with x hx
    obtain ⟨y, hy⟩ := hx
    rw [Kernel.deterministic_apply, hy, integral_dirac]
  · rintro ⟨T, mT, hT⟩
    rw [← Measure.compProd_deterministic mT] at hT
    have := Kernel.ae_eq_of_compProd_eq hT
    filter_upwards [this] with x hx
    rw [hx, Kernel.deterministic_apply]
    exact min_of_dirac h x (T x)
