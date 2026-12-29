import OMAStatements.S_mo_81728_c2

namespace Mo81728Proof

open MeasureTheory
open OMA.S_mo_81728_c2

/-! ## Section 1: Basic Measure Properties and Rescaling to `[0, 1)^N` -/

noncomputable def unitMeasure1 : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

noncomputable def unitMeasure (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi (fun _ : Fin N => unitMeasure1)

lemma isProbabilityMeasure_unifPeriod {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (unifPeriod t) := by
  constructor
  simp only [unifPeriod, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ico, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top

lemma isProbabilityMeasure_phaseMeasure (N : ℕ) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (phaseMeasure N t) := by
  have : IsProbabilityMeasure (unifPeriod t) := isProbabilityMeasure_unifPeriod ht
  unfold phaseMeasure
  infer_instance

lemma isProbabilityMeasure_unitMeasure1 : IsProbabilityMeasure unitMeasure1 := by
  constructor
  simp [unitMeasure1, Real.volume_Ico]

lemma isProbabilityMeasure_unitMeasure (N : ℕ) : IsProbabilityMeasure (unitMeasure N) := by
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  unfold unitMeasure
  infer_instance

lemma isRunning_of_le {t l s τ : ℝ} (ht : 0 < t) (htl : t ≤ l) :
    isRunning t l s τ := by
  refine ⟨⌊(τ - s) / t⌋, ?_, ?_⟩
  · have h1 : (⌊(τ - s) / t⌋ : ℝ) ≤ (τ - s) / t := Int.floor_le _
    have h2 : (⌊(τ - s) / t⌋ : ℝ) * t ≤ τ - s := (le_div_iff₀ ht).mp h1
    linarith
  · have h1 : (τ - s) / t < (⌊(τ - s) / t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : τ - s < ((⌊(τ - s) / t⌋ : ℝ) + 1) * t := (div_lt_iff₀ ht).mp h1
    linarith

lemma overlapEvent_eq_univ_of_le {N m : ℕ} {t l : ℝ} (hmN : m ≤ N) (ht : 0 < t) (htl : t ≤ l) :
    overlapEvent N m t l = Set.univ := by
  classical
  ext x
  simp only [Set.mem_univ, iff_true, overlapEvent]
  refine ⟨0, ?_⟩
  have hfilt : (Finset.univ.filter (fun i : Fin N => isRunning t l (x i) 0)) = Finset.univ := by
    ext i
    simp [isRunning_of_le ht htl]
  simpa [hfilt] using hmN

lemma overlapProb_eq_one_of_le {N m : ℕ} {t l : ℝ} (hmN : m ≤ N) (ht : 0 < t) (htl : t ≤ l) :
    overlapProb N m t l = 1 := by
  have : IsProbabilityMeasure (phaseMeasure N t) := isProbabilityMeasure_phaseMeasure N ht
  simp [overlapProb, overlapEvent_eq_univ_of_le hmN ht htl]

lemma isRunning_iff_fract {t l s τ : ℝ} (ht : 0 < t) (hlt : l ≤ t) :
    isRunning t l s τ ↔ Int.fract ((τ - s) / t) < l / t := by
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk1 : (k : ℝ) ≤ (τ - s) / t := (le_div_iff₀ ht).mpr (by linarith)
    have hk2 : (τ - s) / t < (k : ℝ) + l / t := (div_lt_iff₀ ht).mpr (by
      have : ((k : ℝ) + l / t) * t = (k : ℝ) * t + l := by field_simp
      linarith)
    have hlt1 : l / t ≤ 1 := (div_le_one ht).mpr hlt
    have hfl : ⌊(τ - s) / t⌋ = k := Int.floor_eq_iff.mpr ⟨hk1, by linarith⟩
    rw [Int.fract, hfl]
    linarith
  · intro h
    refine ⟨⌊(τ - s) / t⌋, ?_, ?_⟩
    · have h0 : 0 ≤ Int.fract ((τ - s) / t) := Int.fract_nonneg _
      rw [Int.fract] at h0
      have h1 : (⌊(τ - s) / t⌋ : ℝ) * t ≤ τ - s := (le_div_iff₀ ht).mp (by linarith)
      linarith
    · rw [Int.fract] at h
      have h1 : (τ - s) / t < (⌊(τ - s) / t⌋ : ℝ) + l / t := by linarith
      have h2 : τ - s < ((⌊(τ - s) / t⌋ : ℝ) + l / t) * t := (div_lt_iff₀ ht).mp h1
      have h3 : ((⌊(τ - s) / t⌋ : ℝ) + l / t) * t = (⌊(τ - s) / t⌋ : ℝ) * t + l := by field_simp
      linarith

noncomputable def activeCount (N : ℕ) (p : ℝ) (u : Fin N → ℝ) (τ : ℝ) : ℕ :=
  open Classical in
  (Finset.univ.filter (fun i : Fin N => Int.fract (τ - u i) < p)).card

noncomputable def unitOverlapEvent (N m : ℕ) (p : ℝ) : Set (Fin N → ℝ) :=
  {u | ∃ τ : ℝ, m ≤ activeCount N p u τ}

noncomputable def unitOverlapProb (N m : ℕ) (p : ℝ) : ℝ :=
  ((unitMeasure N) (unitOverlapEvent N m p)).toReal

lemma measurePreserving_scale1 {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (fun x : ℝ => x / t) (unifPeriod t) unitMeasure1 := by
  have hm : Measurable (fun x : ℝ => x / t) := measurable_id.div_const t
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  simp only [unifPeriod, unitMeasure1, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hs.preimage hm), Measure.restrict_apply hs]
  have hpre : (fun x : ℝ => x / t) ⁻¹' s ∩ Set.Ico 0 t =
      (fun x : ℝ => t⁻¹ * x) ⁻¹' (s ∩ Set.Ico 0 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, div_eq_inv_mul]
    constructor
    · rintro ⟨hxs, hx0, hxt⟩
      refine ⟨hxs, mul_nonneg (inv_nonneg.mpr ht.le) hx0, ?_⟩
      rw [← div_eq_inv_mul]
      exact (div_lt_one ht).mpr hxt
    · rintro ⟨hxs, hx0, hx1⟩
      rw [← div_eq_inv_mul] at hx0 hx1
      have hx_nonneg : 0 ≤ x := ((div_nonneg_iff.mp hx0).resolve_right (by rintro ⟨_, h⟩; linarith)).1
      exact ⟨hxs, hx_nonneg, (div_lt_one ht).mp hx1⟩
  rw [hpre, Real.volume_preimage_mul_left (inv_ne_zero ht.ne')]
  rw [inv_inv, abs_of_pos ht, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top, one_mul]

lemma measurePreserving_pi_const {N : ℕ} {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν]
    {f : ℝ → ℝ} (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (fun (x : Fin N → ℝ) (i : Fin N) => f (x i))
      (Measure.pi (fun _ : Fin N => μ)) (Measure.pi (fun _ : Fin N => ν)) := by
  have hm : Measurable (fun (x : Fin N → ℝ) (i : Fin N) => f (x i)) :=
    measurable_pi_lambda _ (fun i => hf.measurable.comp (measurable_pi_apply i))
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : Fin N → ℝ) (i : Fin N) => f (x i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => f ⁻¹' s i) := by
    ext x
    simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact hf.measure_preimage (hs i).nullMeasurableSet

lemma measurePreserving_scaleN (N : ℕ) {t : ℝ} (ht : 0 < t) :
    MeasurePreserving (fun (x : Fin N → ℝ) (i : Fin N) => x i / t)
      (phaseMeasure N t) (unitMeasure N) := by
  have : IsProbabilityMeasure (unifPeriod t) := isProbabilityMeasure_unifPeriod ht
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  exact measurePreserving_pi_const (measurePreserving_scale1 ht)

lemma overlapEvent_eq_preimage_unit {N m : ℕ} {t l : ℝ} (ht : 0 < t) (hlt : l ≤ t) :
    overlapEvent N m t l =
      (fun (x : Fin N → ℝ) (i : Fin N) => x i / t) ⁻¹' unitOverlapEvent N m (l / t) := by
  ext x
  simp only [overlapEvent, unitOverlapEvent, activeCount, Set.mem_preimage]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ / t, ?_⟩
    convert hτ using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isRunning_iff_fract ht hlt, sub_div]
  · rintro ⟨τ, hτ⟩
    refine ⟨τ * t, ?_⟩
    convert hτ using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isRunning_iff_fract ht hlt, sub_div, mul_div_cancel_right₀ τ ht.ne']

/-! ## Section 2: Deterministic Left-Endpoint Equivalence and Measurability -/

lemma fract_sub_eq_sub_fract {a b : ℝ} (h0 : 0 ≤ Int.fract a) (hab : Int.fract a ≤ Int.fract b) :
    Int.fract (b - a) = Int.fract b - Int.fract a := by
  have h1 : Int.fract b < 1 := Int.fract_lt_one b
  have hdiff : b - a = (Int.fract b - Int.fract a) + ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_sub]
    ring
  rw [hdiff, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

lemma mem_unitOverlapEvent_iff_exists_endpoint {N m : ℕ} {p : ℝ}
    (hm : 1 ≤ m) (u : Fin N → ℝ) :
    u ∈ unitOverlapEvent N m p ↔ ∃ i : Fin N, m ≤ activeCount N p u (u i) := by
  classical
  constructor
  · rintro ⟨τ, hτ⟩
    let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => Int.fract (τ - u j) < p)
    have hScard : m ≤ S.card := by simpa [activeCount, S] using hτ
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i, hiS, himin⟩ := Finset.exists_min_image S (fun j => Int.fract (τ - u j)) hSne
    refine ⟨i, ?_⟩
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin N => Int.fract (u i - u j) < p) := by
      intro j hjS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hjb : Int.fract (τ - u j) < p := (Finset.mem_filter.mp hjS).2
      have hij : Int.fract (τ - u i) ≤ Int.fract (τ - u j) := himin j hjS
      have hrew : u i - u j = (τ - u j) - (τ - u i) := by ring
      rw [hrew, fract_sub_eq_sub_fract (Int.fract_nonneg _) hij]
      have hi0 : 0 ≤ Int.fract (τ - u i) := Int.fract_nonneg _
      linarith
    have hle := Finset.card_le_card hsub
    have hle2 : m ≤ (Finset.univ.filter (fun j : Fin N => Int.fract (u i - u j) < p)).card :=
      le_trans hScard hle
    simpa [activeCount] using hle2
  · rintro ⟨i, hi⟩
    exact ⟨u i, hi⟩

lemma measurableSet_unitOverlapEvent {N m : ℕ} {p : ℝ} (hm : 1 ≤ m) :
    MeasurableSet (unitOverlapEvent N m p) := by
  classical
  have heq : unitOverlapEvent N m p =
      ⋃ i : Fin N, ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => m ≤ S.card),
        ⋂ j ∈ S, {u : Fin N → ℝ | Int.fract (u i - u j) < p} := by
    ext u
    rw [mem_unitOverlapEvent_iff_exists_endpoint hm]
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter,
      activeCount]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, Finset.univ.filter (fun j : Fin N => Int.fract (u i - u j) < p), hi, ?_⟩
      intro j hj
      exact (Finset.mem_filter.mp hj).2
    · rintro ⟨i, S, hSm, hS⟩
      refine ⟨i, le_trans hSm (Finset.card_le_card ?_)⟩
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hS j hj
  rw [heq]
  refine MeasurableSet.iUnion (fun i => MeasurableSet.biUnion (Finset.countable_toSet _) (fun S _ =>
    MeasurableSet.biInter (Finset.countable_toSet _) (fun j _ => ?_)))
  have hmf : Measurable (fun u : Fin N → ℝ => Int.fract (u i - u j)) :=
    measurable_fract.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  exact measurableSet_Iio.preimage hmf

lemma overlapProb_eq_unitOverlapProb {N m : ℕ} {t l : ℝ}
    (hm : 1 ≤ m) (ht : 0 < t) (hlt : l ≤ t) :
    overlapProb N m t l = unitOverlapProb N m (l / t) := by
  unfold overlapProb unitOverlapProb
  rw [overlapEvent_eq_preimage_unit ht hlt]
  have hms := measurableSet_unitOverlapEvent (N := N) (p := l / t) hm
  rw [(measurePreserving_scaleN N ht).measure_preimage hms.nullMeasurableSet]

lemma unitOverlapEvent_one_eq_univ {N : ℕ} {p : ℝ} (hN : 1 ≤ N) (hp : 0 < p) :
    unitOverlapEvent N 1 p = Set.univ := by
  classical
  ext u
  simp only [Set.mem_univ, iff_true, unitOverlapEvent]
  let i0 : Fin N := ⟨0, by omega⟩
  refine ⟨u i0, ?_⟩
  have hmem : i0 ∈ Finset.univ.filter (fun j : Fin N => Int.fract (u i0 - u j) < p) := by
    simp [hp]
  exact Finset.one_le_card.mpr ⟨i0, hmem⟩

lemma unitOverlapProb_one {N : ℕ} {p : ℝ} (hN : 1 ≤ N) (hp : 0 < p) :
    unitOverlapProb N 1 p = 1 := by
  have : IsProbabilityMeasure (unitMeasure N) := isProbabilityMeasure_unitMeasure N
  simp [unitOverlapProb, unitOverlapEvent_one_eq_univ hN hp]

/-! ## Section 3: Translation and Reflection Invariance of `Int.fract` on `[0, 1)` -/

lemma measurePreserving_fract_add (c : ℝ) :
    MeasurePreserving (fun y : ℝ => Int.fract (y + c)) unitMeasure1 unitMeasure1 := by
  have hm : Measurable (fun y : ℝ => Int.fract (y + c)) :=
    measurable_fract.comp (measurable_id.add_const c)
  refine ⟨hm, ?_⟩
  let a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hma : Measurable (fun y : ℝ => Int.fract (y + a)) :=
    measurable_fract.comp (measurable_id.add_const a)
  have hfun : (fun y : ℝ => Int.fract (y + c)) = (fun y : ℝ => Int.fract (y + a)) := by
    funext y
    have h1 : y + c = (y + a) + (⌊c⌋ : ℝ) := by
      simp only [a, Int.fract]
      ring
    rw [h1, Int.fract_add_intCast]
  ext s hs
  rw [Measure.map_apply hm hs, hfun, unitMeasure1,
    Measure.restrict_apply (hs.preimage hma), Measure.restrict_apply hs]
  have hsplit1 : Set.Ico (0 : ℝ) 1 = Set.Ico 0 (1 - a) ∪ Set.Ico (1 - a) 1 := by
    ext y; simp only [Set.mem_Ico, Set.mem_union]; constructor
    · intro ⟨h0, h1⟩; by_cases hy : y < 1 - a
      · exact Or.inl ⟨h0, hy⟩
      · exact Or.inr ⟨not_lt.mp hy, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
  have hdisj1 : Disjoint ((fun y : ℝ => Int.fract (y + a)) ⁻¹' s ∩ Set.Ico 0 (1 - a))
      ((fun y : ℝ => Int.fract (y + a)) ⁻¹' s ∩ Set.Ico (1 - a) 1) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.2.2, hy2.2.1]
  have hpart1 : (fun y : ℝ => Int.fract (y + a)) ⁻¹' s ∩ Set.Ico 0 (1 - a) =
      (fun y : ℝ => y + a) ⁻¹' (s ∩ Set.Ico a 1) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨hys, hy0, hy1⟩
      have hfr : Int.fract (y + a) = y + a := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hfr] at hys
      exact ⟨hys, by linarith, by linarith⟩
    · rintro ⟨hys, hya0, hya1⟩
      have hfr : Int.fract (y + a) = y + a := Int.fract_eq_self.mpr ⟨by linarith, hya1⟩
      rw [hfr]
      exact ⟨hys, by linarith, by linarith⟩
  have hpart2 : (fun y : ℝ => Int.fract (y + a)) ⁻¹' s ∩ Set.Ico (1 - a) 1 =
      (fun y : ℝ => y + (a - 1)) ⁻¹' (s ∩ Set.Ico 0 a) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨hys, hy0, hy1⟩
      have hrew : y + a = (y + (a - 1)) + ((1 : ℤ) : ℝ) := by push_cast; ring
      have hfr : Int.fract (y + a) = y + (a - 1) := by
        rw [hrew, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hfr] at hys
      exact ⟨hys, by linarith, by linarith⟩
    · rintro ⟨hys, hya0, hya1⟩
      have hrew : y + a = (y + (a - 1)) + ((1 : ℤ) : ℝ) := by push_cast; ring
      have hfr : Int.fract (y + a) = y + (a - 1) := by
        rw [hrew, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨hya0, by linarith⟩
      rw [hfr]
      exact ⟨hys, by linarith, by linarith⟩
  have hsplit2 : s ∩ Set.Ico (0 : ℝ) 1 = (s ∩ Set.Ico a 1) ∪ (s ∩ Set.Ico 0 a) := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union]; constructor
    · rintro ⟨hys, h0, h1⟩
      by_cases hy : a ≤ y
      · exact Or.inl ⟨hys, hy, h1⟩
      · exact Or.inr ⟨hys, h0, not_le.mp hy⟩
    · rintro (⟨hys, h0, h1⟩ | ⟨hys, h0, h1⟩) <;> exact ⟨hys, by linarith, by linarith⟩
  have hdisj2 : Disjoint (s ∩ Set.Ico a 1) (s ∩ Set.Ico 0 a) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.2.1, hy2.2.2]
  calc
    volume ((fun y : ℝ => Int.fract (y + a)) ⁻¹' s ∩ Set.Ico 0 1)
      = volume (((fun y : ℝ => Int.fract (y + a)) ⁻¹' s ∩ Set.Ico 0 (1 - a)) ∪
          ((fun y : ℝ => Int.fract (y + a)) ⁻¹' s ∩ Set.Ico (1 - a) 1)) := by
            rw [hsplit1, Set.inter_union_distrib_left]
    _ = volume ((fun y : ℝ => Int.fract (y + a)) ⁻¹' s ∩ Set.Ico 0 (1 - a)) +
        volume ((fun y : ℝ => Int.fract (y + a)) ⁻¹' s ∩ Set.Ico (1 - a) 1) :=
          measure_union hdisj1 ((hs.preimage hma).inter measurableSet_Ico)
    _ = volume ((fun y : ℝ => y + a) ⁻¹' (s ∩ Set.Ico a 1)) +
        volume ((fun y : ℝ => y + (a - 1)) ⁻¹' (s ∩ Set.Ico 0 a)) := by
          rw [hpart1, hpart2]
    _ = volume (s ∩ Set.Ico a 1) + volume (s ∩ Set.Ico 0 a) := by
          rw [measure_preimage_add_right, measure_preimage_add_right]
    _ = volume (s ∩ Set.Ico 0 1) := by
          rw [hsplit2, measure_union hdisj2 (hs.inter measurableSet_Ico)]

lemma measurePreserving_fract_neg :
    MeasurePreserving (fun y : ℝ => Int.fract (-y)) unitMeasure1 unitMeasure1 := by
  have hm : Measurable (fun y : ℝ => Int.fract (-y)) := measurable_fract.comp measurable_neg
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  simp only [unitMeasure1, Measure.restrict_apply (hs.preimage hm), Measure.restrict_apply hs]
  have hvol_eq : ∀ E : Set ℝ, volume (E ∩ Set.Ico (0 : ℝ) 1) = volume (E ∩ Set.Ioo (0 : ℝ) 1) := by
    intro E
    have hsub : E ∩ Set.Ioo (0 : ℝ) 1 ⊆ E ∩ Set.Ico (0 : ℝ) 1 :=
      Set.inter_subset_inter_right E Set.Ioo_subset_Ico_self
    have hsub2 : E ∩ Set.Ico (0 : ℝ) 1 ⊆ (E ∩ Set.Ioo (0 : ℝ) 1) ∪ {(0 : ℝ)} := by
      intro y ⟨hyE, hy0, hy1⟩
      rcases eq_or_lt_of_le hy0 with rfl | hpos
      · exact Or.inr rfl
      · exact Or.inl ⟨hyE, hpos, hy1⟩
    exact le_antisymm
      (le_trans (measure_mono hsub2) (le_trans (measure_union_le _ _) (by simp)))
      (measure_mono hsub)
  rw [hvol_eq, hvol_eq]
  have hpre : (fun y : ℝ => Int.fract (-y)) ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 =
      (fun y : ℝ => 1 - y) ⁻¹' (s ∩ Set.Ioo (0 : ℝ) 1) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨hys, hy0, hy1⟩
      have hrew : -y = (1 - y) + ((-1 : ℤ) : ℝ) := by push_cast; ring
      have hfr : Int.fract (-y) = 1 - y := by
        rw [hrew, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hfr] at hys
      exact ⟨hys, by linarith, by linarith⟩
    · rintro ⟨hys, hy0, hy1⟩
      have hrew : -y = (1 - y) + ((-1 : ℤ) : ℝ) := by push_cast; ring
      have hfr : Int.fract (-y) = 1 - y := by
        rw [hrew, Int.fract_add_intCast]
        exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [hfr]
      exact ⟨hys, by linarith, by linarith⟩
  rw [hpre]
  exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
    (hs.inter measurableSet_Ioo).nullMeasurableSet

lemma measurePreserving_fract_sub_left (c : ℝ) :
    MeasurePreserving (fun y : ℝ => Int.fract (c - y)) unitMeasure1 unitMeasure1 := by
  have hcomp : (fun y : ℝ => Int.fract (c - y)) =
      (fun z : ℝ => Int.fract (z + c)) ∘ (fun y : ℝ => Int.fract (-y)) := by
    funext y
    simp only [Function.comp_apply]
    have h1 : Int.fract (-y) + c = (c - y) + ((-⌊-y⌋ : ℤ) : ℝ) := by
      simp only [Int.fract, Int.cast_neg]
      ring
    rw [h1, Int.fract_add_intCast]
  rw [hcomp]
  exact (measurePreserving_fract_add c).comp measurePreserving_fract_neg

lemma measurePreserving_fract_sub_right (c : ℝ) :
    MeasurePreserving (fun y : ℝ => Int.fract (y - c)) unitMeasure1 unitMeasure1 := by
  simpa [sub_eq_add_neg] using measurePreserving_fract_add (-c)

lemma unitMeasure1_fract_sub_left_lt (c : ℝ) {p : ℝ} (hp1 : p ≤ 1) :
    unitMeasure1 {y : ℝ | Int.fract (c - y) < p} = ENNReal.ofReal p := by
  have hpre : {y : ℝ | Int.fract (c - y) < p} = (fun y : ℝ => Int.fract (c - y)) ⁻¹' Set.Iio p := rfl
  rw [hpre, (measurePreserving_fract_sub_left c).measure_preimage measurableSet_Iio.nullMeasurableSet]
  simp only [unitMeasure1, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 p := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨hyp, h0, _⟩; exact ⟨h0, hyp⟩
    · rintro ⟨h0, hyp⟩; exact ⟨hyp, h0, lt_of_lt_of_le hyp hp1⟩
  rw [hinter, Real.volume_Ico, sub_zero]

lemma unitMeasure1_fract_sub_right_lt (c : ℝ) {p : ℝ} (hp1 : p ≤ 1) :
    unitMeasure1 {y : ℝ | Int.fract (y - c) < p} = ENNReal.ofReal p := by
  have hpre : {y : ℝ | Int.fract (y - c) < p} = (fun y : ℝ => Int.fract (y - c)) ⁻¹' Set.Iio p := rfl
  rw [hpre, (measurePreserving_fract_sub_right c).measure_preimage measurableSet_Iio.nullMeasurableSet]
  simp only [unitMeasure1, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio p ∩ Set.Ico (0 : ℝ) 1 = Set.Ico 0 p := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ico]
    constructor
    · rintro ⟨hyp, h0, _⟩; exact ⟨h0, hyp⟩
    · rintro ⟨h0, hyp⟩; exact ⟨hyp, h0, lt_of_lt_of_le hyp hp1⟩
  rw [hinter, Real.volume_Ico, sub_zero]

/-! ## Section 4: Binomial Distribution and Conditioning Lemmas -/

lemma unitMeasure_card_eq (n : ℕ) (c : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    unitMeasure n
      {u : Fin n → ℝ | (Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card = k} =
    ENNReal.ofReal ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
  classical
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  let A : Finset (Fin n) → Set (Fin n → ℝ) := fun S =>
    Set.univ.pi (fun j : Fin n =>
      if j ∈ S then {y : ℝ | Int.fract (c - y) < p} else {y : ℝ | p ≤ Int.fract (c - y)})
  have hA_meas : ∀ S, MeasurableSet (A S) := by
    intro S
    refine MeasurableSet.univ_pi (fun j => ?_)
    have hmf : Measurable (fun y : ℝ => Int.fract (c - y)) :=
      measurable_fract.comp (measurable_const.sub measurable_id)
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]; exact measurableSet_Iio.preimage hmf
    · simp only [hj, ↓reduceIte]; exact measurableSet_Ici.preimage hmf
  have heq : {u : Fin n → ℝ |
        (Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card = k} =
      ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, A S := by
    ext u
    simp only [Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, A, Set.mem_univ_pi]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p), hcard, ?_⟩
      intro j
      by_cases hj : Int.fract (c - u j) < p
      · simp [hj]
      · simp [hj, le_of_not_gt hj]
    · rintro ⟨S, hScard, hSu⟩
      have hfilt : Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p) = S := by
        ext j
        have hj := hSu j
        by_cases hmem : j ∈ S
        · simp [hmem] at hj; simp [hmem, hj]
        · simp [hmem] at hj; simp [hmem, not_lt.mpr hj]
      change (Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card = k
      rw [hfilt, hScard]
  have hdisj : Set.PairwiseDisjoint
      (↑((Finset.univ : Finset (Fin n)).powersetCard k) : Set (Finset (Fin n))) A := by
    intro S1 _ S2 _ hne
    change Disjoint (A S1) (A S2)
    rw [Set.disjoint_left]
    intro u hu1 hu2
    apply hne
    ext j
    have h1 := hu1 j
    have h2 := hu2 j
    by_cases hj1 : j ∈ S1 <;> by_cases hj2 : j ∈ S2
    · simp [hj1, hj2]
    · simp [hj1] at h1; simp [hj2] at h2; linarith
    · simp [hj1] at h1; simp [hj2] at h2; linarith
    · simp [hj1, hj2]
  rw [heq, measure_biUnion_finset hdisj (fun S _ => hA_meas S)]
  have hA_val : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      unitMeasure n (A S) = ENNReal.ofReal (p ^ k * (1 - p) ^ (n - k)) := by
    intro S hS
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    rw [unitMeasure, Measure.pi_pi]
    have hcompl : unitMeasure1 {y : ℝ | p ≤ Int.fract (c - y)} = ENNReal.ofReal (1 - p) := by
      have hms : MeasurableSet {y : ℝ | Int.fract (c - y) < p} :=
        measurableSet_Iio.preimage (measurable_fract.comp (measurable_const.sub measurable_id))
      have hc : {y : ℝ | p ≤ Int.fract (c - y)} = {y : ℝ | Int.fract (c - y) < p}ᶜ := by
        ext y; simp
      rw [hc, prob_compl_eq_one_sub hms, unitMeasure1_fract_sub_left_lt c hp1,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hp0]
    have hprod : ∏ j : Fin n, unitMeasure1
          (if j ∈ S then {y : ℝ | Int.fract (c - y) < p} else {y : ℝ | p ≤ Int.fract (c - y)}) =
        ∏ j : Fin n, (if j ∈ S then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) := by
      refine Finset.prod_congr rfl (fun j _ => ?_)
      by_cases hj : j ∈ S
      · simp [hj, unitMeasure1_fract_sub_left_lt c hp1]
      · simp [hj, hcompl]
    rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun j : Fin n => j ∈ S)).card = k := by
      simpa using hScard
    have h2 : (Finset.univ.filter (fun j : Fin n => j ∉ S)).card = n - k := by
      have hfilt : Finset.univ.filter (fun j : Fin n => j ∉ S) = Finset.univ \ S := by
        ext j; simp
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hScard]
    rw [h1, h2, ← ENNReal.ofReal_pow hp0, ← ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - p),
      ← ENNReal.ofReal_mul (pow_nonneg hp0 k)]
  rw [Finset.sum_congr rfl hA_val, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

lemma unitMeasure_card_ge (n : ℕ) (c : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    unitMeasure n
      {u : Fin n → ℝ | m ≤ (Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card} =
    ENNReal.ofReal (binomTail n m p) := by
  classical
  let E : ℕ → Set (Fin n → ℝ) := fun k =>
    {u : Fin n → ℝ | (Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card = k}
  have hE_meas : ∀ k, MeasurableSet (E k) := by
    intro k
    have hfilt : ∀ S : Finset (Fin n),
        MeasurableSet (Set.univ.pi (fun j : Fin n =>
          if j ∈ S then {y : ℝ | Int.fract (c - y) < p} else {y : ℝ | p ≤ Int.fract (c - y)})) := by
      intro S
      refine MeasurableSet.univ_pi (fun j => ?_)
      have hmf : Measurable (fun y : ℝ => Int.fract (c - y)) :=
        measurable_fract.comp (measurable_const.sub measurable_id)
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte]; exact measurableSet_Iio.preimage hmf
      · simp only [hj, ↓reduceIte]; exact measurableSet_Ici.preimage hmf
    have heq : E k = ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        Set.univ.pi (fun j : Fin n =>
          if j ∈ S then {y : ℝ | Int.fract (c - y) < p} else {y : ℝ | p ≤ Int.fract (c - y)}) := by
      ext u
      simp only [E, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Set.mem_univ_pi]
      constructor
      · intro hcard
        refine ⟨Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p), hcard, ?_⟩
        intro j
        by_cases hj : Int.fract (c - u j) < p
        · simp [hj]
        · simp [hj, le_of_not_gt hj]
      · rintro ⟨S, hScard, hSu⟩
        have hf : Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p) = S := by
          ext j; have hj := hSu j
          by_cases hmem : j ∈ S
          · simp [hmem] at hj; simp [hmem, hj]
          · simp [hmem] at hj; simp [hmem, not_lt.mpr hj]
        change (Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card = k
        rw [hf, hScard]
    rw [heq]
    exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun S _ => hfilt S)
  have heq : {u : Fin n → ℝ |
        m ≤ (Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card} =
      ⋃ k ∈ Finset.Icc m n, E k := by
    ext u
    simp only [Set.mem_iUnion, Finset.mem_Icc, E]
    constructor
    · intro hm
      refine ⟨(Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card,
        ⟨hm, ?_⟩, rfl⟩
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    · rintro ⟨k, ⟨hmk, _⟩, hk⟩
      change (Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card = k at hk
      change m ≤ (Finset.univ.filter (fun j : Fin n => Int.fract (c - u j) < p)).card
      omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc m n) : Set ℕ) E := by
    intro k1 _ k2 _ hne
    change Disjoint (E k1) (E k2)
    rw [Set.disjoint_left]
    intro u h1 h2
    exact hne (h1.symm.trans h2)
  rw [heq, measure_biUnion_finset hdisj (fun k _ => hE_meas k)]
  have hval : ∀ k ∈ Finset.Icc m n,
      unitMeasure n (E k) = ENNReal.ofReal ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) :=
    fun k _ => unitMeasure_card_eq n c hp0 hp1 k
  rw [Finset.sum_congr rfl hval, ← ENNReal.ofReal_sum_of_nonneg]
  · rfl
  · intro k _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 k))
      (pow_nonneg (by linarith) _)

lemma unitMeasure_succ_eq_lintegral {n : ℕ} (i : Fin (n + 1)) {E : Set (Fin (n + 1) → ℝ)}
    (hE : MeasurableSet E) :
    unitMeasure (n + 1) E =
      ∫⁻ x, unitMeasure n {v : Fin n → ℝ | Fin.insertNth (α := fun _ => ℝ) i x v ∈ E} ∂unitMeasure1 := by
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  have : IsProbabilityMeasure (unitMeasure n) := isProbabilityMeasure_unitMeasure n
  have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitMeasure1) i
  have hsymm : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      (unitMeasure1.prod (unitMeasure n)) (unitMeasure (n + 1)) := by
    simpa [unitMeasure] using hmp.symm
  rw [← hsymm.measure_preimage hE.nullMeasurableSet]
  have hpre_meas : MeasurableSet
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm ⁻¹' E) :=
    hE.preimage hsymm.measurable
  rw [Measure.prod_apply hpre_meas]
  refine lintegral_congr (fun x => ?_)
  congr 1

lemma card_erase_insertNth {n : ℕ} (i : Fin (n + 1)) (p x : ℝ) (v : Fin n → ℝ) :
    open Classical in
    ((Finset.univ.erase i).filter
      (fun j : Fin (n + 1) =>
        Int.fract (Fin.insertNth (α := fun _ => ℝ) i x v i -
          Fin.insertNth (α := fun _ => ℝ) i x v j) < p)).card =
    (Finset.univ.filter (fun j : Fin n => Int.fract (x - v j) < p)).card := by
  classical
  symm
  refine Finset.card_bij (fun (j : Fin n) _ => i.succAbove j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨i.succAbove_ne j, ?_⟩
    simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hj
  · intro j1 _ j2 _ h
    exact Fin.succAbove_right_injective h
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk.1
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hk.2

lemma unitMeasure_erase_card_eq {n : ℕ} (i : Fin (n + 1)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    unitMeasure (n + 1)
      {u : Fin (n + 1) → ℝ |
        ((Finset.univ.erase i).filter (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card = k} =
    ENNReal.ofReal ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
  classical
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  let E : Set (Fin (n + 1) → ℝ) :=
    {u | ((Finset.univ.erase i).filter (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card = k}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ S ∈ (Finset.univ.erase i).powersetCard k,
        ⋂ j ∈ Finset.univ.erase i,
          if j ∈ S then {u : Fin (n + 1) → ℝ | Int.fract (u i - u j) < p}
          else {u : Fin (n + 1) → ℝ | p ≤ Int.fract (u i - u j)} := by
      ext u
      simp only [E, Set.mem_iUnion, Finset.mem_powersetCard, Set.mem_iInter]
      constructor
      · intro hcard
        refine ⟨(Finset.univ.erase i).filter (fun j => Int.fract (u i - u j) < p),
          ⟨Finset.filter_subset _ _, hcard⟩, ?_⟩
        intro j hj
        by_cases h : Int.fract (u i - u j) < p
        · simp [hj, h]
        · simp [hj, h, le_of_not_gt h]
      · rintro ⟨S, ⟨hSsub, hScard⟩, hSu⟩
        have hf : (Finset.univ.erase i).filter (fun j => Int.fract (u i - u j) < p) = S := by
          ext j
          by_cases hje : j ∈ Finset.univ.erase i
          · have hj := hSu j hje
            by_cases hmem : j ∈ S
            · simp [hmem] at hj; simp [hje, hmem, hj]
            · simp [hmem] at hj; simp [hje, hmem, not_lt.mpr hj]
          · have hnotS : j ∉ S := fun h => hje (hSsub h)
            simp [hje, hnotS]
        change ((Finset.univ.erase i).filter (fun j => Int.fract (u i - u j) < p)).card = k
        rw [hf, hScard]
    rw [heq]
    refine MeasurableSet.biUnion (Finset.countable_toSet _) (fun S _ =>
      MeasurableSet.biInter (Finset.countable_toSet _) (fun j _ => ?_))
    have hmf : Measurable (fun u : Fin (n + 1) → ℝ => Int.fract (u i - u j)) :=
      measurable_fract.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]; exact measurableSet_Iio.preimage hmf
    · simp only [hj, ↓reduceIte]; exact measurableSet_Ici.preimage hmf
  change unitMeasure (n + 1) E = _
  rw [unitMeasure_succ_eq_lintegral i hE_meas]
  have hfiber : ∀ x : ℝ,
      {v : Fin n → ℝ | Fin.insertNth (α := fun _ => ℝ) i x v ∈ E} =
      {v : Fin n → ℝ | (Finset.univ.filter (fun j : Fin n => Int.fract (x - v j) < p)).card = k} := by
    intro x
    ext v
    change ((Finset.univ.erase i).filter
      (fun j : Fin (n + 1) =>
        Int.fract (Fin.insertNth (α := fun _ => ℝ) i x v i -
          Fin.insertNth (α := fun _ => ℝ) i x v j) < p)).card = k ↔
      (Finset.univ.filter (fun j : Fin n => Int.fract (x - v j) < p)).card = k
    rw [card_erase_insertNth]
  simp only [hfiber, unitMeasure_card_eq n _ hp0 hp1 k]
  simp

lemma unitMeasure_erase_card_ge {n : ℕ} (i : Fin (n + 1)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    unitMeasure (n + 1)
      {u : Fin (n + 1) → ℝ |
        r ≤ ((Finset.univ.erase i).filter (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card} =
    ENNReal.ofReal (binomTail n r p) := by
  classical
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  let E : Set (Fin (n + 1) → ℝ) :=
    {u | r ≤ ((Finset.univ.erase i).filter (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ S ∈ (Finset.univ.erase i).powerset.filter (fun S => r ≤ S.card),
        ⋂ j ∈ S, {u : Fin (n + 1) → ℝ | Int.fract (u i - u j) < p} := by
      ext u
      simp only [E, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, Set.mem_iInter]
      constructor
      · intro hcard
        refine ⟨(Finset.univ.erase i).filter (fun j => Int.fract (u i - u j) < p),
          ⟨Finset.filter_subset _ _, hcard⟩, ?_⟩
        intro j hj
        exact (Finset.mem_filter.mp hj).2
      · rintro ⟨S, ⟨hSsub, hScard⟩, hSu⟩
        refine le_trans hScard (Finset.card_le_card ?_)
        intro j hj
        exact Finset.mem_filter.mpr ⟨hSsub hj, hSu j hj⟩
    rw [heq]
    refine MeasurableSet.biUnion (Finset.countable_toSet _) (fun S _ =>
      MeasurableSet.biInter (Finset.countable_toSet _) (fun j _ => ?_))
    exact measurableSet_Iio.preimage
      (measurable_fract.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))
  change unitMeasure (n + 1) E = _
  rw [unitMeasure_succ_eq_lintegral i hE_meas]
  have hfiber : ∀ x : ℝ,
      {v : Fin n → ℝ | Fin.insertNth (α := fun _ => ℝ) i x v ∈ E} =
      {v : Fin n → ℝ | r ≤ (Finset.univ.filter (fun j : Fin n => Int.fract (x - v j) < p)).card} := by
    intro x
    ext v
    change r ≤ ((Finset.univ.erase i).filter
      (fun j : Fin (n + 1) =>
        Int.fract (Fin.insertNth (α := fun _ => ℝ) i x v i -
          Fin.insertNth (α := fun _ => ℝ) i x v j) < p)).card ↔
      r ≤ (Finset.univ.filter (fun j : Fin n => Int.fract (x - v j) < p)).card
    rw [card_erase_insertNth]
  simp only [hfiber, unitMeasure_card_ge n _ hp0 hp1 r]
  simp

/-! ## Section 5: Pigeonhole Certainty Threshold and Universal Two-Sided Bounds -/

lemma unitOverlapProb_eq_one_of_pigeonhole {N m : ℕ} {p : ℝ}
    (hm : 1 ≤ m) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpig : ((m - 1 : ℕ) : ℝ) < (N : ℝ) * p) :
    unitOverlapProb N m p = 1 := by
  classical
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  have : IsProbabilityMeasure (unitMeasure N) := isProbabilityMeasure_unitMeasure N
  have huniv : unitOverlapEvent N m p = Set.univ := by
    ext u
    simp only [Set.mem_univ, iff_true]
    by_contra hnot
    have hall : ∀ τ : ℝ, activeCount N p u τ ≤ m - 1 := by
      intro τ
      have hlt : ¬ m ≤ activeCount N p u τ := fun h => hnot ⟨τ, h⟩
      omega
    let f : Fin N → ℝ → ℝ := fun i =>
      Set.indicator {τ : ℝ | Int.fract (τ - u i) < p} (fun _ => (1 : ℝ))
    have hf_meas : ∀ i : Fin N, MeasurableSet {τ : ℝ | Int.fract (τ - u i) < p} := fun i =>
      measurableSet_Iio.preimage (measurable_fract.comp (measurable_id.sub measurable_const))
    have hf_int : ∀ i : Fin N, Integrable (f i) unitMeasure1 := fun i =>
      (integrable_const (1 : ℝ)).indicator (hf_meas i)
    have hsum_le : ∀ τ : ℝ, (∑ i : Fin N, f i τ) ≤ ((m - 1 : ℕ) : ℝ) := by
      intro τ
      have hsum_eq : (∑ i : Fin N, f i τ) = (activeCount N p u τ : ℝ) := by
        simp only [f, activeCount, Set.indicator_apply, Finset.sum_boole]
        rfl
      rw [hsum_eq]
      exact_mod_cast hall τ
    have hint_le :
        (∫ τ, (∑ i : Fin N, f i τ) ∂unitMeasure1) ≤ ∫ _τ, ((m - 1 : ℕ) : ℝ) ∂unitMeasure1 :=
      integral_mono (integrable_finsetSum _ (fun i _ => hf_int i)) (integrable_const _) hsum_le
    have hlhs : (∫ τ, (∑ i : Fin N, f i τ) ∂unitMeasure1) = (N : ℝ) * p := by
      rw [integral_finsetSum _ (fun i _ => hf_int i)]
      have hterm : ∀ i : Fin N, (∫ τ, f i τ ∂unitMeasure1) = p := by
        intro i
        simp only [f, integral_indicator_const _ (hf_meas i), smul_eq_mul, mul_one,
          Measure.real_def, unitMeasure1_fract_sub_right_lt (u i) hp1]
        exact ENNReal.toReal_ofReal hp0.le
      simp [hterm]
    have hrhs : (∫ _τ, ((m - 1 : ℕ) : ℝ) ∂unitMeasure1) = ((m - 1 : ℕ) : ℝ) := by
      simp
    linarith
  simp [unitOverlapProb, huniv]

lemma binomTail_nonneg (n m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binomTail n m p := by
  refine Finset.sum_nonneg (fun k _ => ?_)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 k))
    (pow_nonneg (by linarith) _)

lemma binomTail_le_unitOverlapProb {N m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail N m p ≤ unitOverlapProb N m p := by
  have : IsProbabilityMeasure (unitMeasure N) := isProbabilityMeasure_unitMeasure N
  have hsub :
      {u : Fin N → ℝ | m ≤ (Finset.univ.filter (fun j : Fin N => Int.fract (0 - u j) < p)).card} ⊆
      unitOverlapEvent N m p := by
    intro u hu
    exact ⟨0, hu⟩
  have hle : ENNReal.ofReal (binomTail N m p) ≤ unitMeasure N (unitOverlapEvent N m p) := by
    rw [← unitMeasure_card_ge N 0 hp0 hp1 m]
    exact measure_mono hsub
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rwa [ENNReal.toReal_ofReal (binomTail_nonneg N m hp0 hp1)] at hto

lemma unitOverlapProb_le_union_bound {N m : ℕ} {p : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    unitOverlapProb N m p ≤ (N : ℝ) * binomTail (N - 1) (m - 1) p := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hsub : unitOverlapEvent (n + 1) m p ⊆
      ⋃ i : Fin (n + 1),
        {u : Fin (n + 1) → ℝ |
          m - 1 ≤ ((Finset.univ.erase i).filter
            (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card} := by
    intro u hu
    rw [mem_unitOverlapEvent_iff_exists_endpoint hm] at hu
    obtain ⟨i, hi⟩ := hu
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hi_mem : i ∈ Finset.univ.filter (fun j : Fin (n + 1) => Int.fract (u i - u j) < p) := by
      simp [hp0]
    have herase :
        (Finset.univ.erase i).filter (fun j : Fin (n + 1) => Int.fract (u i - u j) < p) =
        (Finset.univ.filter (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).erase i := by
      ext j; simp [and_comm]
    change m - 1 ≤ _
    rw [herase, Finset.card_erase_of_mem hi_mem]
    have hi' : m ≤ (Finset.univ.filter (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card := hi
    omega
  have hle1 : unitMeasure (n + 1) (unitOverlapEvent (n + 1) m p) ≤
      ∑ i : Fin (n + 1),
        unitMeasure (n + 1)
          {u : Fin (n + 1) → ℝ |
            m - 1 ≤ ((Finset.univ.erase i).filter
              (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card} :=
    le_trans (measure_mono hsub) (measure_iUnion_fintype_le _ _)
  have hsum : (∑ i : Fin (n + 1),
        unitMeasure (n + 1)
          {u : Fin (n + 1) → ℝ |
            m - 1 ≤ ((Finset.univ.erase i).filter
              (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card}) =
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * binomTail n (m - 1) p) := by
    simp only [unitMeasure_erase_card_ge _ hp0.le hp1 (m - 1), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [hsum] at hle1
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (binomTail_nonneg n (m - 1) hp0.le hp1))] at hto
  unfold unitOverlapProb
  simpa using hto

def goodConfig (N : ℕ) : Set (Fin N → ℝ) :=
  {u | (∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1) ∧ Function.Injective u}

lemma unitMeasure_compl_goodConfig (N : ℕ) :
    unitMeasure N (goodConfig N)ᶜ = 0 := by
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  have hsub : (goodConfig N)ᶜ ⊆
      (⋃ i : Fin N, {u : Fin N → ℝ | u i ∉ Set.Ioo (0 : ℝ) 1}) ∪
      (⋃ i : Fin N, ⋃ j ∈ Finset.univ.erase i, {u : Fin N → ℝ | u i = u j}) := by
    intro u hu
    change ¬ ((∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1) ∧ Function.Injective u) at hu
    rw [not_and] at hu
    by_cases hIoo : ∀ i : Fin N, u i ∈ Set.Ioo (0 : ℝ) 1
    · right
      have hnotinj : ¬ Function.Injective u := hu hIoo
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, hij, hne⟩ := hnotinj
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨by simp [hne.symm], hij⟩⟩⟩
    · left
      push Not at hIoo
      obtain ⟨i, hi⟩ := hIoo
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null (fun i => ?_)
    have hpre : {u : Fin N → ℝ | u i ∉ Set.Ioo (0 : ℝ) 1} =
        Set.univ.pi (fun j : Fin N => if j = i then (Set.Ioo (0 : ℝ) 1)ᶜ else Set.univ) := by
      ext u; simp
    rw [hpre, unitMeasure, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [↓reduceIte, unitMeasure1, Measure.restrict_apply measurableSet_Ioo.compl]
    have hsub0 : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Ico 0 1 ⊆ {(0 : ℝ)} := by
      intro x ⟨hnot, h0, h1⟩
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hnot
      rcases hnot with hle | hge
      · exact le_antisymm hle h0
      · linarith
    exact measure_mono_null hsub0 (by simp)
  · refine measure_iUnion_null (fun i => measure_iUnion_null (fun j => measure_iUnion_null (fun hj => ?_)))
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by
      intro h0; subst h0; exact Fin.elim0 i : N ≠ 0)
    have hmeas : MeasurableSet {u : Fin (n + 1) → ℝ | u i = u j} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    rw [unitMeasure_succ_eq_lintegral i hmeas]
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hji
    have hzero : ∀ x : ℝ, unitMeasure n {v : Fin n → ℝ | x = v j'} = 0 := by
      intro x
      have heq : {v : Fin n → ℝ | x = v j'} =
          Set.univ.pi (fun k : Fin n => if k = j' then {x} else Set.univ) := by
        ext v
        simp [eq_comm]
      rw [heq, unitMeasure, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ j') ?_
      simp [unitMeasure1]
    simp [hzero]

lemma fract_sub_of_Ioo_lt {a b : ℝ} (ha1 : a < 1) (hb0 : 0 < b)
    (hba : b < a) : Int.fract (a - b) = a - b :=
  Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

lemma fract_sub_of_Ioo_le {a b : ℝ} (ha1 : a < 1) (hb0 : 0 < b)
    (hba : b ≤ a) : Int.fract (a - b) = a - b :=
  Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

lemma fract_sub_of_Ioo_gt {a b : ℝ} (ha0 : 0 < a) (hb1 : b < 1)
    (hab : a < b) : Int.fract (a - b) = a - b + 1 := by
  have hrew : a - b = (a - b + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
  conv_lhs => rw [hrew]
  rw [Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

lemma fract_zero_sub_of_Ioo {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Int.fract (0 - b) = 1 - b := by
  have hrew : 0 - b = (1 - b) + ((-1 : ℤ) : ℝ) := by push_cast; ring
  rw [hrew, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

lemma good_first_entry_exact {N m : ℕ} {p : ℝ}
    (hm : 1 ≤ m) (hp0 : 0 < p) {u : Fin N → ℝ}
    (hgood : u ∈ goodConfig N) (hov : u ∈ unitOverlapEvent N m p)
    (h0 : activeCount N p u 0 < m) :
    ∃ i0 : Fin N,
      ((Finset.univ.erase i0).filter (fun j : Fin N => Int.fract (u i0 - u j) < p)).card = m - 1 := by
  classical
  have hIoo := hgood.1
  have hinj := hgood.2
  rw [mem_unitOverlapEvent_iff_exists_endpoint hm] at hov
  let E : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => m ≤ activeCount N p u (u i))
  have hEne : E.Nonempty := by
    obtain ⟨i, hi⟩ := hov
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i0, hi0E, hi0min⟩ := Finset.exists_min_image E u hEne
  have hi0_ge : m ≤ activeCount N p u (u i0) := (Finset.mem_filter.mp hi0E).2
  let S : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => Int.fract (u i0 - u j) < p)
  have hi0S : i0 ∈ S := by simp [S, hp0]
  let T : Finset (Fin N) := (Finset.univ.erase i0).filter (fun j : Fin N => Int.fract (u i0 - u j) < p)
  have hT_eq : T = S.erase i0 := by ext j; simp [T, S, and_comm]
  have hT_ge : m - 1 ≤ T.card := by
    rw [hT_eq, Finset.card_erase_of_mem hi0S]
    have hSge : m ≤ S.card := by simpa [activeCount, S] using hi0_ge
    omega
  refine ⟨i0, ?_⟩
  by_contra hne
  change T.card ≠ m - 1 at hne
  have hT_m : m ≤ T.card := by omega
  let Tleft : Finset (Fin N) := T.filter (fun j : Fin N => u j < u i0)
  by_cases hTL : Tleft.Nonempty
  · obtain ⟨j1, hj1L, hj1max⟩ := Finset.exists_max_image Tleft u hTL
    have hj1T : j1 ∈ T := (Finset.mem_filter.mp hj1L).1
    have hj1lt : u j1 < u i0 := (Finset.mem_filter.mp hj1L).2
    have hT_sub : T ⊆ Finset.univ.filter (fun j : Fin N => Int.fract (u j1 - u j) < p) := by
      intro j hjT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hjne : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hjT).1).1
      have hj_act : Int.fract (u i0 - u j) < p := (Finset.mem_filter.mp hjT).2
      have hu_ne : u j ≠ u i0 := fun h => hjne (hinj h)
      have hi0_b := hIoo i0
      have hj1_b := hIoo j1
      have hj_b := hIoo j
      by_cases hlt : u j < u i0
      · have hjL : j ∈ Tleft := Finset.mem_filter.mpr ⟨hjT, hlt⟩
        have hj_le : u j ≤ u j1 := hj1max j hjL
        rw [fract_sub_of_Ioo_le hj1_b.2 hj_b.1 hj_le]
        rw [fract_sub_of_Ioo_lt hi0_b.2 hj_b.1 hlt] at hj_act
        linarith
      · have hgt : u i0 < u j := lt_of_le_of_ne (not_lt.mp hlt) hu_ne.symm
        rw [fract_sub_of_Ioo_gt hj1_b.1 hj_b.2 (lt_trans hj1lt hgt)]
        rw [fract_sub_of_Ioo_gt hi0_b.1 hj_b.2 hgt] at hj_act
        linarith
    have hj1_cnt : m ≤ activeCount N p u (u j1) := by
      simpa [activeCount] using le_trans hT_m (Finset.card_le_card hT_sub)
    have hj1E : j1 ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ j1, hj1_cnt⟩
    linarith [hi0min j1 hj1E]
  · have hT_sub : T ⊆ Finset.univ.filter (fun j : Fin N => Int.fract (0 - u j) < p) := by
      intro j hjT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hjne : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hjT).1).1
      have hj_act : Int.fract (u i0 - u j) < p := (Finset.mem_filter.mp hjT).2
      have hu_ne : u j ≠ u i0 := fun h => hjne (hinj h)
      have hnotlt : ¬ u j < u i0 := fun hlt =>
        hTL ⟨j, Finset.mem_filter.mpr ⟨hjT, hlt⟩⟩
      have hgt : u i0 < u j := lt_of_le_of_ne (not_lt.mp hnotlt) hu_ne.symm
      have hi0_b := hIoo i0
      have hj_b := hIoo j
      rw [fract_zero_sub_of_Ioo hj_b.1 hj_b.2]
      rw [fract_sub_of_Ioo_gt hi0_b.1 hj_b.2 hgt] at hj_act
      linarith [hi0_b.1]
    have h0_ge : m ≤ activeCount N p u 0 := by
      simpa [activeCount] using le_trans hT_m (Finset.card_le_card hT_sub)
    omega

lemma unitOverlapProb_le_glaz_naus_alm {N m : ℕ} {p : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    unitOverlapProb N m p ≤
      binomTail N m p +
        (N : ℝ) * ((N - 1).choose (m - 1) : ℝ) * p ^ (m - 1) * (1 - p) ^ (N - m) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hsub : unitOverlapEvent (n + 1) m p ⊆
      (goodConfig (n + 1))ᶜ ∪
      {u : Fin (n + 1) → ℝ | m ≤ activeCount (n + 1) p u 0} ∪
      ⋃ i : Fin (n + 1),
        {u : Fin (n + 1) → ℝ |
          ((Finset.univ.erase i).filter
            (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card = m - 1} := by
    intro u hu
    by_cases hgood : u ∈ goodConfig (n + 1)
    · by_cases h0 : m ≤ activeCount (n + 1) p u 0
      · exact Or.inl (Or.inr h0)
      · right
        obtain ⟨i0, hi0⟩ := good_first_entry_exact hm hp0 hgood hu (not_le.mp h0)
        exact Set.mem_iUnion.mpr ⟨i0, hi0⟩
    · exact Or.inl (Or.inl hgood)
  have hle1 : unitMeasure (n + 1) (unitOverlapEvent (n + 1) m p) ≤
      unitMeasure (n + 1) (goodConfig (n + 1))ᶜ +
      unitMeasure (n + 1) {u : Fin (n + 1) → ℝ | m ≤ activeCount (n + 1) p u 0} +
      ∑ i : Fin (n + 1),
        unitMeasure (n + 1)
          {u : Fin (n + 1) → ℝ |
            ((Finset.univ.erase i).filter
              (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card = m - 1} :=
    le_trans (measure_mono hsub)
      (le_trans (measure_union_le _ _)
        (add_le_add (measure_union_le _ _) (measure_iUnion_fintype_le _ _)))
  rw [unitMeasure_compl_goodConfig, zero_add] at hle1
  have hterm1 : unitMeasure (n + 1) {u : Fin (n + 1) → ℝ | m ≤ activeCount (n + 1) p u 0} =
      ENNReal.ofReal (binomTail (n + 1) m p) :=
    unitMeasure_card_ge (n + 1) 0 hp0.le hp1 m
  have hexp : n - (m - 1) = n + 1 - m := by omega
  have hterm2 : (∑ i : Fin (n + 1),
        unitMeasure (n + 1)
          {u : Fin (n + 1) → ℝ |
            ((Finset.univ.erase i).filter
              (fun j : Fin (n + 1) => Int.fract (u i - u j) < p)).card = m - 1}) =
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (n.choose (m - 1) : ℝ) *
        p ^ (m - 1) * (1 - p) ^ (n + 1 - m)) := by
    simp only [unitMeasure_erase_card_eq _ hp0.le hp1 (m - 1), hexp, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    ring_nf
  rw [hterm1, hterm2, ← ENNReal.ofReal_add (binomTail_nonneg _ _ hp0.le hp1)
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hp0.le _)) (pow_nonneg (by linarith) _))] at hle1
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
  rw [ENNReal.toReal_ofReal (add_nonneg (binomTail_nonneg _ _ hp0.le hp1)
    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg hp0.le _)) (pow_nonneg (by linarith) _)))] at hto
  unfold unitOverlapProb
  simpa using hto

/-! ## Section 6: Fixed-Zero Reduction, Unified Affine Simplex Volume, and Stevens Formulas -/

lemma unitMeasure_eq_volume_restrict (M : ℕ) :
    unitMeasure M = volume.restrict (Set.univ.pi (fun _ : Fin M => Set.Ico (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  unfold unitMeasure
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin M => Set.Ico (0 : ℝ) 1) =
      Set.univ.pi (fun i : Fin M => s i ∩ Set.Ico (0 : ℝ) 1) := by
    ext x; simp [forall_and]
  rw [hinter, volume_pi_pi]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [unitMeasure1, Measure.restrict_apply (hs i)]

lemma unitMeasure_eq_volume_of_subset {M : ℕ} {E : Set (Fin M → ℝ)}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.univ.pi (fun _ : Fin M => Set.Ico (0 : ℝ) 1)) :
    unitMeasure M E = volume E := by
  rw [unitMeasure_eq_volume_restrict, Measure.restrict_apply hE, Set.inter_eq_left.mpr hsub]

lemma measurePreserving_permMap {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    MeasurePreserving (fun (w : Fin M → ℝ) => w ∘ σ) (unitMeasure M) (unitMeasure M) := by
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  have hm : Measurable (fun (w : Fin M → ℝ) => w ∘ σ) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (σ i))
  refine ⟨hm, ?_⟩
  unfold unitMeasure
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (w : Fin M → ℝ) => w ∘ σ) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin M => s (σ.symm i)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
    constructor
    · intro h i; simpa using h (σ.symm i)
    · intro h i; simpa using h (σ i)
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun i => unitMeasure1 (s i))

lemma activeCount_cons_shift {M : ℕ} (p x τ : ℝ) (v : Fin M → ℝ) :
    activeCount (M + 1) p (Fin.cons x v) τ =
    activeCount (M + 1) p (Fin.cons 0 (fun k : Fin M => Int.fract (v k - x))) (τ - x) := by
  classical
  unfold activeCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine Fin.cases ?_ ?_ i
  · simp
  · intro k
    simp only [Fin.cons_succ]
    have hrew : τ - x - Int.fract (v k - x) = (τ - v k) + (⌊v k - x⌋ : ℝ) := by
      simp only [Int.fract]
      ring
    rw [hrew, Int.fract_add_intCast]

lemma unitMeasure_overlap_eq_fixed_zero {M m : ℕ} {p : ℝ} (hm : 1 ≤ m) :
    unitMeasure (M + 1) (unitOverlapEvent (M + 1) m p) =
    unitMeasure M {w : Fin M → ℝ | Fin.cons 0 w ∈ unitOverlapEvent (M + 1) m p} := by
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  have hms := measurableSet_unitOverlapEvent (N := M + 1) (p := p) hm
  rw [unitMeasure_succ_eq_lintegral (0 : Fin (M + 1)) hms]
  have hcons0 : ∀ (x : ℝ) (v : Fin M → ℝ),
      Fin.insertNth (α := fun _ => ℝ) (0 : Fin (M + 1)) x v = Fin.cons x v :=
    fun x v => Fin.insertNth_zero (α := fun _ => ℝ) x v
  simp only [hcons0]
  have hmeas0 : MeasurableSet {w : Fin M → ℝ | Fin.cons 0 w ∈ unitOverlapEvent (M + 1) m p} := by
    have hmc : Measurable (fun w : Fin M → ℝ => (Fin.cons (0 : ℝ) w : Fin (M + 1) → ℝ)) := by
      refine measurable_pi_lambda _ (fun i => ?_)
      refine Fin.cases ?_ ?_ i
      · exact measurable_const
      · intro k; exact measurable_pi_apply k
    exact hms.preimage hmc
  have hfiber : ∀ x : ℝ,
      unitMeasure M {v : Fin M → ℝ | Fin.cons x v ∈ unitOverlapEvent (M + 1) m p} =
      unitMeasure M {w : Fin M → ℝ | Fin.cons 0 w ∈ unitOverlapEvent (M + 1) m p} := by
    intro x
    have hpre : {v : Fin M → ℝ | Fin.cons x v ∈ unitOverlapEvent (M + 1) m p} =
        (fun (v : Fin M → ℝ) (k : Fin M) => Int.fract (v k - x)) ⁻¹'
          {w : Fin M → ℝ | Fin.cons 0 w ∈ unitOverlapEvent (M + 1) m p} := by
      ext v
      simp only [Set.mem_preimage, unitOverlapEvent]
      constructor
      · rintro ⟨τ, hτ⟩
        exact ⟨τ - x, by rwa [← activeCount_cons_shift]⟩
      · rintro ⟨τ, hτ⟩
        refine ⟨τ + x, ?_⟩
        rw [activeCount_cons_shift]
        simpa using hτ
    rw [hpre]
    exact (measurePreserving_pi_const (measurePreserving_fract_sub_right x)).measure_preimage
      hmeas0.nullMeasurableSet
  simp [hfiber]

lemma activeCount_cons_perm {M : ℕ} (p τ : ℝ) (w : Fin M → ℝ) (σ : Equiv.Perm (Fin M)) :
    activeCount (M + 1) p (Fin.cons 0 (w ∘ σ)) τ = activeCount (M + 1) p (Fin.cons 0 w) τ := by
  classical
  unfold activeCount
  let e : Fin (M + 1) ≃ Fin (M + 1) :=
    { toFun := Fin.cases 0 (fun k => (σ k).succ)
      invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
      left_inv := fun i => Fin.cases rfl (fun k => by simp) i
      right_inv := fun i => Fin.cases rfl (fun k => by simp) i }
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine Fin.cases ?_ ?_ i hi
    · intro h; simpa [e] using h
    · intro k h; simpa [e] using h
  · intro i1 _ i2 _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine Fin.cases ?_ ?_ j hj
    · intro h; simpa [e] using h
    · intro k h; simpa [e] using h

def extPt (M : ℕ) (w : Fin M → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if h : k - 1 < M then w ⟨k - 1, h⟩
  else 1

def gap (M : ℕ) (w : Fin M → ℝ) (j : Fin (M + 1)) : ℝ :=
  extPt M w (j.val + 1) - extPt M w j.val

def gapSimplex (M : ℕ) (a : Fin (M + 1) → ℝ) : Set (Fin M → ℝ) :=
  {w | ∀ j : Fin (M + 1), a j < gap M w j}

def gapSimplexClosed (M : ℕ) (a : Fin (M + 1) → ℝ) : Set (Fin M → ℝ) :=
  {w | ∀ j : Fin (M + 1), a j ≤ gap M w j}

def stdOpen (M : ℕ) : Set (Fin M → ℝ) :=
  gapSimplex M (fun _ => 0)

lemma measurable_extPt (M : ℕ) (k : ℕ) : Measurable (fun w : Fin M → ℝ => extPt M w k) := by
  unfold extPt
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _
  · exact measurable_const

lemma measurable_gap (M : ℕ) (j : Fin (M + 1)) : Measurable (fun w : Fin M → ℝ => gap M w j) :=
  (measurable_extPt M (j.val + 1)).sub (measurable_extPt M j.val)

lemma measurableSet_gapSimplex (M : ℕ) (a : Fin (M + 1) → ℝ) :
    MeasurableSet (gapSimplex M a) := by
  have heq : gapSimplex M a = ⋂ j : Fin (M + 1), {w : Fin M → ℝ | a j < gap M w j} := by
    ext w; simp [gapSimplex]
  rw [heq]
  exact MeasurableSet.iInter (fun j => measurableSet_Ioi.preimage (measurable_gap M j))

lemma measurableSet_gapSimplexClosed (M : ℕ) (a : Fin (M + 1) → ℝ) :
    MeasurableSet (gapSimplexClosed M a) := by
  have heq : gapSimplexClosed M a = ⋂ j : Fin (M + 1), {w : Fin M → ℝ | a j ≤ gap M w j} := by
    ext w; simp [gapSimplexClosed]
  rw [heq]
  exact MeasurableSet.iInter (fun j => measurableSet_Ici.preimage (measurable_gap M j))

lemma sum_gap_eq_one (M : ℕ) (w : Fin M → ℝ) :
    (∑ j : Fin (M + 1), gap M w j) = 1 := by
  have h1 : (∑ j : Fin (M + 1), gap M w j) =
      ∑ r ∈ Finset.range (M + 1), (extPt M w (r + 1) - extPt M w r) := by
    simp only [gap]
    rw [Fin.sum_univ_eq_sum_range (fun r => extPt M w (r + 1) - extPt M w r)]
  rw [h1, Finset.sum_range_sub (extPt M w) (M + 1)]
  simp [extPt]

lemma extPt_eq_cons (M : ℕ) (w : Fin M → ℝ) (i : Fin (M + 1)) :
    Fin.cons (α := fun _ => ℝ) (0 : ℝ) w i = extPt M w i.val := by
  refine Fin.cases ?_ ?_ i
  · simp [extPt]
  · intro k
    simp [extPt, k.isLt]

lemma mem_stdOpen_iff (M : ℕ) (w : Fin M → ℝ) :
    w ∈ stdOpen M ↔
      (∀ k : Fin M, w k ∈ Set.Ioo (0 : ℝ) 1) ∧ StrictMono w := by
  constructor
  · intro hw
    have hstep : ∀ r : ℕ, r < M + 1 → extPt M w r < extPt M w (r + 1) := by
      intro r hr
      have hg := hw ⟨r, hr⟩
      simp only [gap] at hg
      linarith
    have hmono : ∀ r s : ℕ, r < s → s ≤ M + 1 → extPt M w r < extPt M w s := by
      intro r s hrs hs
      induction s with
      | zero => omega
      | succ s ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrs) with rfl | hlt
        · exact hstep r (by omega)
        · exact lt_trans (ih hlt (by omega)) (hstep s (by omega))
    refine ⟨fun k => ?_, fun k1 k2 hk => ?_⟩
    · have h0 : extPt M w 0 < extPt M w (k.val + 1) := hmono 0 (k.val + 1) (by omega) (by omega)
      have h1 : extPt M w (k.val + 1) < extPt M w (M + 1) :=
        hmono (k.val + 1) (M + 1) (by omega) le_rfl
      simp only [extPt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, k.isLt,
        lt_irrefl, ↓reduceDIte] at h0 h1
      exact ⟨h0, h1⟩
    · have hlt : extPt M w (k1.val + 1) < extPt M w (k2.val + 1) :=
        hmono (k1.val + 1) (k2.val + 1) (by omega) (by omega)
      simpa [extPt, k1.isLt, k2.isLt] using hlt
  · rintro ⟨hIoo, hsm⟩ j
    simp only [gap, extPt]
    by_cases hj0 : j.val = 0
    · by_cases hM : 0 < M
      · simp [hj0, hM, (hIoo ⟨0, hM⟩).1]
      · simp [hj0, hM]
    · by_cases hjM : j.val < M
      · have hj1 : j.val - 1 < M := by omega
        have hlt : (⟨j.val - 1, hj1⟩ : Fin M) < ⟨j.val, hjM⟩ := by
          change j.val - 1 < j.val; omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hjM, hj0, hj1, ↓reduceDIte]
        linarith [hsm hlt]
      · have hj1 : j.val - 1 < M := by omega
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hjM, hj0, hj1, ↓reduceDIte]
        linarith [(hIoo ⟨j.val - 1, hj1⟩).2]

lemma gapSimplex_subset_stdOpen {M : ℕ} {a : Fin (M + 1) → ℝ} (ha : ∀ j, 0 ≤ a j) :
    gapSimplex M a ⊆ stdOpen M := fun _ hw j => lt_of_le_of_lt (ha j) (hw j)

lemma stdOpen_subset_Ico (M : ℕ) :
    stdOpen M ⊆ Set.univ.pi (fun _ : Fin M => Set.Ico (0 : ℝ) 1) := by
  intro w hw k _
  have h := ((mem_stdOpen_iff M w).mp hw).1 k
  exact Set.Ioo_subset_Ico_self h

lemma volume_stdOpen (M : ℕ) :
    volume (stdOpen M) = ENNReal.ofReal ((M.factorial : ℝ)⁻¹) := by
  have : IsProbabilityMeasure (unitMeasure M) := isProbabilityMeasure_unitMeasure M
  let P : Equiv.Perm (Fin M) → Set (Fin M → ℝ) :=
    fun σ => (fun (w : Fin M → ℝ) => w ∘ σ) ⁻¹' stdOpen M
  have hP_meas : ∀ σ, MeasurableSet (P σ) := fun σ =>
    (measurableSet_gapSimplex M _).preimage (measurePreserving_permMap σ).measurable
  have hP_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin M))) :
      Set (Equiv.Perm (Fin M))) P := by
    intro σ1 _ σ2 _ hne
    change Disjoint (P σ1) (P σ2)
    rw [Set.disjoint_left]
    intro w h1 h2
    have hsm1 : StrictMono (w ∘ σ1) := ((mem_stdOpen_iff M (w ∘ σ1)).mp h1).2
    have hsm2 : StrictMono (w ∘ σ2) := ((mem_stdOpen_iff M (w ∘ σ2)).mp h2).2
    apply hne
    have hf : StrictMono (σ1.symm ∘ σ2) := by
      intro i j hij
      have hlt : (w ∘ σ2) i < (w ∘ σ2) j := hsm2 hij
      have hlt' : (w ∘ σ1) ((σ1.symm ∘ σ2) i) < (w ∘ σ1) ((σ1.symm ∘ σ2) j) := by
        simpa using hlt
      exact hsm1.lt_iff_lt.mp hlt'
    have hg : StrictMono (σ2.symm ∘ σ1) := by
      intro i j hij
      have hlt : (w ∘ σ1) i < (w ∘ σ1) j := hsm1 hij
      have hlt' : (w ∘ σ2) ((σ2.symm ∘ σ1) i) < (w ∘ σ2) ((σ2.symm ∘ σ1) j) := by
        simpa using hlt
      exact hsm2.lt_iff_lt.mp hlt'
    refine Equiv.ext (fun i => ?_)
    have hle1 : i ≤ (σ1.symm ∘ σ2) i := hf.id_le i
    have hle2 : (σ1.symm ∘ σ2) i ≤ i := by
      have := hg.id_le ((σ1.symm ∘ σ2) i)
      simpa using this
    have heq : (σ1.symm ∘ σ2) i = i := le_antisymm hle2 hle1
    have h1' := congrArg σ1 heq
    simpa using h1'.symm
  have hcover : goodConfig M ⊆ ⋃ σ : Equiv.Perm (Fin M), P σ := by
    intro w hw
    let σ : Equiv.Perm (Fin M) := Tuple.sort w
    refine Set.mem_iUnion.mpr ⟨σ, ?_⟩
    change w ∘ σ ∈ stdOpen M
    rw [mem_stdOpen_iff]
    refine ⟨fun k => hw.1 (σ k), ?_⟩
    exact (Tuple.monotone_sort w).strictMono_of_injective (hw.2.comp σ.injective)
  have hunion_eq : unitMeasure M (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), P σ) = 1 := by
    have hle1 : unitMeasure M (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), P σ) ≤ 1 := by
      rw [← measure_univ (μ := unitMeasure M)]
      exact measure_mono (Set.subset_univ _)
    have hge1 : 1 ≤ unitMeasure M (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), P σ) := by
      have hsub : Set.univ ⊆ (goodConfig M)ᶜ ∪ ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), P σ := by
        intro w _
        by_cases hg : w ∈ goodConfig M
        · right
          obtain ⟨σ, hσ⟩ := Set.mem_iUnion.mp (hcover hg)
          exact Set.mem_biUnion (Finset.mem_univ σ) hσ
        · exact Or.inl hg
      have h1 := measure_mono (μ := unitMeasure M) hsub
      rw [measure_univ] at h1
      have h2 := le_trans h1 (measure_union_le _ _)
      rwa [unitMeasure_compl_goodConfig, zero_add] at h2
    exact le_antisymm hle1 hge1
  rw [measure_biUnion_finset hP_disj (fun σ _ => hP_meas σ)] at hunion_eq
  have hterm : ∀ σ : Equiv.Perm (Fin M), unitMeasure M (P σ) = volume (stdOpen M) := by
    intro σ
    have hstd_meas : MeasurableSet (stdOpen M) := measurableSet_gapSimplex M _
    change unitMeasure M ((fun (w : Fin M → ℝ) => w ∘ σ) ⁻¹' stdOpen M) = volume (stdOpen M)
    rw [(measurePreserving_permMap σ).measure_preimage hstd_meas.nullMeasurableSet,
      unitMeasure_eq_volume_of_subset hstd_meas (stdOpen_subset_Ico M)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hunion_eq
  have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  have hmul : (ENNReal.ofReal (M.factorial : ℝ)) * volume (stdOpen M) = 1 := by
    simpa [ENNReal.ofReal_natCast] using hunion_eq
  have hmul2 := congrArg ((ENNReal.ofReal (M.factorial : ℝ))⁻¹ * ·) hmul
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hfac_pos).ne' ENNReal.ofReal_ne_top,
    one_mul, mul_one] at hmul2
  rw [hmul2, ENNReal.ofReal_inv_of_pos hfac_pos]

lemma volume_affine_image {M : ℕ} (b : Fin M → ℝ) {c : ℝ} (hc : 0 < c)
    {E : Set (Fin M → ℝ)} (hE : MeasurableSet E) :
    volume ((fun (w : Fin M → ℝ) (k : Fin M) => b k + c * w k) '' E) =
    ENNReal.ofReal (c ^ M) * volume E := by
  let fwd : (Fin M → ℝ) → (Fin M → ℝ) := fun w k => b k + c * w k
  let inv : (Fin M → ℝ) → (Fin M → ℝ) := fun y k => (y k - b k) / c
  have hinv_meas : Measurable inv :=
    measurable_pi_lambda (fun (y : Fin M → ℝ) (k : Fin M) => (y k - b k) / c)
      (fun k => ((measurable_pi_apply k : Measurable (fun y : Fin M → ℝ => y k)).sub_const (b k)).div_const c)
  have himg : fwd '' E = inv ⁻¹' E := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : inv (fwd w) = w := by
        ext k; simp [inv, fwd, mul_div_cancel_left₀ _ hc.ne']
      rwa [h1]
    · intro hy
      refine ⟨inv y, hy, ?_⟩
      ext k; simp [fwd, inv, mul_div_cancel₀ _ hc.ne']
  rw [himg]
  have hcM_pos : 0 < c ^ M := pow_pos hc M
  have hcM_ne0 : ENNReal.ofReal (c ^ M) ≠ 0 := (ENNReal.ofReal_pos.mpr hcM_pos).ne'
  have hvol_eq : (volume : Measure (Fin M → ℝ)) =
      (ENNReal.ofReal (c ^ M))⁻¹ • Measure.map inv (volume : Measure (Fin M → ℝ)) := by
    change Measure.pi (fun _ : Fin M => (volume : Measure ℝ)) = _
    refine Measure.pi_eq (fun s hs => ?_)
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hinv_meas (MeasurableSet.univ_pi hs)]
    have hpre : inv ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun k : Fin M => (fun z : ℝ => (z - b k) / c) ⁻¹' s k) := by
      ext y; simp [inv]
    rw [hpre, volume_pi_pi]
    have hterm : ∀ k : Fin M,
        volume ((fun z : ℝ => (z - b k) / c) ⁻¹' s k) = ENNReal.ofReal c * volume (s k) := by
      intro k
      have h1d : (fun z : ℝ => (z - b k) / c) ⁻¹' s k =
          (fun z : ℝ => z + (-b k)) ⁻¹' ((fun z : ℝ => c⁻¹ * z) ⁻¹' s k) := by
        ext z; simp [div_eq_inv_mul, sub_eq_add_neg]
      rw [h1d, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hc.ne'),
        inv_inv, abs_of_pos hc]
    simp only [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← ENNReal.ofReal_pow hc.le, ← mul_assoc,
      ENNReal.inv_mul_cancel hcM_ne0 ENNReal.ofReal_ne_top, one_mul]
  have hE_eq := congrArg (fun (μ : Measure (Fin M → ℝ)) => μ E) hvol_eq
  simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply hinv_meas hE] at hE_eq
  have hmul := congrArg (ENNReal.ofReal (c ^ M) * ·) hE_eq
  rw [← mul_assoc, ENNReal.mul_inv_cancel hcM_ne0 ENNReal.ofReal_ne_top, one_mul] at hmul
  exact hmul.symm

lemma volume_gapSimplex {M : ℕ} (hM : 1 ≤ M) (a : Fin (M + 1) → ℝ) :
    volume (gapSimplex M a) =
    ENNReal.ofReal ((max (0 : ℝ) (1 - ∑ j : Fin (M + 1), a j)) ^ M / (M.factorial : ℝ)) := by
  let S : ℝ := ∑ j : Fin (M + 1), a j
  by_cases hS : 1 ≤ S
  · have hempty : gapSimplex M a = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      have hlt : S < ∑ j : Fin (M + 1), gap M w j :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hw j)
      rw [sum_gap_eq_one] at hlt
      linarith
    have hmax : max (0 : ℝ) (1 - S) = 0 := max_eq_left (by linarith)
    rw [hempty, measure_empty, hmax, zero_pow (by omega : M ≠ 0), zero_div, ENNReal.ofReal_zero]
  · push Not at hS
    let c : ℝ := 1 - S
    have hc : 0 < c := by linarith
    let cumA : ℕ → ℝ := fun r =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => j.val < r), a j
    let b : Fin M → ℝ := fun k => cumA (k.val + 1)
    let T : (Fin M → ℝ) → (Fin M → ℝ) := fun w k => b k + c * w k
    have hext_T : ∀ (w : Fin M → ℝ) (r : ℕ), r ≤ M + 1 →
        extPt M (T w) r = cumA r + c * extPt M w r := by
      intro w r hr
      by_cases hr0 : r = 0
      · subst hr0
        simp [extPt, cumA]
      · by_cases hrM : r - 1 < M
        · have hsub : (r - 1) + 1 = r := by omega
          simp [extPt, hr0, hrM, T, b, hsub]
        · have hr_eq : r = M + 1 := by omega
          subst hr_eq
          have hall : Finset.univ.filter (fun j : Fin (M + 1) => j.val < M + 1) = Finset.univ := by
            ext j; simp [Nat.lt_succ_iff.mp j.isLt]
          simp only [extPt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, lt_irrefl,
            ↓reduceDIte, cumA, hall]
          change (1 : ℝ) = S + (1 - S) * 1
          ring
    have hgap_T : ∀ (w : Fin M → ℝ) (j : Fin (M + 1)),
        gap M (T w) j = a j + c * gap M w j := by
      intro w j
      unfold gap
      rw [hext_T w (j.val + 1) (by omega), hext_T w j.val (by omega)]
      have hdiff : cumA (j.val + 1) - cumA j.val = a j := by
        have hfilt : Finset.univ.filter (fun i : Fin (M + 1) => i.val < j.val + 1) =
            insert j (Finset.univ.filter (fun i : Fin (M + 1) => i.val < j.val)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        have hnotmem : j ∉ Finset.univ.filter (fun i : Fin (M + 1) => i.val < j.val) := by
          simp
        simp only [cumA, hfilt, Finset.sum_insert hnotmem]
        ring
      linarith
    have himg : T '' stdOpen M = gapSimplex M a := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩ j
        rw [hgap_T w j]
        have h0 : 0 < gap M w j := hw j
        nlinarith
      · intro hy
        let w : Fin M → ℝ := fun k => (y k - b k) / c
        have hTw : T w = y := by
          ext k; simp [T, w, mul_div_cancel₀ _ hc.ne']
        refine ⟨w, ?_, hTw⟩
        intro j
        have h1 : a j < gap M (T w) j := by rw [hTw]; exact hy j
        rw [hgap_T w j] at h1
        nlinarith
    rw [← himg]
    have hstd_meas : MeasurableSet (stdOpen M) := measurableSet_gapSimplex M _
    change volume ((fun (w : Fin M → ℝ) (k : Fin M) => b k + c * w k) '' stdOpen M) = _
    rw [volume_affine_image b hc hstd_meas, volume_stdOpen]
    have hmax : max (0 : ℝ) (1 - S) = c := max_eq_right hc.le
    rw [hmax, ← ENNReal.ofReal_mul (pow_nonneg hc.le M), div_eq_mul_inv]

lemma volume_gap_eq_zero {M : ℕ} (hM : 1 ≤ M) (j : Fin (M + 1)) (r : ℝ) :
    unitMeasure M {w : Fin M → ℝ | gap M w j = r} = 0 := by
  have : IsProbabilityMeasure unitMeasure1 := isProbabilityMeasure_unitMeasure1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  by_cases hj0 : j.val = 0
  · have heq : {w : Fin (m + 1) → ℝ | gap (m + 1) w j = r} =
        Set.univ.pi (fun k : Fin (m + 1) => if k = 0 then {r} else Set.univ) := by
      ext w
      simp [gap, extPt, hj0]
    rw [heq, unitMeasure, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) ?_
    simp [unitMeasure1]
  · by_cases hjM : j.val < m + 1
    · let idx1 : Fin (m + 1) := ⟨j.val, hjM⟩
      let idx0 : Fin (m + 1) := ⟨j.val - 1, by omega⟩
      have hne : idx0 ≠ idx1 := by
        intro h; have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
      have hmeas : MeasurableSet {w : Fin (m + 1) → ℝ | gap (m + 1) w j = r} :=
        measurableSet_eq_fun (measurable_gap (m + 1) j) measurable_const
      rw [unitMeasure_succ_eq_lintegral idx0 hmeas]
      obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne.symm
      have hzero : ∀ x : ℝ,
          unitMeasure m {v : Fin m → ℝ |
            gap (m + 1) (Fin.insertNth (α := fun _ => ℝ) idx0 x v) j = r} = 0 := by
        intro x
        have heq : {v : Fin m → ℝ |
            gap (m + 1) (Fin.insertNth (α := fun _ => ℝ) idx0 x v) j = r} =
            Set.univ.pi (fun k : Fin m => if k = j' then {x + r} else Set.univ) := by
          ext v
          have hgj : gap (m + 1) (Fin.insertNth (α := fun _ => ℝ) idx0 x v) j =
              v j' - x := by
            have h1 : extPt (m + 1) (Fin.insertNth (α := fun _ => ℝ) idx0 x v) (j.val + 1) = v j' := by
              simp only [extPt, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hjM, ↓reduceDIte]
              change Fin.insertNth (α := fun _ => ℝ) idx0 x v idx1 = v j'
              rw [← hj', Fin.insertNth_apply_succAbove]
            have h2 : extPt (m + 1) (Fin.insertNth (α := fun _ => ℝ) idx0 x v) j.val = x := by
              have hlt : j.val - 1 < m + 1 := by omega
              simp only [extPt, hj0, ↓reduceIte, hlt, ↓reduceDIte]
              exact Fin.insertNth_apply_same (α := fun _ => ℝ) idx0 x v
            rw [gap, h1, h2]
          simp only [Set.mem_univ_pi]
          change gap (m + 1) (Fin.insertNth (α := fun _ => ℝ) idx0 x v) j = r ↔ _
          rw [hgj]
          constructor
          · intro h k
            by_cases hk : k = j'
            · subst hk; simp; linarith
            · simp [hk]
          · intro h
            have h' := h j'
            simp at h'
            linarith
        rw [heq, unitMeasure, Measure.pi_pi]
        refine Finset.prod_eq_zero (Finset.mem_univ j') ?_
        simp [unitMeasure1]
      simp [hzero]
    · let idxLast : Fin (m + 1) := ⟨m, by omega⟩
      have hj_eq : j.val = m + 1 := by omega
      have heq : {w : Fin (m + 1) → ℝ | gap (m + 1) w j = r} =
          Set.univ.pi (fun k : Fin (m + 1) => if k = idxLast then {1 - r} else Set.univ) := by
        ext w
        have hgj : gap (m + 1) w j = 1 - w idxLast := by
          simp [gap, extPt, hj_eq, idxLast]
        simp only [Set.mem_univ_pi]
        change gap (m + 1) w j = r ↔ _
        rw [hgj]
        constructor
        · intro h k
          by_cases hk : k = idxLast
          · subst hk; simp; linarith
          · simp [hk]
        · intro h
          have h' := h idxLast
          simp at h'
          linarith
      rw [heq, unitMeasure, Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ idxLast) ?_
      simp [unitMeasure1]

lemma unitMeasure_gapSimplexClosed {M : ℕ} (hM : 1 ≤ M) (a : Fin (M + 1) → ℝ) (ha : ∀ j, 0 ≤ a j) :
    unitMeasure M (gapSimplexClosed M a) =
    ENNReal.ofReal ((max (0 : ℝ) (1 - ∑ j : Fin (M + 1), a j)) ^ M / (M.factorial : ℝ)) := by
  have hsub1 : gapSimplex M a ⊆ gapSimplexClosed M a := fun w hw j => (hw j).le
  have hsub2 : gapSimplexClosed M a ⊆
      gapSimplex M a ∪ ⋃ j : Fin (M + 1), {w : Fin M → ℝ | gap M w j = a j} := by
    intro w hw
    by_cases hall : ∀ j : Fin (M + 1), a j < gap M w j
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      exact Set.mem_iUnion.mpr ⟨j, le_antisymm hj (hw j)⟩
  have hbd : unitMeasure M (⋃ j : Fin (M + 1), {w : Fin M → ℝ | gap M w j = a j}) = 0 :=
    measure_iUnion_null (fun j => volume_gap_eq_zero hM j (a j))
  have heq : unitMeasure M (gapSimplexClosed M a) = unitMeasure M (gapSimplex M a) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    have h1 := le_trans (measure_mono (μ := unitMeasure M) hsub2) (measure_union_le _ _)
    rwa [hbd, add_zero] at h1
  rw [heq, unitMeasure_eq_volume_of_subset (measurableSet_gapSimplex M a)
    ((gapSimplex_subset_stdOpen ha).trans (stdOpen_subset_Ico M))]
  exact volume_gapSimplex hM a

/-! ### Part 3: Stevens Formula for `m = 2` -/

lemma not_mem_overlap2_iff_gaps {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p)
    {w : Fin M → ℝ} (hw : w ∈ stdOpen M) :
    Fin.cons (0 : ℝ) w ∉ unitOverlapEvent (M + 1) 2 p ↔
    ∀ k : Fin (M + 1), p ≤ gap M w k := by
  classical
  let u : Fin (M + 1) → ℝ := Fin.cons 0 w
  have hIoo := ((mem_stdOpen_iff M w).mp hw).1
  have hsm := ((mem_stdOpen_iff M w).mp hw).2
  have hu_lt : ∀ i j : Fin (M + 1), i < j → u i < u j := by
    intro i j hij
    refine Fin.cases ?_ ?_ i hij
    · refine Fin.cases ?_ ?_ j
      · intro h; exact absurd h (lt_irrefl _)
      · intro k _; simp [u, (hIoo k).1]
    · intro k1
      refine Fin.cases ?_ ?_ j
      · intro h; exact absurd h (Fin.not_lt_zero _)
      · intro k2 h; simp only [u, Fin.cons_succ]
        exact hsm (Fin.succ_lt_succ_iff.mp h)
  have hu_bounds : ∀ i : Fin (M + 1), 0 ≤ u i ∧ u i < 1 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [u]
    · intro k; exact ⟨(hIoo k).1.le, (hIoo k).2⟩
  have hov_iff : u ∉ unitOverlapEvent (M + 1) 2 p ↔
      ∀ i j : Fin (M + 1), j ≠ i → p ≤ Int.fract (u i - u j) := by
    rw [mem_unitOverlapEvent_iff_exists_endpoint (by omega)]
    push Not
    constructor
    · intro h i j hji
      by_contra hlt
      push Not at hlt
      have hpair : ({i, j} : Finset (Fin (M + 1))) ⊆
          Finset.univ.filter (fun k : Fin (M + 1) => Int.fract (u i - u k) < p) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hk with rfl | rfl
        · simp [hp0]
        · exact hlt
      have hcard : 2 ≤ activeCount (M + 1) p u (u i) := by
        have h2 : ({i, j} : Finset (Fin (M + 1))).card = 2 := Finset.card_pair hji.symm
        have := Finset.card_le_card hpair
        rw [h2] at this
        exact this
      exact absurd hcard (not_le.mpr (h i))
    · intro h i
      have hsub : Finset.univ.filter (fun k : Fin (M + 1) => Int.fract (u i - u k) < p) ⊆ {i} := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_singleton]
        by_contra hki
        linarith [h i k hki]
      have hle : activeCount (M + 1) p u (u i) ≤ 1 := by
        unfold activeCount
        simpa using Finset.card_le_card hsub
      omega
  rw [hov_iff]
  constructor
  · intro h k
    by_cases hkM : k.val < M
    · let i : Fin (M + 1) := ⟨k.val + 1, by omega⟩
      let j : Fin (M + 1) := ⟨k.val, by omega⟩
      have hji : j ≠ i := by intro heq; have := congrArg Fin.val heq; dsimp [i, j] at this; omega
      have hfr : Int.fract (u i - u j) = gap M w k := by
        have hdiff : u i - u j = gap M w k := by
          simp [u, gap, extPt_eq_cons, i, j]
        rw [hdiff]
        have hg0 : 0 < gap M w k := hw k
        have hlt1 : gap M w k < 1 := by
          have := (hu_bounds i).2
          have := (hu_bounds j).1
          linarith
        exact Int.fract_eq_self.mpr ⟨hg0.le, hlt1⟩
      rw [← hfr]
      exact h i j hji
    · have hk_eq : k.val = M := by omega
      let j : Fin (M + 1) := ⟨M, by omega⟩
      have hji : j ≠ 0 := by intro heq; have := congrArg Fin.val heq; dsimp [j] at this; omega
      have hfr : Int.fract (u 0 - u j) = gap M w k := by
        have hu0 : u 0 = 0 := rfl
        have huj : u j = w ⟨M - 1, by omega⟩ := by
          have := extPt_eq_cons M w j
          simp [u, extPt, j, show M ≠ 0 by omega, show 0 < M by omega] at this ⊢
          exact this
        have hg : gap M w k = 1 - u j := by
          simp [gap, extPt, hk_eq, huj, show M ≠ 0 by omega, show 0 < M by omega]
        rw [hu0, hg, fract_zero_sub_of_Ioo (by rw [huj]; exact (hIoo _).1) (by rw [huj]; exact (hIoo _).2)]
      rw [← hfr]
      exact h 0 j hji
  · intro h k_i k_j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- k_j < k_i: u k_i - u k_j in (0, 1)
      have h1 : 0 < u k_i - u k_j := sub_pos.mpr (hu_lt k_j k_i hlt)
      have h2 : u k_i - u k_j < 1 := by linarith [(hu_bounds k_i).2, (hu_bounds k_j).1]
      rw [Int.fract_eq_self.mpr ⟨h1.le, h2⟩]
      let k_next : Fin (M + 1) := ⟨k_j.val + 1, by omega⟩
      have hle : k_next ≤ k_i := Fin.le_def.mpr (by dsimp [k_next]; exact Nat.succ_le_of_lt hlt)
      have hule : u k_next ≤ u k_i := by
        rcases eq_or_lt_of_le hle with heq | hlt2
        · rw [heq]
        · exact (hu_lt k_next k_i hlt2).le
      have hgap_eq : gap M w k_j = u k_next - u k_j := by
        simp [u, gap, extPt_eq_cons, k_next]
      linarith [h k_j]
    · -- k_i < k_j: u k_i - u k_j in (-1, 0)
      have h1 : u k_i - u k_j < 0 := sub_neg.mpr (hu_lt k_i k_j hgt)
      have h2 : -1 < u k_i - u k_j := by linarith [(hu_bounds k_i).1, (hu_bounds k_j).2]
      have hrew : u k_i - u k_j = (1 + u k_i - u k_j) + ((-1 : ℤ) : ℝ) := by push_cast; ring
      rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      let kM : Fin (M + 1) := ⟨M, by omega⟩
      have hleM : k_j ≤ kM := Fin.le_def.mpr (Nat.lt_succ_iff.mp k_j.isLt)
      have hule : u k_j ≤ u kM := by
        rcases eq_or_lt_of_le hleM with heq | hlt2
        · rw [heq]
        · exact (hu_lt k_j kM hlt2).le
      have hgapM : gap M w kM = 1 - u kM := by
        have h1' : extPt M w (M + 1) = 1 := by simp [extPt]
        have h2' : extPt M w M = u kM := (extPt_eq_cons M w kM).symm
        simp [gap, kM, h1', h2']
      linarith [h kM, (hu_bounds k_i).1]

lemma unitOverlapProb_two {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp0 : 0 < p) :
    unitOverlapProb (M + 1) 2 p =
    1 - (max (0 : ℝ) (1 - ((M + 1 : ℕ) : ℝ) * p)) ^ M := by
  have : IsProbabilityMeasure (unitMeasure (M + 1)) := isProbabilityMeasure_unitMeasure (M + 1)
  have : IsProbabilityMeasure (unitMeasure M) := isProbabilityMeasure_unitMeasure M
  unfold unitOverlapProb
  rw [unitMeasure_overlap_eq_fixed_zero (by omega)]
  let E0 : Set (Fin M → ℝ) := {w | Fin.cons (0 : ℝ) w ∈ unitOverlapEvent (M + 1) 2 p}
  have hmc : Measurable (fun w : Fin M → ℝ => (Fin.cons (0 : ℝ) w : Fin (M + 1) → ℝ)) := by
    refine measurable_pi_lambda _ (fun i => ?_)
    refine Fin.cases measurable_const (fun k => measurable_pi_apply k) i
  have hE0_meas : MeasurableSet E0 := (measurableSet_unitOverlapEvent (by omega)).preimage hmc
  have hcompl_eq : (unitMeasure M E0).toReal = 1 - (unitMeasure M E0ᶜ).toReal := by
    have h1 := prob_compl_eq_one_sub (μ := unitMeasure M) hE0_meas
    have h2 : unitMeasure M E0 + unitMeasure M E0ᶜ = 1 := by
      rw [h1, add_tsub_cancel_of_le (prob_le_one)]
    have h3 := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h3
    linarith
  rw [hcompl_eq]
  congr 1
  -- Compute unitMeasure M E0ᶜ by decomposing into M! permutation simplices
  let Q : Equiv.Perm (Fin M) → Set (Fin M → ℝ) :=
    fun σ => (fun (w : Fin M → ℝ) => w ∘ σ) ⁻¹' gapSimplexClosed M (fun _ => p)
  have hQ_meas : ∀ σ, MeasurableSet (Q σ) := fun σ =>
    (measurableSet_gapSimplexClosed M _).preimage (measurePreserving_permMap σ).measurable
  have hQ_sub_std : ∀ σ, Q σ ⊆ (fun (w : Fin M → ℝ) => w ∘ σ) ⁻¹' stdOpen M := by
    intro σ w hw j
    exact lt_of_lt_of_le hp0 (hw j)
  have hQ_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin M))) :
      Set (Equiv.Perm (Fin M))) Q := by
    intro σ1 _ σ2 _ hne
    change Disjoint (Q σ1) (Q σ2)
    rw [Set.disjoint_left]
    intro w h1 h2
    have hs1 : w ∘ σ1 ∈ stdOpen M := hQ_sub_std σ1 h1
    have hs2 : w ∘ σ2 ∈ stdOpen M := hQ_sub_std σ2 h2
    have hsm1 : StrictMono (w ∘ σ1) := ((mem_stdOpen_iff M _).mp hs1).2
    have hsm2 : StrictMono (w ∘ σ2) := ((mem_stdOpen_iff M _).mp hs2).2
    apply hne
    have hf : StrictMono (σ1.symm ∘ σ2) := fun i j hij =>
      hsm1.lt_iff_lt.mp (by simpa using hsm2 hij)
    have hg : StrictMono (σ2.symm ∘ σ1) := fun i j hij =>
      hsm2.lt_iff_lt.mp (by simpa using hsm1 hij)
    refine Equiv.ext (fun i => ?_)
    have heq : (σ1.symm ∘ σ2) i = i :=
      le_antisymm (by simpa using hg.id_le ((σ1.symm ∘ σ2) i)) (hf.id_le i)
    have h1' := congrArg σ1 heq
    simpa using h1'.symm
  have hE0c_perm : ∀ (σ : Equiv.Perm (Fin M)) (w : Fin M → ℝ),
      w ∈ E0ᶜ ↔ w ∘ σ ∈ E0ᶜ := by
    intro σ w
    simp only [E0, Set.mem_compl_iff, unitOverlapEvent]
    constructor <;> intro h ⟨τ, hτ⟩ <;> apply h <;> refine ⟨τ, ?_⟩
    · rwa [← activeCount_cons_perm p τ w σ]
    · rwa [activeCount_cons_perm p τ w σ]
  have hsub1 : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), Q σ) ⊆ E0ᶜ := by
    intro w hw
    obtain ⟨σ, _, hσ⟩ := Set.mem_iUnion₂.mp hw
    rw [hE0c_perm σ w]
    exact (not_mem_overlap2_iff_gaps hM hp0 (hQ_sub_std σ hσ)).mpr hσ
  have hsub2 : E0ᶜ ⊆ (goodConfig M)ᶜ ∪ ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), Q σ := by
    intro w hw
    by_cases hg : w ∈ goodConfig M
    · right
      let σ : Equiv.Perm (Fin M) := Tuple.sort w
      have hstd : w ∘ σ ∈ stdOpen M := by
        rw [mem_stdOpen_iff]
        exact ⟨fun k => hg.1 (σ k),
          (Tuple.monotone_sort w).strictMono_of_injective (hg.2.comp σ.injective)⟩
      have hw' : w ∘ σ ∈ E0ᶜ := (hE0c_perm σ w).mp hw
      have hgap : w ∘ σ ∈ gapSimplexClosed M (fun _ => p) :=
        (not_mem_overlap2_iff_gaps hM hp0 hstd).mp hw'
      exact Set.mem_biUnion (Finset.mem_univ σ) hgap
    · exact Or.inl hg
  have hmeas_eq : unitMeasure M E0ᶜ =
      unitMeasure M (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), Q σ) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    have h1 := le_trans (measure_mono (μ := unitMeasure M) hsub2) (measure_union_le _ _)
    rwa [unitMeasure_compl_goodConfig, zero_add] at h1
  rw [hmeas_eq, measure_biUnion_finset hQ_disj (fun σ _ => hQ_meas σ)]
  have hterm : ∀ σ : Equiv.Perm (Fin M), unitMeasure M (Q σ) =
      ENNReal.ofReal ((max (0 : ℝ) (1 - ((M + 1 : ℕ) : ℝ) * p)) ^ M / (M.factorial : ℝ)) := by
    intro σ
    rw [(measurePreserving_permMap σ).measure_preimage
      (measurableSet_gapSimplexClosed M _).nullMeasurableSet,
      unitMeasure_gapSimplexClosed hM (fun _ => p) (fun _ => hp0.le)]
    simp [Finset.sum_const]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    mul_div_cancel₀ _ hfac_ne,
    ENNReal.toReal_ofReal (pow_nonneg (le_max_left _ _) M)]

/-! ### Part 4: Finite Inclusion-Exclusion and Stevens Formula for `m = N` -/

lemma measure_iUnion_inclusion_exclusion {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    (μ : Measure α) [IsFiniteMeasure μ] (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i)) :
    (μ (⋃ i : ι, A i)).toReal =
    ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅,
      (-1 : ℝ) ^ (T.card - 1) * (μ (⋂ i ∈ T, A i)).toReal := by
  classical
  let f : ι → α → ℝ := fun i => Set.indicator (A i) (fun _ => (1 : ℝ))
  have hpt : ∀ x : α,
      Set.indicator (⋃ i : ι, A i) (fun _ => (1 : ℝ)) x =
      ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅,
        (-1 : ℝ) ^ (T.card - 1) * Set.indicator (⋂ i ∈ T, A i) (fun _ => (1 : ℝ)) x := by
    intro x
    have h1 : Set.indicator (⋃ i : ι, A i) (fun _ => (1 : ℝ)) x =
        1 - ∏ i : ι, ((- f i x) + 1) := by
      by_cases hx : x ∈ ⋃ i : ι, A i
      · obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp hx
        have hzero : (∏ i : ι, ((- f i x) + 1)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [f, hi0])
        simp [hx, hzero]
      · have hall : ∀ i : ι, x ∉ A i := fun i h => hx (Set.mem_iUnion.mpr ⟨i, h⟩)
        have hone : (∏ i : ι, ((- f i x) + 1)) = 1 :=
          Finset.prod_eq_one (fun i _ => by simp [f, hall i])
        simp [hx, hone]
    rw [h1, Finset.prod_add]
    have hsplit : (∑ T ∈ (Finset.univ : Finset ι).powerset,
          (∏ i ∈ T, (- f i x)) * (∏ _i ∈ Finset.univ \ T, (1 : ℝ))) =
        1 + ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅, ∏ i ∈ T, (- f i x) := by
      simp only [Finset.prod_const_one, mul_one]
      have hmem : (∅ : Finset ι) ∈ (Finset.univ : Finset ι).powerset := Finset.empty_mem_powerset _
      rw [← Finset.add_sum_erase _ _ hmem]
      simp
    rw [hsplit]
    have hsub : 1 - (1 + ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅, ∏ i ∈ T, (- f i x)) =
        ∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅, - (∏ i ∈ T, (- f i x)) := by
      rw [sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
    rw [hsub]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hTne : T ≠ ∅ := (Finset.mem_erase.mp hT).1
    have hTpos : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
    rw [Finset.prod_neg]
    have hsign : - ((-1 : ℝ) ^ T.card * ∏ i ∈ T, f i x) =
        (-1 : ℝ) ^ (T.card - 1) * ∏ i ∈ T, f i x := by
      have hk : T.card = (T.card - 1) + 1 := (Nat.sub_add_cancel hTpos).symm
      conv_lhs => rw [hk, pow_succ]
      ring
    rw [hsign]
    congr 1
    by_cases hx : x ∈ ⋂ i ∈ T, A i
    · have hall : ∀ i ∈ T, x ∈ A i := Set.mem_iInter₂.mp hx
      rw [Set.indicator_of_mem hx]
      exact Finset.prod_eq_one (fun i hi => by simp [f, hall i hi])
    · have hex : ∃ i ∈ T, x ∉ A i := by
        by_contra hall; push Not at hall
        exact hx (Set.mem_biInter (fun i hi => hall i hi))
      obtain ⟨i0, hi0T, hi0x⟩ := hex
      rw [Set.indicator_of_notMem hx]
      exact Finset.prod_eq_zero hi0T (by simp [f, hi0x])
  have hmeas_union : MeasurableSet (⋃ i : ι, A i) := MeasurableSet.iUnion hA
  have hmeas_inter : ∀ T : Finset ι, MeasurableSet (⋂ i ∈ T, A i) := fun T =>
    MeasurableSet.biInter (Finset.countable_toSet T) (fun i _ => hA i)
  have hint : ∀ T ∈ (Finset.univ : Finset ι).powerset.erase ∅,
      Integrable (fun x => (-1 : ℝ) ^ (T.card - 1) *
        Set.indicator (⋂ i ∈ T, A i) (fun _ => (1 : ℝ)) x) μ := fun T _ =>
    ((integrable_const (1 : ℝ)).indicator (hmeas_inter T)).const_mul _
  have hlhs : (μ (⋃ i : ι, A i)).toReal =
      ∫ x, Set.indicator (⋃ i : ι, A i) (fun _ => (1 : ℝ)) x ∂μ := by
    simp [integral_indicator_const _ hmeas_union, Measure.real_def]
  rw [hlhs]
  have hcongr : (∫ x, Set.indicator (⋃ i : ι, A i) (fun _ => (1 : ℝ)) x ∂μ) =
      ∫ x, (∑ T ∈ (Finset.univ : Finset ι).powerset.erase ∅,
        (-1 : ℝ) ^ (T.card - 1) * Set.indicator (⋂ i ∈ T, A i) (fun _ => (1 : ℝ)) x) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [hcongr, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [integral_const_mul, integral_indicator_const _ (hmeas_inter T)]
  simp [Measure.real_def]

lemma mem_overlapN_iff_exists_gap {M : ℕ} (hM : 1 ≤ M) {p : ℝ}
    {w : Fin M → ℝ} (hw : w ∈ stdOpen M) :
    Fin.cons (0 : ℝ) w ∈ unitOverlapEvent (M + 1) (M + 1) p ↔
    ∃ i : Fin (M + 1), 1 - p < gap M w i := by
  classical
  let u : Fin (M + 1) → ℝ := Fin.cons 0 w
  have hIoo := ((mem_stdOpen_iff M w).mp hw).1
  have hsm := ((mem_stdOpen_iff M w).mp hw).2
  have hu_lt : ∀ i j : Fin (M + 1), i < j → u i < u j := by
    intro i j hij
    refine Fin.cases ?_ ?_ i hij
    · refine Fin.cases ?_ ?_ j
      · intro h; exact absurd h (lt_irrefl _)
      · intro k _; simp [u, (hIoo k).1]
    · intro k1
      refine Fin.cases ?_ ?_ j
      · intro h; exact absurd h (Fin.not_lt_zero _)
      · intro k2 h; simp only [u, Fin.cons_succ]
        exact hsm (Fin.succ_lt_succ_iff.mp h)
  have hu_bounds : ∀ i : Fin (M + 1), 0 ≤ u i ∧ u i < 1 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp [u]
    · intro k; exact ⟨(hIoo k).1.le, (hIoo k).2⟩
  change u ∈ unitOverlapEvent (M + 1) (M + 1) p ↔ _
  rw [mem_unitOverlapEvent_iff_exists_endpoint (by omega)]
  have hall_iff : ∀ i : Fin (M + 1),
      M + 1 ≤ activeCount (M + 1) p u (u i) ↔ ∀ j : Fin (M + 1), Int.fract (u i - u j) < p := by
    intro i
    constructor
    · intro h j
      have heq : Finset.univ.filter (fun k : Fin (M + 1) => Int.fract (u i - u k) < p) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa [activeCount] using h)
      have hmem : j ∈ Finset.univ.filter (fun k : Fin (M + 1) => Int.fract (u i - u k) < p) := by
        rw [heq]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hmem).2
    · intro h
      have heq : Finset.univ.filter (fun k : Fin (M + 1) => Int.fract (u i - u k) < p) = Finset.univ := by
        ext k; simp [h k]
      simp [activeCount, heq]
  simp only [hall_iff]
  refine exists_congr (fun i => ?_)
  by_cases hiM : i.val < M
  · let inext : Fin (M + 1) := ⟨i.val + 1, by omega⟩
    have hgap_i : gap M w i = u inext - u i := by
      simp [u, gap, extPt_eq_cons, inext]
    have hlt_next : i < inext := Fin.lt_def.mpr (by dsimp [inext]; omega)
    have hfr_next : Int.fract (u i - u inext) = 1 - gap M w i := by
      have h1 : u i - u inext < 0 := sub_neg.mpr (hu_lt i inext hlt_next)
      have h2 : -1 < u i - u inext := by linarith [(hu_bounds i).1, (hu_bounds inext).2]
      have hrew : u i - u inext = (1 + u i - u inext) + ((-1 : ℤ) : ℝ) := by push_cast; ring
      rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, hgap_i]
      ring
    constructor
    · intro h
      have := h inext
      rw [hfr_next] at this
      linarith
    · intro h j
      by_cases hji : j ≤ i
      · have hule : u j ≤ u i := by
          rcases eq_or_lt_of_le hji with heq | hlt
          · rw [heq]
          · exact (hu_lt j i hlt).le
        have hfr : Int.fract (u i - u j) = u i - u j :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith [(hu_bounds i).2, (hu_bounds j).1]⟩
        rw [hfr]
        have hu_next_lt1 : u inext < 1 := (hu_bounds inext).2
        linarith [(hu_bounds j).1, hgap_i]
      · have hij : i < j := not_le.mp hji
        have hle_next : inext ≤ j := Fin.le_def.mpr (by dsimp [inext]; exact Nat.succ_le_of_lt hij)
        have hule : u inext ≤ u j := by
          rcases eq_or_lt_of_le hle_next with heq | hlt
          · rw [heq]
          · exact (hu_lt inext j hlt).le
        have h1 : u i - u j < 0 := sub_neg.mpr (hu_lt i j hij)
        have h2 : -1 < u i - u j := by linarith [(hu_bounds i).1, (hu_bounds j).2]
        have hrew : u i - u j = (1 + u i - u j) + ((-1 : ℤ) : ℝ) := by push_cast; ring
        rw [hrew, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        linarith [hgap_i]
  · have hi_eq : i.val = M := by omega
    have hgap_i : gap M w i = 1 - u i := by
      have h1 : extPt M w (M + 1) = 1 := by simp [extPt]
      have h2 : extPt M w M = u i := by
        have hcons := (extPt_eq_cons M w i).symm
        rwa [hi_eq] at hcons
      simp [gap, hi_eq, h1, h2]
    have hfr0 : Int.fract (u i - u 0) = 1 - gap M w i := by
      have hu0 : u 0 = 0 := rfl
      rw [hu0, sub_zero, Int.fract_eq_self.mpr (hu_bounds i), hgap_i]
      ring
    constructor
    · intro h
      have := h 0
      rw [hfr0] at this
      linarith
    · intro h j
      have hle : j ≤ i := by
        rw [Fin.le_def, hi_eq]; exact Nat.lt_succ_iff.mp j.isLt
      have hule : u j ≤ u i := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact (hu_lt j i hlt).le
      have hfr : Int.fract (u i - u j) = u i - u j :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [(hu_bounds i).2, (hu_bounds j).1]⟩
      rw [hfr]
      linarith [(hu_bounds j).1, hgap_i]

lemma unitOverlapProb_all {M : ℕ} (hM : 1 ≤ M) {p : ℝ} (hp1 : p ≤ 1) :
    unitOverlapProb (M + 1) (M + 1) p =
    ∑ k ∈ Finset.Icc 1 (M + 1),
      (-1 : ℝ) ^ (k - 1) * ((M + 1).choose k : ℝ) *
        (max (0 : ℝ) (1 - (k : ℝ) * (1 - p))) ^ M := by
  classical
  have : IsProbabilityMeasure (unitMeasure M) := isProbabilityMeasure_unitMeasure M
  unfold unitOverlapProb
  rw [unitMeasure_overlap_eq_fixed_zero (by omega)]
  let E0 : Set (Fin M → ℝ) := {w | Fin.cons (0 : ℝ) w ∈ unitOverlapEvent (M + 1) (M + 1) p}
  let A : Fin (M + 1) → Set (Fin M → ℝ) := fun i =>
    stdOpen M ∩ {w : Fin M → ℝ | 1 - p < gap M w i}
  let U : Set (Fin M → ℝ) := ⋃ i : Fin (M + 1), A i
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i =>
    (measurableSet_gapSimplex M _).inter (measurableSet_Ioi.preimage (measurable_gap M i))
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hA_meas
  let R : Equiv.Perm (Fin M) → Set (Fin M → ℝ) :=
    fun σ => (fun (w : Fin M → ℝ) => w ∘ σ) ⁻¹' U
  have hR_meas : ∀ σ, MeasurableSet (R σ) := fun σ =>
    hU_meas.preimage (measurePreserving_permMap σ).measurable
  have hR_sub_std : ∀ σ, R σ ⊆ (fun (w : Fin M → ℝ) => w ∘ σ) ⁻¹' stdOpen M := by
    intro σ w hw
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
    exact hi.1
  have hR_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin M))) :
      Set (Equiv.Perm (Fin M))) R := by
    intro σ1 _ σ2 _ hne
    change Disjoint (R σ1) (R σ2)
    rw [Set.disjoint_left]
    intro w h1 h2
    have hsm1 : StrictMono (w ∘ σ1) := ((mem_stdOpen_iff M _).mp (hR_sub_std σ1 h1)).2
    have hsm2 : StrictMono (w ∘ σ2) := ((mem_stdOpen_iff M _).mp (hR_sub_std σ2 h2)).2
    apply hne
    have hf : StrictMono (σ1.symm ∘ σ2) := fun i j hij =>
      hsm1.lt_iff_lt.mp (by simpa using hsm2 hij)
    have hg : StrictMono (σ2.symm ∘ σ1) := fun i j hij =>
      hsm2.lt_iff_lt.mp (by simpa using hsm1 hij)
    refine Equiv.ext (fun i => ?_)
    have heq : (σ1.symm ∘ σ2) i = i :=
      le_antisymm (by simpa using hg.id_le ((σ1.symm ∘ σ2) i)) (hf.id_le i)
    have h1' := congrArg σ1 heq
    simpa using h1'.symm
  have hE0_perm : ∀ (σ : Equiv.Perm (Fin M)) (w : Fin M → ℝ), w ∈ E0 ↔ w ∘ σ ∈ E0 := by
    intro σ w
    simp only [E0, unitOverlapEvent]
    constructor <;> rintro ⟨τ, hτ⟩ <;> refine ⟨τ, ?_⟩
    · rwa [activeCount_cons_perm p τ w σ]
    · rwa [← activeCount_cons_perm p τ w σ]
  have hsub1 : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), R σ) ⊆ E0 := by
    intro w hw
    obtain ⟨σ, _, hσ⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hσ
    rw [hE0_perm σ w]
    exact (mem_overlapN_iff_exists_gap hM hi.1).mpr ⟨i, hi.2⟩
  have hsub2 : E0 ⊆ (goodConfig M)ᶜ ∪ ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), R σ := by
    intro w hw
    by_cases hg : w ∈ goodConfig M
    · right
      let σ : Equiv.Perm (Fin M) := Tuple.sort w
      have hstd : w ∘ σ ∈ stdOpen M := by
        rw [mem_stdOpen_iff]
        exact ⟨fun k => hg.1 (σ k),
          (Tuple.monotone_sort w).strictMono_of_injective (hg.2.comp σ.injective)⟩
      have hw' : w ∘ σ ∈ E0 := (hE0_perm σ w).mp hw
      obtain ⟨i, hi⟩ := (mem_overlapN_iff_exists_gap hM hstd).mp hw'
      exact Set.mem_biUnion (Finset.mem_univ σ) (Set.mem_iUnion.mpr ⟨i, hstd, hi⟩)
    · exact Or.inl hg
  have hmeas_eq : unitMeasure M E0 =
      unitMeasure M (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin M))), R σ) := by
    refine le_antisymm ?_ (measure_mono hsub1)
    have h1 := le_trans (measure_mono (μ := unitMeasure M) hsub2) (measure_union_le _ _)
    rwa [unitMeasure_compl_goodConfig, zero_add] at h1
  change (unitMeasure M E0).toReal = _
  rw [hmeas_eq, measure_biUnion_finset hR_disj (fun σ _ => hR_meas σ)]
  have hterm : ∀ σ : Equiv.Perm (Fin M), unitMeasure M (R σ) = unitMeasure M U := fun σ =>
    (measurePreserving_permMap σ).measure_preimage hU_meas.nullMeasurableSet
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [measure_iUnion_inclusion_exclusion (unitMeasure M) A hA_meas]
  have hinter_val : ∀ T ∈ (Finset.univ : Finset (Fin (M + 1))).powerset.erase ∅,
      (unitMeasure M (⋂ i ∈ T, A i)).toReal =
      (max (0 : ℝ) (1 - (T.card : ℝ) * (1 - p))) ^ M / (M.factorial : ℝ) := by
    intro T hT
    let a : Fin (M + 1) → ℝ := fun j => if j ∈ T then 1 - p else 0
    have ha : ∀ j, 0 ≤ a j := fun j => by
      by_cases hj : j ∈ T
      · simp [a, hj]; linarith
      · simp [a, hj]
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1
    have heq : (⋂ i ∈ T, A i) = gapSimplex M a := by
      ext w
      simp only [Set.mem_iInter, A, Set.mem_inter_iff, gapSimplex]
      constructor
      · intro h j
        by_cases hj : j ∈ T
        · simp only [a, hj, ↓reduceIte]; exact (h j hj).2
        · obtain ⟨i0, hi0⟩ := hTne
          simp only [a, hj, ↓reduceIte]; exact (h i0 hi0).1 j
      · intro h i hi
        refine ⟨fun j => lt_of_le_of_lt (ha j) (h j), ?_⟩
        simpa [a, hi] using h i
    rw [heq, unitMeasure_eq_volume_of_subset (measurableSet_gapSimplex M a)
      ((gapSimplex_subset_stdOpen ha).trans (stdOpen_subset_Ico M)),
      volume_gapSimplex hM a]
    have hsum_a : (∑ j : Fin (M + 1), a j) = (T.card : ℝ) * (1 - p) := by
      simp [a]
      ring
    rw [hsum_a, ENNReal.toReal_ofReal
      (div_nonneg (pow_nonneg (le_max_left _ _) M) (Nat.cast_nonneg _))]
  rw [Finset.sum_congr rfl (fun T hT => by rw [hinter_val T hT]), Finset.mul_sum]
  have hfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hcancel : ∀ T ∈ (Finset.univ : Finset (Fin (M + 1))).powerset.erase ∅,
      (M.factorial : ℝ) *
        ((-1 : ℝ) ^ (T.card - 1) *
          ((max (0 : ℝ) (1 - (T.card : ℝ) * (1 - p))) ^ M / (M.factorial : ℝ))) =
      (-1 : ℝ) ^ (T.card - 1) * (max (0 : ℝ) (1 - (T.card : ℝ) * (1 - p))) ^ M := by
    intro T _
    field_simp [hfac_ne]
  rw [Finset.sum_congr rfl hcancel]
  -- Group sum over nonempty subsets T by cardinality k in Icc 1 (M + 1)
  have hpart : (Finset.univ : Finset (Fin (M + 1))).powerset.erase ∅ =
      (Finset.Icc 1 (M + 1)).biUnion
        (fun k => (Finset.univ : Finset (Fin (M + 1))).powersetCard k) := by
    ext T
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    constructor
    · intro hne
      refine ⟨T.card, ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), ?_⟩,
        trivial, rfl⟩
      exact le_trans (Finset.card_le_univ T) (by simp)
    · rintro ⟨k, ⟨hk1, _⟩, _, hk⟩
      intro hemp
      subst hemp
      simp at hk
      omega
  have hdisj_pc : Set.PairwiseDisjoint (↑(Finset.Icc 1 (M + 1)) : Set ℕ)
      (fun k => (Finset.univ : Finset (Fin (M + 1))).powersetCard k) := by
    intro k1 _ k2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj_pc]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hconst : ∀ T ∈ (Finset.univ : Finset (Fin (M + 1))).powersetCard k,
      (-1 : ℝ) ^ (T.card - 1) * (max (0 : ℝ) (1 - (T.card : ℝ) * (1 - p))) ^ M =
      (-1 : ℝ) ^ (k - 1) * (max (0 : ℝ) (1 - (k : ℝ) * (1 - p))) ^ M := by
    intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Mo81728Proof

/-! ## Section 7: Final Assembly of `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_81728_c2.main := by
  open MeasureTheory OMA.S_mo_81728_c2 Mo81728Proof in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Measurability, probability range, and l >= t certainty
    intro N m t l hN hm hmN ht hl
    have : IsProbabilityMeasure (phaseMeasure N t) := isProbabilityMeasure_phaseMeasure N ht
    by_cases htl : t ≤ l
    · have hev := overlapEvent_eq_univ_of_le hmN ht htl
      have hpr := overlapProb_eq_one_of_le hmN ht htl
      exact ⟨hev ▸ MeasurableSet.univ, by linarith, by linarith, fun _ => hpr⟩
    · have hlt : l ≤ t := le_of_not_ge htl
      have hms_unit := measurableSet_unitOverlapEvent (N := N) (p := l / t) hm
      have hms : MeasurableSet (overlapEvent N m t l) := by
        rw [overlapEvent_eq_preimage_unit ht hlt]
        exact hms_unit.preimage (measurePreserving_scaleN N ht).measurable
      have hnonneg : 0 ≤ overlapProb N m t l := ENNReal.toReal_nonneg
      have hle1 : overlapProb N m t l ≤ 1 := by
        unfold overlapProb
        have h1 : phaseMeasure N t (overlapEvent N m t l) ≤ 1 := prob_le_one
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
      exact ⟨hms, hnonneg, hle1, fun h => absurd h htl⟩
  · -- Part 2: Exact formula for m = 1
    intro N t l hN ht hl hlt
    rw [overlapProb_eq_unitOverlapProb le_rfl ht hlt]
    exact unitOverlapProb_one hN (div_pos hl ht)
  · -- Part 3: Exact Stevens formula for m = 2
    intro N t l hN ht hl hlt
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hM : 1 ≤ M := by omega
    rw [overlapProb_eq_unitOverlapProb (by omega) ht hlt]
    simpa using unitOverlapProb_two hM (div_pos hl ht)
  · -- Part 4: Exact Stevens inclusion-exclusion formula for m = N
    intro N t l hN ht hl hlt
    by_cases hN1 : N = 1
    · subst hN1
      rw [overlapProb_eq_unitOverlapProb le_rfl ht hlt, unitOverlapProb_one le_rfl (div_pos hl ht)]
      simp
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      have hM : 1 ≤ M := by omega
      rw [overlapProb_eq_unitOverlapProb (by omega) ht hlt]
      simpa using unitOverlapProb_all hM ((div_le_one ht).mpr hlt)
  · -- Part 5: Exact deterministic pigeonhole certainty threshold
    intro N m t l hN hm hmN ht hl hlt hpig
    rw [overlapProb_eq_unitOverlapProb hm ht hlt]
    exact unitOverlapProb_eq_one_of_pigeonhole hm (div_pos hl ht) ((div_le_one ht).mpr hlt) hpig
  · -- Part 6: Universal two-sided binomial and Glaz-Naus-Alm bounds
    intro N m t l hN hm hmN ht hl hlt
    have hp0 : 0 < l / t := div_pos hl ht
    have hp1 : l / t ≤ 1 := (div_le_one ht).mpr hlt
    rw [overlapProb_eq_unitOverlapProb hm ht hlt]
    exact ⟨binomTail_le_unitOverlapProb hp0.le hp1,
      unitOverlapProb_le_union_bound hN hm hp0 hp1,
      unitOverlapProb_le_glaz_naus_alm hN hm hmN hp0 hp1⟩
