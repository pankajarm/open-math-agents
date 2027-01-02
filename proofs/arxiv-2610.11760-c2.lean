import OMAStatements.S_arxiv_2610_11760_c2
import Mathlib

namespace CdfW
open MeasureTheory OMA.S_arxiv_2610_11760_c2

variable {d : ℕ}

/-- The slab of the cube where the coordinate `i` lies in `J`. -/
lemma slab (i : Fin d) (J : Set ℝ) :
    volume (Set.univ.pi (Function.update (fun _ => Set.Icc (0 : ℝ) 1) i J)) = volume J := by
  rw [volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    Finset.prod_eq_one, mul_one]
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp

/-- The pairs (point, threshold) at which the two indicator functions differ. -/
def S : Set (((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ)) :=
  symmDiff {q | q.1.1 ≤ q.2} {q | q.1.2 ≤ q.2}

lemma S_meas : MeasurableSet (S (d := d)) := by
  have h1 : IsClosed {q : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) | q.1.1 ≤ q.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h2 : IsClosed {q : ((Fin d → ℝ) × (Fin d → ℝ)) × (Fin d → ℝ) | q.1.2 ≤ q.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact h1.measurableSet.symmDiff h2.measurableSet

lemma one_dir (u v x : Fin d → ℝ) (h1 : u ≤ x) (h2 : ¬ v ≤ x) :
    ∃ i, x i ∈ Set.Icc (min (u i) (v i)) (max (u i) (v i)) := by
  rw [Pi.le_def, not_forall] at h2
  obtain ⟨i, hi⟩ := h2
  exact ⟨i, (min_le_left _ _).trans (h1 i), (not_le.1 hi).le.trans (le_max_right _ _)⟩

lemma slice (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    (volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)) (Prod.mk p ⁻¹' S) ≤
      ENNReal.ofReal (∑ i, |p.1 i - p.2 i|) := by
  rw [Measure.restrict_apply (measurable_prodMk_left S_meas)]
  have hsub : Prod.mk p ⁻¹' S ∩ Set.Icc 0 1 ⊆ ⋃ i, Set.univ.pi
      (Function.update (fun _ => Set.Icc (0 : ℝ) 1) i (Set.Icc (min (p.1 i) (p.2 i)) (max (p.1 i) (p.2 i)))) := by
    rintro x ⟨hx, h01⟩
    have : ∃ i, x i ∈ Set.Icc (min (p.1 i) (p.2 i)) (max (p.1 i) (p.2 i)) := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact one_dir _ _ _ h1 h2
      · obtain ⟨i, hi⟩ := one_dir _ _ _ h1 h2
        exact ⟨i, by rwa [min_comm, max_comm]⟩
    obtain ⟨i, hi⟩ := this
    refine Set.mem_iUnion.2 ⟨i, fun j _ => ?_⟩
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hi
    · rw [Function.update_of_ne hj]; exact ⟨h01.1 j, h01.2 j⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [slab, Real.volume_Icc, max_sub_min_eq_abs, abs_sub_comm]

lemma upper (μ ν : Measure (Fin d → ℝ)) (hμ : IsProbabilityMeasure μ) : cdfDist μ ν ≤ W μ ν := by
  refine le_iInf₂ fun π hπ => ?_
  obtain ⟨rfl, rfl⟩ := hπ
  have : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have := hμ.measure_univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ] at this
  calc cdfDist (π.map Prod.fst) (π.map Prod.snd)
      ≤ ∫⁻ x in Set.Icc 0 1, π ((fun p => (p, x)) ⁻¹' S) := by
        refine lintegral_mono fun x => ?_
        rw [map_measureReal_apply measurable_fst measurableSet_Iic,
          map_measureReal_apply measurable_snd measurableSet_Iic]
        refine (ENNReal.ofReal_le_ofReal (abs_measureReal_sub_le_measureReal_symmDiff
          (measurable_fst measurableSet_Iic).nullMeasurableSet (measurable_snd measurableSet_Iic).nullMeasurableSet)).trans ?_
        rw [ofReal_measureReal]
        rfl
    _ = (π.prod (volume.restrict (Set.Icc 0 1))) S := (Measure.prod_apply_symm S_meas).symm
    _ = ∫⁻ p, (volume.restrict (Set.Icc 0 1)) (Prod.mk p ⁻¹' S) ∂π := Measure.prod_apply S_meas
    _ ≤ _ := lintegral_mono slice

/-- Two point masses on the face `x₀ = 1 - ε`, at distance 1 in the next direction. -/
def pt (i j : Fin d) (e c : ℝ) : Fin d → ℝ := Function.update (Function.update 0 i (1 - e)) j c

lemma pt_mem {i j : Fin d} {e c : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    pt i j e c ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
  constructor <;> intro k <;> unfold pt <;> by_cases h1 : k = j
  · subst h1; simpa using hc
  · by_cases h2 : k = i
    · subst h2; simp [Function.update_of_ne h1]; linarith
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]
  · subst h1; simpa using hc1
  · by_cases h2 : k = i
    · subst h2; simp [Function.update_of_ne h1]; linarith
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

open Classical in
lemma dirac_cdf (a x : Fin d → ℝ) : (Measure.dirac a).real (Set.Iic x) = if a ≤ x then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases h : a ≤ x <;> simp [h]

lemma dist_le (i j : Fin d) (hij : i ≠ j) (e : ℝ) :
    cdfDist (Measure.dirac (pt i j e 0)) (Measure.dirac (pt i j e 1)) ≤ ENNReal.ofReal e := by
  set A : Set (Fin d → ℝ) := Set.univ.pi (Function.update (fun _ => Set.Icc (0 : ℝ) 1) i (Set.Icc (1 - e) 1)) with hA
  have hAm : MeasurableSet A := by
    refine MeasurableSet.univ_pi fun k => ?_
    by_cases hk : k = i
    · subst hk; rw [Function.update_self]; exact measurableSet_Icc
    · rw [Function.update_of_ne hk]; exact measurableSet_Icc
  have hv : volume A = ENNReal.ofReal e := by rw [hA, slab, Real.volume_Icc]; congr 1; ring
  rw [← hv, ← lintegral_indicator_one hAm]
  refine (setLIntegral_mono' measurableSet_Icc fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
  rw [dirac_cdf, dirac_cdf]
  by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA]
    split_ifs <;> simp
  · have hi : ¬ 1 - e ≤ x i := by
      intro hi
      apply hxA
      intro k _
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]; exact ⟨hi, hx.2 _⟩
      · rw [Function.update_of_ne hk]; exact ⟨hx.1 k, hx.2 k⟩
    have hn : ∀ c, ¬ pt i j e c ≤ x := fun c h => hi (by
      have := h i
      rwa [pt, Function.update_of_ne hij, Function.update_self] at this)
    simp [hn]

lemma dist_pos (i j : Fin d) (hij : i ≠ j) (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    0 < cdfDist (Measure.dirac (pt i j e 0)) (Measure.dirac (pt i j e 1)) := by
  set F : Fin d → Set ℝ := Function.update (Function.update (fun _ => Set.Icc (0 : ℝ) 1) i (Set.Icc (1 - e) 1)) j
    (Set.Ico 0 1) with hF
  have hFj : F j = Set.Ico 0 1 := by rw [hF, Function.update_self]
  have hFi : F i = Set.Icc (1 - e) 1 := by rw [hF, Function.update_of_ne hij, Function.update_self]
  have hFk : ∀ k, k ≠ i → k ≠ j → F k = Set.Icc 0 1 := fun k h1 h2 => by
    rw [hF, Function.update_of_ne h2, Function.update_of_ne h1]
  have hm : MeasurableSet (Set.univ.pi F) := by
    refine MeasurableSet.univ_pi fun k => ?_
    by_cases h2 : k = j
    · subst h2; rw [hFj]; exact measurableSet_Ico
    · by_cases h1 : k = i
      · subst h1; rw [hFi]; exact measurableSet_Icc
      · rw [hFk k h1 h2]; exact measurableSet_Icc
  have hpos : 0 < volume (Set.univ.pi F) := by
    rw [volume_pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro k _
    by_cases h2 : k = j
    · subst h2; rw [hFj]; simp
    · by_cases h1 : k = i
      · subst h1; rw [hFi]; simp [he]
      · rw [hFk k h1 h2]; simp
  have hsub : Set.univ.pi F ⊆ Set.Icc 0 1 := by
    intro x hx
    have : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1 := by
      intro k
      have hk := hx k trivial
      by_cases h2 : k = j
      · subst h2; rw [hFj] at hk; exact Set.Ico_subset_Icc_self hk
      · by_cases h1 : k = i
        · subst h1; rw [hFi] at hk; exact ⟨by linarith [hk.1], hk.2⟩
        · rwa [hFk k h1 h2] at hk
    exact ⟨fun k => (this k).1, fun k => (this k).2⟩
  refine hpos.trans_le ?_
  rw [← setLIntegral_one]
  refine (setLIntegral_mono' hm fun x hx => ?_).trans (lintegral_mono_set hsub)
  have h1 : pt i j e 1 ≤ x → False := fun h => by
    have h3 := h j
    have h4 := hx j trivial
    rw [hFj] at h4
    rw [pt, Function.update_self] at h3
    linarith [h4.2]
  have h0 : pt i j e 0 ≤ x := by
    intro k
    have hk := hx k trivial
    unfold pt
    by_cases h2 : k = j
    · subst h2; rw [hFj] at hk; rw [Function.update_self]; exact hk.1
    · by_cases h1 : k = i
      · subst h1; rw [hFi] at hk; rw [Function.update_of_ne h2, Function.update_self]; exact hk.1
      · rw [hFk k h1 h2] at hk; rw [Function.update_of_ne h2, Function.update_of_ne h1]; exact hk.1
  rw [dirac_cdf, dirac_cdf, if_pos h0, if_neg h1]
  simp

lemma ae_eq_of_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (π : Measure α) (f : α → β) (hf : Measurable f) (b : β) (h : π.map f = Measure.dirac b) :
    ∀ᵐ p ∂π, f p = b := by
  have h1 : ∀ᵐ y ∂(π.map f), y = b := by rw [h, ae_dirac_eq]; exact rfl
  exact ae_of_ae_map hf.aemeasurable h1

lemma one_le_W (i j : Fin d) (e : ℝ) :
    1 ≤ W (Measure.dirac (pt i j e 0)) (Measure.dirac (pt i j e 1)) := by
  refine le_iInf₂ fun π hπ => ?_
  have h1 := ae_eq_of_map π _ measurable_fst _ hπ.1
  have h2 := ae_eq_of_map π _ measurable_snd _ hπ.2
  have hu : π Set.univ = 1 := by
    have := congrArg (fun m => m Set.univ) hπ.1
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this
  calc (1 : ENNReal) = ∫⁻ _, 1 ∂π := by rw [lintegral_one, hu]
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [h1, h2] with p e1 e2
      rw [e1, e2, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun k => |pt i j e 0 k - pt i j e 1 k|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ j))
      simp [pt]

end CdfW

open CdfW MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_11760_c2.main := by
  intro d
  refine ⟨fun μ ν hμ _ => upper μ ν hμ, fun hd C => ?_⟩
  have hij : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  generalize (⟨0, by omega⟩ : Fin d) = i at hij
  generalize (⟨1, by omega⟩ : Fin d) = j at hij
  have hC : (0 : ℝ) < C + 1 := by positivity
  have he : (0 : ℝ) < 1 / (C + 1) := by positivity
  have he1 : 1 / ((C : ℝ) + 1) ≤ 1 := by rw [div_le_one hC]; linarith [C.2]
  refine ⟨Measure.dirac (pt i j (1 / (C + 1)) 0), Measure.dirac (pt i j (1 / (C + 1)) 1), inferInstance,
    inferInstance, ?_, ?_, dist_pos i j hij _ he he1, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_mem (pt_mem he.le he1 le_rfl zero_le_one)]; rfl
  · rw [Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_of_mem (pt_mem he.le he1 zero_le_one le_rfl)]; rfl
  · refine lt_of_lt_of_le ?_ (one_le_W i j _)
    refine (mul_le_mul_right (dist_le i j hij _) _).trans_lt ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C), ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff one_pos).2 ?_
    rw [mul_one_div, div_lt_one hC]; linarith
