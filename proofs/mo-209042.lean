import OMAStatements.S_mo_209042
import Mathlib

namespace OMA.W256D

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem scale (t : ℝ≥0) (ht : 0 < t) (s : Set ℝ) (hs : MeasurableSet s) :
    gaussianReal 0 t s = gaussianReal 0 1 ((fun x => Real.sqrt t * x) ⁻¹' s) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt t)
  have e : gaussianReal (0:ℝ) t = Measure.map (fun x => Real.sqrt t * x) (gaussianReal 0 1) := by
    rw [h, mul_zero]
    congr 1
    ext
    simp
  rw [e, Measure.map_apply (by fun_prop) hs]

theorem tail_Ioi (t : ℝ≥0) (ht : 0 < t) (x : ℝ) :
    gaussianReal 0 t (Ioi (x * Real.sqrt t)) = gaussianReal 0 1 (Ioi x) := by
  rw [scale t ht _ measurableSet_Ioi]
  congr 1
  ext y
  have hp : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  simp only [mem_preimage, mem_Ioi]
  rw [mul_comm x, mul_lt_mul_iff_right₀ hp]

theorem tail_Iio (t : ℝ≥0) (ht : 0 < t) (x : ℝ) :
    gaussianReal 0 t (Iio (x * Real.sqrt t)) = gaussianReal 0 1 (Iio x) := by
  rw [scale t ht _ measurableSet_Iio]
  congr 1
  ext y
  have hp : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  simp only [mem_preimage, mem_Iio]
  rw [mul_comm x, mul_lt_mul_iff_right₀ hp]

theorem half (v : ℝ≥0) : 1 ≤ 2 * gaussianReal 0 v (Ici 0) := by
  have hsym : gaussianReal 0 v (Iic 0) = gaussianReal 0 v (Ici 0) := by
    have h := gaussianReal_map_neg (μ := (0:ℝ)) (v := v)
    rw [neg_zero] at h
    rw [← h, Measure.map_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext y; simp
  have h1 : (1 : ℝ≥0∞) = gaussianReal 0 v (Iic 0 ∪ Ici 0) := by
    rw [Iic_union_Ici, measure_univ]
  rw [h1, two_mul]
  calc gaussianReal 0 v (Iic 0 ∪ Ici 0) ≤ gaussianReal 0 v (Iic 0) + gaussianReal 0 v (Ici 0) :=
        measure_union_le _ _
    _ = _ := by rw [hsym]

end OMA.W256D

open MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_209042.main := by
  intro Ω _ μ B hB n m hn hnm a ha event
  have hP := hB.toIsPreBrownianReal
  have := hP.isGaussianProcess.isProbabilityMeasure
  have hm : 0 < m := lt_of_lt_of_le hn hnm
  have lawI : ∀ k : ℕ, 0 < k → ∀ x : ℝ,
      μ {ω | x * Real.sqrt k < B k ω} = gaussianReal 0 1 (Ioi x) := by
    intro k hk x
    have := (hP.hasLaw_eval (k : NNReal)).measure_eq (p := fun y => x * Real.sqrt k < y)
      measurableSet_Ioi
    rw [this]
    have h2 := OMA.W256D.tail_Ioi (k : NNReal) (by exact_mod_cast hk) x
    simp only [NNReal.coe_natCast] at h2
    rw [← h2]
    rfl
  have lawL : ∀ k : ℕ, 0 < k → ∀ x : ℝ,
      μ {ω | B k ω < x * Real.sqrt k} = gaussianReal 0 1 (Iio x) := by
    intro k hk x
    have := (hP.hasLaw_eval (k : NNReal)).measure_eq (p := fun y => y < x * Real.sqrt k)
      measurableSet_Iio
    rw [this]
    have h2 := OMA.W256D.tail_Iio (k : NNReal) (by exact_mod_cast hk) x
    simp only [NNReal.coe_natCast] at h2
    rw [← h2]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← lawI n hn a]
    apply measure_mono
    intro ω hω
    refine ⟨n, le_rfl, hnm, ?_⟩
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hn))]
    exact hω
  · set c := a * Real.sqrt n with hc
    have cpos : 0 < c := mul_pos ha (Real.sqrt_pos.mpr (by exact_mod_cast hn))
    let A : ℕ → Set Ω := fun k => {ω | c < B k ω ∧ ∀ j : Fin k, B ((j : ℕ) : NNReal) ω ≤ c}
    let G : ℕ → Set Ω := fun k =>
      {ω | 0 ≤ B ((k : NNReal) + ((m - k : ℕ) : NNReal)) ω - B k ω}
    have hcast : ∀ k, k ≤ m → ((k : NNReal) + ((m - k : ℕ) : NNReal)) = (m : NNReal) := by
      intro k hk
      rw [← Nat.cast_add, Nat.add_sub_cancel' hk]
    -- event is covered by the first passage sets
    have hcover : event ⊆ ⋃ k ∈ Finset.range (m + 1), A k := by
      intro ω hω
      obtain ⟨k, h1, h2, h3⟩ := hω
      have hkpos : (0:ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le hn h1)
      have hck : c < B k ω := by
        rw [lt_div_iff₀ hkpos] at h3
        have : Real.sqrt n ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast h1)
        have : a * Real.sqrt n ≤ a * Real.sqrt k := mul_le_mul_of_nonneg_left this ha.le
        linarith
      have hex : ∃ j : ℕ, c < B j ω := ⟨k, hck⟩
      classical
      refine mem_iUnion₂.mpr ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
      · rw [Finset.mem_range]
        have := Nat.find_min' hex hck
        omega
      · intro j
        have := Nat.find_min hex j.2
        exact not_lt.mp this
    -- independence of A k and G k
    have hSY : ∀ k : ℕ, MeasurableSet ({f : Set.Iic (k : NNReal) → ℝ | c < f ⟨k, mem_Iic.mpr le_rfl⟩} ∩
        ⋂ j : Fin k, {f | f ⟨((j : ℕ) : NNReal), by simp only [mem_Iic, Nat.cast_le]; exact j.2.le⟩ ≤ c}) := by
      intro k
      refine (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
        (MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply _) measurable_const)
    have hAeq : ∀ k : ℕ, A k = (fun ω (s : Set.Iic (k : NNReal)) => B s ω) ⁻¹'
        ({f : Set.Iic (k : NNReal) → ℝ | c < f ⟨k, mem_Iic.mpr le_rfl⟩} ∩
        ⋂ j : Fin k, {f | f ⟨((j : ℕ) : NNReal), by simp only [mem_Iic, Nat.cast_le]; exact j.2.le⟩ ≤ c}) := by
      intro k
      ext ω
      simp [A]
    have hGeq : ∀ k : ℕ, G k = (fun ω (t : NNReal) => B ((k : NNReal) + t) ω - B k ω) ⁻¹'
        {f | 0 ≤ f ((m - k : ℕ) : NNReal)} := by
      intro k; rfl
    have hSX : ∀ k : ℕ, MeasurableSet {f : NNReal → ℝ | 0 ≤ f ((m - k : ℕ) : NNReal)} :=
      fun k => measurableSet_le measurable_const (measurable_pi_apply _)
    have hprod : ∀ k : ℕ, μ (G k ∩ A k) = μ (G k) * μ (A k) := by
      intro k
      rw [hGeq, hAeq]
      exact (hP.indepFun_shift (k : NNReal)).measure_inter_preimage_eq_mul _ _ (hSX k) (hSY k)
    have hG : ∀ k : ℕ, 1 ≤ 2 * μ (G k) := by
      intro k
      have hl := (hP.hasLaw_sub ((k : NNReal) + ((m - k : ℕ) : NNReal)) (k : NNReal)).measure_eq
        (p := fun y => 0 ≤ y) measurableSet_Ici
      have : μ (G k) = gaussianReal 0 (nndist ((k : NNReal) + ((m - k : ℕ) : NNReal)).1
          (k : NNReal).1) (Ici 0) := hl
      rw [this]
      exact OMA.W256D.half _
    have hAk : ∀ k : ℕ, μ (A k) ≤ 2 * μ (G k ∩ A k) := by
      intro k
      rw [hprod, ← mul_assoc]
      calc μ (A k) = 1 * μ (A k) := (one_mul _).symm
        _ ≤ 2 * μ (G k) * μ (A k) := by gcongr; exact hG k
    have hnull : ∀ k : ℕ, NullMeasurableSet (G k ∩ A k) μ := by
      intro k
      refine NullMeasurableSet.inter ?_ ?_
      · exact (hP.hasLaw_sub ((k : NNReal) + ((m - k : ℕ) : NNReal)) (k : NNReal)).aemeasurable.nullMeasurable
          measurableSet_Ici
      · have e : A k = {ω | c < B k ω} ∩ ⋂ j : Fin k, {ω | B ((j : ℕ) : NNReal) ω ≤ c} := by
          ext ω; simp [A]
        rw [e]
        exact ((hP.aemeasurable _).nullMeasurable measurableSet_Ioi).inter
          (NullMeasurableSet.iInter fun j => (hP.aemeasurable _).nullMeasurable measurableSet_Iic)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ) (fun k => G k ∩ A k) := by
      intro k _ l _ hkl
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨_, hk1, hk2⟩ ⟨_, hl1, hl2⟩
      rcases lt_or_gt_of_ne hkl with h | h
      · have := hl2 ⟨k, h⟩
        simp only at this
        linarith
      · have := hk2 ⟨l, h⟩
        simp only at this
        linarith
    have hunion : (⋃ k ∈ Finset.range (m + 1), (G k ∩ A k)) ⊆ {ω | (Real.sqrt n / Real.sqrt m * a) * Real.sqrt m < B m ω} := by
      intro ω hω
      obtain ⟨k, hk, hG1, hA1, -⟩ := mem_iUnion₂.mp hω
      rw [Finset.mem_range] at hk
      have hk' : k ≤ m := by omega
      simp only [G, mem_setOf_eq, hcast k hk'] at hG1
      have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
      show (Real.sqrt n / Real.sqrt m * a) * Real.sqrt m < B m ω
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hsm.ne', mul_comm]
      linarith
    calc μ event ≤ μ (⋃ k ∈ Finset.range (m + 1), A k) := measure_mono hcover
      _ ≤ ∑ k ∈ Finset.range (m + 1), μ (A k) := measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1), 2 * μ (G k ∩ A k) := Finset.sum_le_sum (fun k _ => hAk k)
      _ = 2 * μ (⋃ k ∈ Finset.range (m + 1), (G k ∩ A k)) := by
        rw [← Finset.mul_sum, measure_biUnion_finset₀ ?_ (fun k _ => hnull k)]
        exact fun k hk l hl hkl => (hdisj hk hl hkl).aedisjoint
      _ ≤ 2 * μ {ω | (Real.sqrt n / Real.sqrt m * a) * Real.sqrt m < B m ω} := by
        gcongr
      _ = _ := by
        rw [lawI m hm]
        congr 2
        (try simp only [hc])
        ring
  · intro d t ht hrange b
    have tpos : ∀ i, 0 < t i := fun i => lt_of_lt_of_le hn (hrange i).1
    set U := ⋃ i : Fin d, {ω | B (t i.castSucc) ω < (-b) * Real.sqrt (t i.castSucc)} with hU
    set I := ⋂ i : Fin d, {ω | B (t i.succ) ω - B (t i.castSucc) ω ∈
      Iic (a * Real.sqrt (t i.succ) + b * Real.sqrt (t i.castSucc))} with hI
    have hsub : eventᶜ ⊆ U ∪ I := by
      intro ω hω
      have hω' : ∀ k : ℕ, n ≤ k → k ≤ m → B k ω ≤ a * Real.sqrt k := by
        intro k h1 h2
        by_contra hc
        push Not at hc
        apply hω
        refine ⟨k, h1, h2, ?_⟩
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast lt_of_lt_of_le hn h1))]
        exact hc
      by_cases hc : ω ∈ U
      · exact Or.inl hc
      · right
        simp only [hU, mem_iUnion, mem_setOf_eq, not_exists, not_lt] at hc
        simp only [hI, mem_iInter, mem_setOf_eq, mem_Iic]
        intro i
        have h1 := hω' (t i.succ) (hrange _).1 (hrange _).2
        have h2 := hc i
        linarith
    have hU_le : μ U ≤ (d : ENNReal) * gaussianReal 0 1 (Iio (-b)) := by
      calc μ U ≤ ∑ i : Fin d, μ {ω | B (t i.castSucc) ω < (-b) * Real.sqrt (t i.castSucc)} :=
            measure_iUnion_fintype_le _ _
        _ = ∑ i : Fin d, gaussianReal 0 1 (Iio (-b)) := by
            congr 1; ext i; exact lawL _ (tpos _) _
        _ = _ := by simp
    have hmono : Monotone (fun i => ((t i : ℕ) : NNReal)) :=
      fun i j h => Nat.cast_le.mpr (ht.monotone h)
    have hind := hP.hasIndepIncrements d (fun i => ((t i : ℕ) : NNReal)) hmono
    have hI_eq : μ I = ∏ i : Fin d, gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ))
        (Iic (a * Real.sqrt (t i.succ) + b * Real.sqrt (t i.castSucc))) := by
      have := hind.measure_inter_preimage_eq_mul Finset.univ
        (sets := fun i => Iic (a * Real.sqrt (t i.succ) + b * Real.sqrt (t i.castSucc)))
        (fun i _ => measurableSet_Iic)
      simp only [Finset.mem_univ, iInter_true] at this
      rw [hI]
      refine this.trans ?_
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hl := (hP.hasLaw_sub ((t i.succ : ℕ) : NNReal) ((t i.castSucc : ℕ) : NNReal)).measure_eq
        (p := fun y => y ∈ Iic (a * Real.sqrt (t i.succ) + b * Real.sqrt (t i.castSucc)))
        measurableSet_Iic
      simp only [NNReal.val_eq_coe, NNReal.coe_natCast, setOf_mem_eq] at hl
      rw [← hl]
      rfl
    calc μ eventᶜ ≤ μ (U ∪ I) := measure_mono hsub
      _ ≤ μ U + μ I := measure_union_le _ _
      _ ≤ _ := by rw [hI_eq]; gcongr
