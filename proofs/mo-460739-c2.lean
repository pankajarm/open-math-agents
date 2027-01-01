import OMAStatements.S_mo_460739_c2
import Mathlib

namespace P460739
open OMA.S_mo_460739_c2 NumberField nonZeroDivisors MeasureTheory Filter Topology
open NumberField.mixedEmbedding NumberField.mixedEmbedding.euclidean NumberField.InfinitePlace

variable (K : Type) [Field K] [NumberField K]

lemma H0_one : H0 K 1 1 = {a | ∃ u ∈ Units.torsion K, a = ((u : 𝓞 K) : K)} := by
  ext a
  simp only [H0, Units.val_one, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h0, h⟩
    obtain ⟨b, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 h1
    have hn : ∀ φ : K →+* ℂ, ‖φ (algebraMap (𝓞 K) K b)‖ ≤ 1 := fun φ => by
      simpa using h (InfinitePlace.mk φ)
    obtain ⟨n, hn0, hn1⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ h0 b.isIntegral_coe hn
    have hb : b ^ n = 1 := by
      apply RingOfIntegers.ext; simpa using hn1
    refine ⟨Units.ofPowEqOne b n hb hn0.ne', ?_, rfl⟩
    rw [Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, hn0, by ext; simp [hn1]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(FractionalIdeal.mem_one_iff _).2 ⟨_, rfl⟩, by simp,
      fun w => ((Units.mem_torsion K).1 hu w).le⟩

lemma card_H0_one : Nat.card (H0 K 1 1) = Units.torsionOrder K := by
  rw [H0_one, Units.torsionOrder]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun u : Units.torsion K => (⟨((u : (𝓞 K)ˣ) : 𝓞 K), u, u.2, rfl⟩ :
      {a : K | ∃ u ∈ Units.torsion K, a = ((u : 𝓞 K) : K)})) ⟨?_, ?_⟩)).symm
  · intro u v h
    have := congrArg Subtype.val h
    apply Subtype.ext; apply Units.ext; apply RingOfIntegers.ext; exact this
  · rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩

open scoped Classical in
include K in
lemma box_eq (T : ℝ) :
    {x : mixedSpace K | ∀ w, normAtPlace w x ≤ T} = {x | ‖x‖ ≤ T} := by
  ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, norm_eq_sup'_normAtPlace]; simp

open scoped Classical in
lemma box_vol : volume {x : mixedSpace K | ‖x‖ ≤ 1} =
    ENNReal.ofReal (2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K) := by
  have h : {x : mixedSpace K | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
  have h2 : convexBodyLT K (fun _ => 1) = Metric.ball 0 1 := by
    rw [← ball_prod_same]
    rw [convexBodyLT, ball_pi _ one_pos, ball_pi _ one_pos]; rfl
  have h3 := convexBodyLT_volume K (fun _ => 1)
  rw [h, Measure.addHaar_closedBall_eq_addHaar_ball, ← h2, h3]
  simp only [one_pow, Finset.prod_const_one, ENNReal.coe_one, mul_one, convexBodyLTFactor]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow Real.pi_pos.le]
  simp [← NNReal.coe_real_pi]

lemma boxVol_eq : boxVol K = 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
  rw [boxVol, box_eq, measureReal_def, box_vol, ENNReal.toReal_ofReal (by positivity)]

lemma covol_eq : covol K = (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)| := by
  rw [covol, covolume_integerLattice]

lemma part2 : genus K = Real.log (Nat.card (H0 K 1 1) * covol K / boxVol K) := by
  rw [card_H0_one, covol_eq, boxVol_eq, genus]
  congr 1
  rw [mul_pow, inv_pow]; field_simp

/-- lattice points of `I` in the box of size `T`, zero included -/
def A (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (T : ℝ) : Set K :=
  {a | a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ∧ ∀ w : InfinitePlace K, w a ≤ T}

open scoped Classical in
lemma card_A (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {T : ℝ} (hT : 0 ≤ T) :
    Nat.card (A K I T) =
      Nat.card ({x ∈ (Set.univ : Set (euclidean.mixedSpace K)) |
        ‖toMixed K x‖ ^ Module.finrank ℚ K ≤ T ^ Module.finrank ℚ K} ∩
      (ZLattice.comap ℝ (idealLattice K I) (toMixed K).toLinearMap) : Set (euclidean.mixedSpace K)) := by
  refine Nat.card_congr (Equiv.ofBijective
    (fun a => ⟨(toMixed K).symm (mixedEmbedding K a.1), ⟨Set.mem_univ _, ?_⟩, ?_⟩) ⟨?_, ?_⟩)
  · rw [ContinuousLinearEquiv.apply_symm_apply]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have : mixedEmbedding K a.1 ∈ {x : mixedSpace K | ∀ w, normAtPlace w x ≤ T} :=
      fun w => by rw [normAtPlace_apply]; exact a.2.2 w
    rwa [box_eq] at this
  · rw [ZLattice.coe_comap]
    change toMixed K ((toMixed K).symm (mixedEmbedding K a.1)) ∈ idealLattice K I
    rw [ContinuousLinearEquiv.apply_symm_apply, mem_idealLattice]
    exact ⟨a.1, a.2.1, rfl⟩
  · intro a b h
    exact Subtype.ext (mixedEmbedding_injective K ((toMixed K).symm.injective (congrArg Subtype.val h)))
  · rintro ⟨x, ⟨_, h1⟩, h2⟩
    rw [ZLattice.coe_comap] at h2
    have h2 : toMixed K x ∈ idealLattice K I := h2
    obtain ⟨y, hy, hyx⟩ := (mem_idealLattice K I).1 h2
    refine ⟨⟨y, hy, ?_⟩, ?_⟩
    · have h3 : toMixed K x ∈ {x : mixedSpace K | ‖x‖ ≤ T} :=
        (pow_le_pow_iff_left₀ (norm_nonneg _) hT Module.finrank_pos.ne').1 h1
      rw [← box_eq, ← hyx] at h3
      intro w; rw [← normAtPlace_apply]; exact h3 w
    · apply Subtype.ext; simp [hyx]

noncomputable def lim (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K /
    ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      (2⁻¹) ^ nrComplexPlaces K * √|(discr K : ℝ)|)

open scoped Classical in
lemma A_lim (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Tendsto (fun T : ℝ => (Nat.card (A K I T) : ℝ) / T ^ Module.finrank ℚ K) atTop (𝓝 (lim K I)) := by
  have e1 : {x ∈ (Set.univ : Set (euclidean.mixedSpace K)) | ‖toMixed K x‖ ^ Module.finrank ℚ K ≤ 1} =
      toMixed K ⁻¹' {x | ‖x‖ ≤ 1} := by
    ext x
    simp [pow_le_one_iff_of_nonneg (norm_nonneg _) (Module.finrank_pos (R := ℚ) (M := K)).ne']
  have e2 : {x : mixedSpace K | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by ext; simp
  have t := ZLattice.covolume.tendsto_card_le_div'
    (ZLattice.comap ℝ (idealLattice K I) (toMixed K).toLinearMap)
    (X := Set.univ) (F := fun x => ‖toMixed K x‖ ^ Module.finrank ℚ K)
    (fun _ _ _ _ => Set.mem_univ _)
    (fun x r hr => by rw [map_smul, _root_.norm_smul, mul_pow, euclidean.finrank, Real.norm_of_nonneg hr])
    (by rw [e1, e2]; exact (toMixed K).antilipschitz.isBounded_preimage Metric.isBounded_closedBall)
    (by rw [e1, e2]; exact (toMixed K).continuous.measurable measurableSet_closedBall)
    (by
      rw [e1, ← (toMixed K).coe_toHomeomorph, ← Homeomorph.preimage_frontier,
        (toMixed K).coe_toHomeomorph, (volumePreserving_toMixed K).measure_preimage
        measurableSet_frontier.nullMeasurableSet, e2]
      exact (convex_closedBall _ _).addHaar_frontier _)
  rw [e1, measureReal_def, (volumePreserving_toMixed K).measure_preimage
    (by rw [e2]; exact measurableSet_closedBall.nullMeasurableSet), box_vol,
    ENNReal.toReal_ofReal (by positivity),
    ZLattice.covolume_comap _ _ _ (volumePreserving_toMixed K), covolume_idealLattice] at t
  have t2 := t.comp (tendsto_pow_atTop (α := ℝ) (Module.finrank_pos (R := ℚ) (M := K)).ne')
  have e3 : lim K I = 2 ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K /
    ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      (2⁻¹) ^ nrComplexPlaces K * √|discr K|) := by simp [lim]
  rw [e3]
  refine t2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [card_A K I hT]; rfl

lemma part3 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : Tendsto
      (fun T : ℝ => Real.log (Nat.card (H0 K I T) / Units.torsionOrder K) - deg K I T)
      atTop (𝓝 (-genus K)) := by
  set d := Module.finrank ℚ K with hd
  have hd0 : d ≠ 0 := Module.finrank_pos.ne'
  set ν : ℝ := (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) with hν
  have hν0 : 0 < ν := by
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact I.ne_zero
    have h2 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 K)⁰ K)
    rw [hν]; exact Rat.cast_pos.2 (lt_of_le_of_ne h2 h1.symm)
  have hD : 0 < √|(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast discr_ne_zero K))
  have hμ : (0 : ℝ) < Units.torsionOrder K := by exact_mod_cast Units.torsionOrder_pos K
  have hl : 0 < lim K I := by rw [lim, ← hν]; positivity
  have t := A_lim K I
  have t1 : Tendsto (fun T : ℝ => (Nat.card (H0 K I T) : ℝ) / T ^ d) atTop (𝓝 (lim K I)) := by
    have i : Tendsto (fun T : ℝ => 1 / T ^ d) atTop (𝓝 0) :=
      (tendsto_const_nhds).div_atTop (tendsto_pow_atTop hd0)
    have := t.sub i
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [t.eventually (lt_mem_nhds hl), eventually_ge_atTop 0] with T hT hT0
    have hf : (A K I T).Finite := by
      by_contra hinf
      have : Nat.card (A K I T) = 0 := by
        rw [Nat.card_coe_set_eq]; exact Set.Infinite.ncard hinf
      rw [this] at hT; simp at hT
    have hz : (0 : K) ∈ A K I T := ⟨FractionalIdeal.zero_mem _ , fun w => by simpa using hT0⟩
    have e : H0 K I T = A K I T \ {0} := by
      ext a; simp only [H0, A, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]; tauto
    have := Set.ncard_sdiff_singleton_add_one hz hf
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, e, ← this]
    push_cast; ring
  have t2 := ((t1.mul_const (ν / Units.torsionOrder K)).log (by positivity))
  have eg : Real.log (lim K I * (ν / Units.torsionOrder K)) = -genus K := by
    rw [genus, ← Real.log_inv, lim, ← hν]; congr 1
    rw [mul_pow, inv_pow]; field_simp
  rw [eg] at t2
  refine t2.congr' ?_
  filter_upwards [t1.eventually (lt_mem_nhds hl), eventually_gt_atTop 0] with T hT hT0
  have hc : (0 : ℝ) < Nat.card (H0 K I T) := by
    rcases (Nat.cast_nonneg (α := ℝ) (Nat.card (H0 K I T))).eq_or_lt with h | h
    · rw [← h] at hT; simp at hT
    · exact h
  rw [deg, ← hν, ← hd, Real.log_mul (by positivity) (by positivity), Real.log_div hc.ne' (by positivity),
    Real.log_div hν0.ne' hμ.ne', Real.log_div hc.ne' hμ.ne', Real.log_pow]
  ring

end P460739

open P460739 in
theorem OMA.solution : type_of% @OMA.S_mo_460739_c2.main := by
  intro K _ _
  exact ⟨H0_one K, part2 K, part3 K⟩
