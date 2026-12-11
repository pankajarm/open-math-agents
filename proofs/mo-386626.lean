import OMAStatements.S_mo_386626
import Mathlib

namespace OMA.W258_386626

open MeasureTheory Set OMA.S_mo_386626

lemma value_cont (c : Fin 6 → ℝ) : Continuous (value c) := by
  unfold value; fun_prop

lemma value_cont_c (i : Fin 2) (z : ℝ × ℝ) :
    Continuous (fun c : Coefficients => value (c i) z) := by
  unfold value; fun_prop

lemma samples_mono {k k' : ℕ} (h : k ≤ k') : samples k ⊆ samples k' := by
  intro x hx
  unfold samples at hx ⊢
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hx ⊢
  obtain ⟨p, ⟨hp1, hp2⟩, q, ⟨hq1, hq2⟩, rfl⟩ := hx
  exact ⟨p, ⟨by omega, by omega⟩, q, ⟨hq1, by omega⟩, rfl⟩

lemma mem_samples (x : ℚ) (k : ℕ) (hk : x.num.natAbs ≤ k) (hd : x.den ≤ k) :
    x ∈ samples k := by
  unfold samples
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  exact ⟨x.num, ⟨by omega, by omega⟩, x.den, ⟨x.den_pos, hd⟩, Rat.num_div_den x⟩

lemma tol_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance; positivity

lemma tol_anti {n m : ℕ} (h : n ≤ m) : tolerance m ≤ tolerance n := by
  unfold tolerance
  apply one_div_le_one_div_of_le (by positivity)
  have : (n : ℝ) ≤ m := Nat.cast_le.mpr h
  linarith

lemma test_open (r n k : ℕ) : IsOpen (test r n k) := by
  have : test r n k = ⋃ x ∈ samples k, ⋃ y ∈ samples k,
      {c : Coefficients | |(x : ℝ)| < r ∧ |(y : ℝ)| < r ∧
        ∀ i, |value (c i) ((x : ℝ), (y : ℝ))| < tolerance n} := by
    ext c
    simp only [test, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [this]
  refine isOpen_biUnion fun x _ => isOpen_biUnion fun y _ => ?_
  by_cases h : |(x : ℝ)| < r ∧ |(y : ℝ)| < r
  · have e : {c : Coefficients | |(x : ℝ)| < r ∧ |(y : ℝ)| < r ∧
        ∀ i, |value (c i) ((x : ℝ), (y : ℝ))| < tolerance n}
        = ⋂ i, {c : Coefficients | |value (c i) ((x : ℝ), (y : ℝ))| < tolerance n} := by
      ext c; simp only [mem_ofPred_eq, mem_iInter]; exact ⟨fun h' => h'.2.2, fun h' => ⟨h.1, h.2, h'⟩⟩
    rw [e]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_abs.comp (value_cont_c i _)) continuous_const
  · have e : {c : Coefficients | |(x : ℝ)| < r ∧ |(y : ℝ)| < r ∧
        ∀ i, |value (c i) ((x : ℝ), (y : ℝ))| < tolerance n} = ∅ := by
      ext c; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨h'.1, h'.2.1⟩
    rw [e]; exact isOpen_empty

lemma test_mono_k (r n : ℕ) : Monotone (fun k => test r n k) := by
  intro k k' h c hc
  obtain ⟨x, hx, y, hy, rest⟩ := hc
  exact ⟨x, samples_mono h hx, y, samples_mono h hy, rest⟩

lemma U_anti (r : ℕ) : Antitone (fun n => ⋃ k, test r n k) := by
  intro n m hnm
  refine iUnion_mono fun k => ?_
  intro c hc
  obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := hc
  exact ⟨x, hx, y, hy, h1, h2, fun i => (h3 i).trans_le (tol_anti hnm)⟩

lemma V_mono : Monotone (fun r => ⋂ n, ⋃ k, test r n k) := by
  intro r r' h
  refine iInter_mono fun n => iUnion_mono fun k => ?_
  intro c hc
  obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := hc
  have hr : (r : ℝ) ≤ r' := Nat.cast_le.mpr h
  exact ⟨x, hx, y, hy, h1.trans_le hr, h2.trans_le hr, h3⟩

lemma V_eq : (⋃ r, ⋂ n, ⋃ k, test r n k) = {c : Coefficients | ∃ z : ℝ × ℝ, ∀ i, value (c i) z = 0} := by
  ext c
  simp only [mem_iUnion, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨r, h⟩
    set K : Set (ℝ × ℝ) := Icc (-(r : ℝ)) r ×ˢ Icc (-(r : ℝ)) r with hK
    have memK : ∀ x y : ℝ, |x| < r → |y| < r → (x, y) ∈ K := by
      intro x y hx hy
      rw [abs_lt] at hx hy
      exact ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
    let g : ℝ × ℝ → ℝ := fun z => |value (c 0) z| + |value (c 1) z|
    have hg : Continuous g := by
      exact (continuous_abs.comp (value_cont _)).add (continuous_abs.comp (value_cont _))
    obtain ⟨k0, x0, _, y0, _, hx0, hy0, _⟩ := h 0
    have hne : K.Nonempty := ⟨_, memK _ _ hx0 hy0⟩
    obtain ⟨z0, _, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hg.continuousOn
    have hsmall : ∀ n : ℕ, g z0 < 2 * tolerance n := by
      intro n
      obtain ⟨k, x, _, y, _, hx, hy, hv⟩ := h n
      have := hmin (memK _ _ hx hy)
      simp only [mem_ofPred_eq] at this
      have h0 := hv 0
      have h1 := hv 1
      simp only [g] at this ⊢
      linarith
    have hg0 : g z0 ≤ 0 := by
      by_contra hcon
      replace hcon := not_le.mp hcon
      obtain ⟨n, hn⟩ := exists_nat_gt (2 / g z0)
      have := hsmall n
      unfold tolerance at this
      rw [div_lt_iff₀ hcon] at hn
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      rw [mul_one_div, lt_div_iff₀ hn1] at this
      nlinarith
    refine ⟨z0, ?_⟩
    have a0 := abs_nonneg (value (c 0) z0)
    have a1 := abs_nonneg (value (c 1) z0)
    simp only [g] at hg0
    rw [Fin.forall_fin_two]
    exact ⟨abs_eq_zero.mp (by linarith), abs_eq_zero.mp (by linarith)⟩
  · rintro ⟨z, hz⟩
    refine ⟨⌈max |z.1| |z.2|⌉₊ + 1, fun n => ?_⟩
    have hc1 : |z.1| + 1 ≤ ((⌈max |z.1| |z.2|⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      have := Nat.le_ceil (max |z.1| |z.2|)
      have := le_max_left |z.1| |z.2|
      linarith
    have hc2 : |z.2| + 1 ≤ ((⌈max |z.1| |z.2|⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast
      have := Nat.le_ceil (max |z.1| |z.2|)
      have := le_max_right |z.1| |z.2|
      linarith
    set W : Set (ℝ × ℝ) := {w | ∀ i, |value (c i) w| < tolerance n} ∩ Metric.ball z 1 with hW
    have hWo : IsOpen W := by
      refine IsOpen.inter ?_ Metric.isOpen_ball
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_abs.comp (value_cont _)) continuous_const
    have hzW : z ∈ W := ⟨fun i => by rw [hz i, abs_zero]; exact tol_pos n, Metric.mem_ball_self one_pos⟩
    have hd : DenseRange (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    obtain ⟨q, hqW⟩ := hd.exists_mem_open hWo ⟨z, hzW⟩
    obtain ⟨hv, hb⟩ := hqW
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hb
    simp only [Prod.map_fst, Prod.map_snd] at hb
    refine ⟨max (max q.1.num.natAbs q.1.den) (max q.2.num.natAbs q.2.den), q.1,
      mem_samples _ _ (by omega) (by omega), q.2, mem_samples _ _ (by omega) (by omega), ?_, ?_, ?_⟩
    · have := abs_sub_abs_le_abs_sub (q.1 : ℝ) z.1
      linarith [hb.1]
    · have := abs_sub_abs_le_abs_sub (q.2 : ℝ) z.2
      linarith [hb.2]
    · exact hv

end OMA.W258_386626

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_386626.main := by
  intro μ
  congr 1
  have hcube : volume OMA.S_mo_386626.cube < ⊤ := by
    unfold OMA.S_mo_386626.cube
    exact isCompact_Icc.measure_lt_top
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hcube.ne
  have hA : ∀ r n, ⨆ k, μ (OMA.S_mo_386626.test r n k) = μ (⋃ k, OMA.S_mo_386626.test r n k) :=
    fun r n => (Monotone.measure_iUnion (OMA.W258_386626.test_mono_k r n)).symm
  have hB : ∀ r, ⨅ n, μ (⋃ k, OMA.S_mo_386626.test r n k) =
      μ (⋂ n, ⋃ k, OMA.S_mo_386626.test r n k) := fun r =>
    (Antitone.measure_iInter (OMA.W258_386626.U_anti r)
      (fun n => (isOpen_iUnion fun k => OMA.W258_386626.test_open r n k).measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩).symm
  simp_rw [hA, hB]
  rw [← Monotone.measure_iUnion OMA.W258_386626.V_mono, OMA.W258_386626.V_eq]
