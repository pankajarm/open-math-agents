import OMAStatements.S_mo_289587_c2
import Mathlib

namespace OMA.P_mo_289587_c2

open OMA.S_mo_289587_c2
open MeasureTheory Filter Topology

variable {n : ℕ}

/-- isometries of `R^n` are affine -/
lemma aff (γ : Eucl n ≃ᵢ Eucl n) : ∃ (A : Eucl n ≃ₗᵢ[ℝ] Eucl n) (b : Eucl n), ∀ y, γ y = A y + b := by
  refine ⟨γ.toRealLinearIsometryEquiv, γ 0, fun y => ?_⟩
  rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]; abel

lemma pres (γ : Eucl n ≃ᵢ Eucl n) : MeasurePreserving γ volume volume := by
  obtain ⟨A, b, h⟩ := aff γ
  have : (γ : Eucl n → Eucl n) = (fun y => y + b) ∘ A := funext h
  rw [this]
  exact (measurePreserving_add_right volume b).comp A.measurePreserving

/-- an isometry of finite order has a fixed point -/
lemma fixed (γ : Eucl n ≃ᵢ Eucl n) (k : ℕ) (hk : 0 < k) (h : γ ^ k = 1) : ∃ x, γ x = x := by
  obtain ⟨A, b, hA⟩ := aff γ
  refine ⟨(k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, (γ ^ i) 0, ?_⟩
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have e : (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, b = b := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk', one_smul]
  rw [hA, map_smul, map_sum]
  conv_lhs => rw [← e]
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  have : ∀ i, A ((γ ^ i) 0) + b = (γ ^ (i + 1)) 0 := fun i => by rw [← hA, pow_succ']; rfl
  simp only [this]
  have h1 := Finset.sum_range_succ (fun i => (γ ^ i) (0 : Eucl n)) k
  have h2 := Finset.sum_range_succ' (fun i => (γ ^ i) (0 : Eucl n)) k
  rw [h1, h, pow_zero] at h2
  exact (add_right_cancel h2).symm

lemma pinj (Γ : Subgroup (Eucl n ≃ᵢ Eucl n)) (hΓ : ActsFreely Γ) (γ : Eucl n ≃ᵢ Eucl n) (hγ : γ ∈ Γ) (h1 : γ ≠ 1) (k : ℕ)
    (hk : 0 < k) (y : Eucl n) : (γ ^ k) y ≠ y := by
  intro h
  obtain ⟨x, hx⟩ := fixed γ k hk (hΓ _ (Γ.pow_mem hγ k) y h)
  exact h1 (hΓ γ hγ x hx)

lemma packing (Γ : Subgroup (Eucl n ≃ᵢ Eucl n)) (hΓ : ActsFreely Γ) (γ : Eucl n ≃ᵢ Eucl n) (hγ : γ ∈ Γ) (h1 : γ ≠ 1) (x : Eucl n) (N : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ r, N * quotientBallVolume Γ x r ≤ volume (Metric.ball x (r + c)) := by
  refine ⟨∑ i ∈ Finset.range N, dist ((γ ^ i) x) x, Finset.sum_nonneg fun _ _ => dist_nonneg, fun r => ?_⟩
  unfold quotientBallVolume
  rw [ENNReal.mul_iSup]
  refine iSup_le fun D => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun ⟨hm, hb, hD⟩ => ?_
  have him : ∀ i : ℕ, MeasurableSet (⇑(γ ^ i) '' D) := fun i => (γ ^ i).toHomeomorph.measurableEmbedding.measurableSet_image.2 hm
  have hvol : ∀ i : ℕ, volume (⇑(γ ^ i) '' D) = volume D := fun i => by
    rw [← (pres (γ ^ i)).measure_preimage (him i).nullMeasurableSet, Set.preimage_image_eq _ (γ ^ i).injective]
  have lt : ∀ i j : ℕ, i < j → Disjoint (⇑(γ ^ i) '' D) (⇑(γ ^ j) '' D) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hz' : (γ ^ (k + 1)) z = y := by
      apply (γ ^ i).injective
      rw [← hzy, add_assoc, pow_add γ i (k + 1)]; rfl
    exact pinj Γ hΓ γ hγ h1 (k + 1) (Nat.succ_pos k) z
      (hD _ (Γ.pow_mem hγ _) z hz (by rw [hz']; exact hy))
  have hdis : Set.PairwiseDisjoint (↑(Finset.range N)) fun i : ℕ => ⇑(γ ^ i) '' D := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact lt i j h
    · exact (lt j i h).symm
  calc (N : ENNReal) * volume D = ∑ i ∈ Finset.range N, volume (⇑(γ ^ i) '' D) := by simp [hvol]
    _ = volume (⋃ i ∈ Finset.range N, ⇑(γ ^ i) '' D) := (measure_biUnion_finset hdis fun i _ => him i).symm
    _ ≤ _ := by
      apply measure_mono
      intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨i, hi, y, hy, rfl⟩ := hz
      rw [Metric.mem_ball]
      have a1 := dist_triangle ((γ ^ i) y) ((γ ^ i) x) x
      rw [(γ ^ i).dist_eq] at a1
      have a2 := Metric.mem_ball.1 (hb hy)
      have a3 := Finset.single_le_sum (f := fun i => dist ((γ ^ i) x) x) (fun _ _ => dist_nonneg) hi
      linarith

lemma T1 (Γ : Subgroup (Eucl n ≃ᵢ Eucl n)) (hΓ : ActsFreely Γ) (h : Γ ≠ ⊥) (x : Eucl n) :
    Tendsto (fun r : ℝ => quotientBallVolume Γ x r / volume (Metric.ball x r)) atTop (𝓝 0) := by
  obtain ⟨⟨γ, hγ⟩, ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h
  have h1 : γ ≠ 1 := fun h => ha (Subtype.ext h)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε he
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (r := 2 / ε) (by
    exact ENNReal.div_ne_top (by simp) he.ne')
  have hN0 : (N : ENNReal) ≠ 0 := by rintro h0; rw [h0] at hN; exact not_lt_zero hN
  obtain ⟨c, hc, hp⟩ := packing Γ hΓ γ hγ h1 x N
  have hl : Tendsto (fun r : ℝ => (1 + c / r) ^ n) atTop (𝓝 1) := by
    have : Tendsto (fun r : ℝ => c / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (this.const_add 1).pow n
  filter_upwards [hl.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)), eventually_gt_atTop 0] with r hr hr0
  have hb0 : volume (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos _ _ hr0).ne'
  have hbt : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hv : volume (Metric.ball x (r + c)) ≤ 2 * volume (Metric.ball x r) := by
    rw [Measure.addHaar_ball_of_pos _ _ (by linarith), Measure.addHaar_ball_of_pos _ _ hr0, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    have h22 : ∀ a : ℝ, (2 : ENNReal) * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := fun a => by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    rw [h22]
    apply ENNReal.ofReal_le_ofReal
    have : (r + c) = (1 + c / r) * r := by field_simp
    rw [this, mul_pow]
    have hf : Module.finrank ℝ (Eucl n) = n := by simp
    rw [hf]
    exact mul_le_mul_of_nonneg_right hr.le (by positivity)
  have hq := (hp r).trans hv
  rw [ENNReal.div_le_iff hb0 hbt]
  have h2 : 2 ≤ N * ε := by
    have := (ENNReal.div_lt_iff (Or.inl he.ne') (Or.inr (by simp))).1 hN
    exact this.le
  have h3 : (N : ENNReal) * quotientBallVolume Γ x r ≤ N * (ε * volume (Metric.ball x r)) := by
    rw [← mul_assoc]; exact hq.trans (mul_le_mul_left h2 _)
  exact (ENNReal.mul_le_mul_iff_right hN0 (ENNReal.natCast_ne_top N)).1 h3

lemma T2 (Γ : Subgroup (Eucl n ≃ᵢ Eucl n)) (hΓ : ActsFreely Γ) (ε : ℝ) (he : ε < 1) (x : Eucl n)
    (h : ∀ r : ℝ, 0 < r → ENNReal.ofReal (1 - ε) * volume (Metric.ball x r) ≤ quotientBallVolume Γ x r) : Γ = ⊥ := by
  by_contra hne
  have h1 := T1 Γ hΓ hne x
  have hpos : 0 < ENNReal.ofReal (1 - ε) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨r, hr, hr0⟩ := ((h1.eventually (gt_mem_nhds hpos)).and (eventually_gt_atTop 0)).exists
  have hb0 : volume (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos _ _ hr0).ne'
  have hbt : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  exact absurd ((ENNReal.le_div_iff_mul_le (Or.inl hb0) (Or.inl hbt)).2 (h r hr0)) (not_le.2 hr)

end OMA.P_mo_289587_c2

theorem OMA.solution : type_of% @OMA.S_mo_289587_c2.main := by
  intro n Γ hΓ
  exact ⟨fun h x => OMA.P_mo_289587_c2.T1 Γ hΓ h x, fun ε he x h => OMA.P_mo_289587_c2.T2 Γ hΓ ε he x h⟩
