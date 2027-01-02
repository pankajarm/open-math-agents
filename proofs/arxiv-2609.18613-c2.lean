import OMAStatements.S_arxiv_2609_18613_c2
import Mathlib

namespace CurvComm

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open OMA.S_arxiv_2609_18613_c2

noncomputable def dil {n : ℕ} (α : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => c ^ α i * x i

lemma dil_cont {n : ℕ} (α : Fin n → ℝ) (c : ℝ) : Continuous (dil α c) := by
  unfold dil; fun_prop

lemma dil_dil {n : ℕ} (α : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    dil α c⁻¹ (dil α c x) = x := by
  funext i
  have : c ^ α i ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  simp only [dil, Real.inv_rpow hc.le]
  field_simp

lemma dil_dil' {n : ℕ} (α : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (x : Fin n → ℝ) :
    dil α c (dil α c⁻¹ x) = x := by
  have := dil_dil α (inv_pos.mpr hc) x
  rwa [inv_inv] at this

noncomputable def dilH {n : ℕ} (α : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun := dil α c
  invFun := dil α c⁻¹
  left_inv := dil_dil α hc
  right_inv := dil_dil' α hc
  continuous_toFun := dil_cont α c
  continuous_invFun := dil_cont α c⁻¹

lemma dil_emb {n : ℕ} (α : Fin n → ℝ) {c : ℝ} (hc : 0 < c) : MeasurableEmbedding (dil α c) :=
  (dilH α hc).measurableEmbedding

lemma dil_map {n : ℕ} (α : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ⊤ ∧
      Measure.map (dil α c) (volume : Measure (Fin n → ℝ)) = k • volume := by
  have hdet : Matrix.det (Matrix.diagonal fun i => c ^ α i) ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos hc _).ne'
  refine ⟨ENNReal.ofReal |(Matrix.det (Matrix.diagonal fun i => c ^ α i))⁻¹|, ?_,
    ENNReal.ofReal_ne_top, ?_⟩
  · simpa [Matrix.det_diagonal, Finset.prod_ne_zero_iff] using hdet
  · have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
    have e : (dil α c) = ⇑(Matrix.toLin' (Matrix.diagonal fun i => c ^ α i)) := by
      funext x i
      simp [dil, Matrix.mulVec_diagonal]
    rw [e]; exact h

lemma curve_scale {n : ℕ} (α ε ε' : Fin n → ℝ) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    curve α ε ε' (c * t) = dil α c (curve α ε ε' t) := by
  funext i
  have h : (0 ≤ c * t) ↔ 0 ≤ t := mul_nonneg_iff_of_pos_left hc
  simp only [curve, dil, h, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg t)]
  ring

lemma int_scale (F : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    ∫ t in {t : ℝ | c * δ < |t|}, F t / t = ∫ t in {t : ℝ | δ < |t|}, F (c * t) / t := by
  have m : ∀ d : ℝ, MeasurableSet {t : ℝ | d < |t|} := fun d =>
    measurableSet_lt measurable_const (by fun_prop)
  rw [← integral_indicator (m _), ← integral_indicator (m _)]
  have h := Measure.integral_comp_mul_left
    (Set.indicator {t : ℝ | c * δ < |t|} (fun t => F t / t)) c
  rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul, eq_comm, inv_mul_eq_iff_eq_mul₀ hc.ne'] at h
  rw [h, ← integral_const_mul]
  congr 1
  funext t
  simp only [Set.indicator, Set.mem_ofPred_eq, abs_mul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc]
  split_ifs with h1
  · have := hc.ne'
    by_cases ht : t = 0
    · simp [ht]
    · field_simp
  · simp

/-- Scaling law for the truncated commutator. -/
lemma trunc_scale {n : ℕ} (α ε ε' : Fin n → ℝ) (b f : (Fin n → ℝ) → ℝ) (κ : ℝ) {c : ℝ}
    (hc : 0 < c) (hb : ∀ c : ℝ, 0 < c → ∀ x, b (dil α c x) = c ^ κ * b x) (δ : ℝ)
    (z : Fin n → ℝ) :
    truncComm (curve α ε ε') b (fun x => f (dil α c⁻¹ x)) (c * δ) (dil α c z) =
      c ^ κ * truncComm (curve α ε ε') b f δ z := by
  have hs : ∀ t, dil α c z - curve α ε ε' (c * t) = dil α c (z - curve α ε ε' t) := by
    intro t; rw [curve_scale α ε ε' hc]; funext i; simp [dil, mul_sub]
  unfold truncComm
  rw [int_scale (fun t => f (dil α c⁻¹ (dil α c z - curve α ε ε' t))) hc,
    int_scale (fun t => b (dil α c z - curve α ε ε' t) *
      f (dil α c⁻¹ (dil α c z - curve α ε ε' t))) hc]
  simp only [hs, dil_dil α hc, hb c hc]
  rw [mul_sub, ← integral_const_mul (c ^ κ)]
  congr 1
  · ring
  · congr 1; funext t; ring

lemma norm_scale {n : ℕ} (α : Fin n → ℝ) {c : ℝ} (hc : 0 < c) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ⊤ ∧ ∀ g : (Fin n → ℝ) → ℝ,
      eLpNorm (fun z => g (dil α c z)) p volume = k * eLpNorm g p volume := by
  obtain ⟨k, k0, kt, hk⟩ := dil_map α hc
  refine ⟨k ^ (1 / p).toReal, ?_, ?_, fun g => ?_⟩
  · simp [ENNReal.rpow_eq_zero_iff, k0, kt]
  · exact ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg kt
  · have h := (dil_emb α hc).eLpNorm_map_measure (g := g) (p := p) (μ := volume)
    rw [hk, eLpNorm_smul_measure_of_ne_top hp] at h
    rw [← smul_eq_mul, h]; rfl

lemma curve_cont {n : ℕ} (α ε ε' : Fin n → ℝ) (hα : ∀ i, 0 < α i) :
    Continuous (curve α ε ε') := by
  refine continuous_pi fun i => ?_
  have h : (fun t : ℝ => curve α ε ε' t i) =
      fun t => if 0 ≤ t then ε i * |t| ^ α i else ε' i * |t| ^ α i := by
    funext t; simp only [curve]; split_ifs <;> rfl
  rw [h]
  have hc : Continuous fun t : ℝ => |t| ^ α i :=
    continuous_abs.rpow_const fun _ => Or.inr (hα i).le
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
  intro t ht
  simp [← ht, Real.zero_rpow (hα i).ne']

lemma curve_zero {n : ℕ} (α ε ε' : Fin n → ℝ) (hα : ∀ i, 0 < α i) : curve α ε ε' 0 = 0 := by
  funext i; simp [curve, Real.zero_rpow (hα i).ne']

lemma trunc_meas {n : ℕ} (α ε ε' : Fin n → ℝ) (hα : ∀ i, 0 < α i) (b f : (Fin n → ℝ) → ℝ)
    (hb : Continuous b) (hf : Continuous f) (δ : ℝ) :
    StronglyMeasurable (fun x => truncComm (curve α ε ε') b f δ x) := by
  have hγ := curve_cont α ε ε' hα
  have h : ∀ h : (Fin n → ℝ) → ℝ, Continuous h → StronglyMeasurable
      (fun x => ∫ t in {t : ℝ | δ < |t|}, h (x - curve α ε ε' t) / t) := by
    intro h hh
    refine StronglyMeasurable.integral_prod_right'
      (f := fun q : (Fin n → ℝ) × ℝ => h (q.1 - curve α ε ε' q.2) / q.2) ?_
    have h1 : Continuous fun q : (Fin n → ℝ) × ℝ => h (q.1 - curve α ε ε' q.2) := by fun_prop
    exact (h1.measurable.div measurable_snd).stronglyMeasurable
  exact (hb.stronglyMeasurable.mul (h f hf)).sub (h (fun y => b y * f y) (hb.mul hf))

/-- Boundedness forces every principal value commutator to vanish almost everywhere. -/
lemma zero_of_bounded {n : ℕ} (α ε ε' : Fin n → ℝ) (hα : ∀ i, 0 < α i) (b : (Fin n → ℝ) → ℝ)
    (hbc : Continuous b) (κ : ℝ) (hκ : 0 < κ)
    {p : ℝ≥0∞} (hp1 : p ≠ 0) (hp : p ≠ ⊤)
    (hb : ∀ c : ℝ, 0 < c → ∀ x, b (dil α c x) = c ^ κ * b x)
    (hB : CommBounded (curve α ε ε') p b)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ∀ᵐ x, Tendsto (fun δ => truncComm (curve α ε ε') b f δ x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hB
  obtain ⟨g, hg, hgn⟩ := hC f hf hfc
  have key : ∀ c : ℝ, 0 < c →
      ENNReal.ofReal (c ^ κ) * eLpNorm g p volume ≤ C * eLpNorm f p volume := by
    intro c hc
    have hcκ : 0 < c ^ κ := Real.rpow_pos_of_pos hc _
    obtain ⟨G, hG, hGn⟩ := hC (fun x => f (dil α c⁻¹ x))
      (hf.comp (by unfold dil; fun_prop))
      (hfc.comp_homeomorph (dilH α (inv_pos.mpr hc)))
    obtain ⟨k, k0, kt, hk⟩ := norm_scale α hc hp
    have e1 := hk (fun x => f (dil α c⁻¹ x))
    simp only [dil_dil α hc] at e1
    have hq : Measure.QuasiMeasurePreserving (dil α c) volume volume := by
      obtain ⟨k', _, _, hk'⟩ := dil_map α hc
      refine ⟨(dil_cont α c).measurable, ?_⟩
      rw [hk']; exact Measure.smul_absolutelyContinuous
    have hG' := hq.ae hG
    have e2 : (fun z => G (dil α c z)) =ᵐ[volume] fun z => c ^ κ * g z := by
      filter_upwards [hG', hg] with z h1 h2
      have hm : Tendsto (fun δ : ℝ => c * δ) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : Tendsto (fun δ : ℝ => c * δ) (𝓝 0) (𝓝 (c * 0)) :=
            (continuous_const.mul continuous_id).tendsto 0
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with δ hδ
          exact mul_pos hc hδ
      have h3 := h1.comp hm
      have h4 : Tendsto (fun δ => c ^ κ * truncComm (curve α ε ε') b f δ z) (𝓝[>] 0)
          (𝓝 (c ^ κ * g z)) := h2.const_mul _
      refine tendsto_nhds_unique (h3.congr fun δ => ?_) h4
      exact trunc_scale α ε ε' b f κ hc hb δ z
    have e3 : eLpNorm (fun z => G (dil α c z)) p volume
        = ENNReal.ofReal (c ^ κ) * eLpNorm g p volume := by
      rw [eLpNorm_congr_ae e2]
      have := eLpNorm_const_smul (c ^ κ) g p (volume : Measure (Fin n → ℝ))
      rw [Real.enorm_eq_ofReal hcκ.le] at this
      exact this
    rw [← e3, hk G, e1]
    calc k * eLpNorm G p volume ≤ k * (C * eLpNorm (fun x => f (dil α c⁻¹ x)) p volume) := by gcongr
      _ = _ := by ring
  have hfin : C * eLpNorm f p volume ≠ ⊤ := by
    have : MemLp f p volume := hf.continuous.memLp_of_hasCompactSupport hfc
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top this.eLpNorm_ne_top
  have hz : eLpNorm g p volume = 0 := by
    by_contra h0
    have ht : eLpNorm g p volume ≠ ⊤ := (hgn.trans_lt hfin.lt_top).ne
    set A := (eLpNorm g p volume).toReal
    have hA : 0 < A := ENNReal.toReal_pos h0 ht
    set B := (C * eLpNorm f p volume).toReal
    have h1 : ∀ c : ℝ, 0 < c → c ^ κ * A ≤ B := by
      intro c hc
      have := ENNReal.toReal_mono hfin (key c hc)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _)] at this
    have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
    have hp' : 0 < (B + 1) / A := by positivity
    have := h1 (((B + 1) / A) ^ κ⁻¹) (Real.rpow_pos_of_pos hp' _)
    rw [Real.rpow_inv_rpow hp'.le hκ.ne', div_mul_cancel₀ _ hA.ne'] at this
    linarith
  have hm : AEStronglyMeasurable g (volume : Measure (Fin n → ℝ)) :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[>] 0)
      (fun δ => (trunc_meas α ε ε' hα b f hbc hf.continuous δ).aestronglyMeasurable) hg
  have h0 := (eLpNorm_eq_zero_iff hm hp1).mp hz
  filter_upwards [hg, h0] with x h1 h2
  simpa [h2] using h1

/-- Points of the curve near `γ t₀` have parameters of the same sign, away from zero. -/
lemma same_sign {n : ℕ} (α ε ε' : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hε' : ∀ i, ε' i = 1 ∨ ε' i = -1) (hj : ∃ j, ε j ≠ ε' j)
    (t₀ : ℝ) (h0 : t₀ ≠ 0) :
    ∃ ρ > 0, ∃ η > 0, ∀ t, dist (curve α ε ε' t) (curve α ε ε' t₀) < ρ → η ≤ |t| ∧ 0 < t * t₀ := by
  obtain ⟨j, hj⟩ := hj
  have ha : 0 < |t₀| ^ α j := Real.rpow_pos_of_pos (abs_pos.mpr h0) _
  obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ t : ℝ, |t| < η → |t| ^ α j < |t₀| ^ α j / 2 := by
    have hc : Continuous fun t : ℝ => |t| ^ α j :=
      continuous_abs.rpow_const fun _ => Or.inr (hα j).le
    have := hc.tendsto 0
    simp only [abs_zero, Real.zero_rpow (hα j).ne'] at this
    obtain ⟨η, h1, h2⟩ := Metric.eventually_nhds_iff.mp (this.eventually (gt_mem_nhds (half_pos ha)))
    exact ⟨η, h1, fun t ht => h2 (by simpa using ht)⟩
  refine ⟨|t₀| ^ α j / 2, half_pos ha, η, hη, fun t ht => ?_⟩
  have h1 := (dist_le_pi_dist (curve α ε ε' t) (curve α ε ε' t₀) j).trans_lt ht
  rw [Real.dist_eq, abs_lt] at h1
  have hP : 0 ≤ |t| ^ α j := Real.rpow_nonneg (abs_nonneg t) _
  have hη2 := hη' t
  simp only [curve] at h1
  constructor
  · by_contra hlt
    have h2 := hη2 (not_le.mp hlt)
    split_ifs at h1 <;> rcases hε j with e | e <;> rcases hε' j with e' | e' <;>
      simp only [e, e'] at h1 hj <;> first | (exact absurd rfl hj) | (linarith [h1.1, h1.2])
  · rcases lt_or_gt_of_ne h0 with h | h <;> rcases lt_or_ge t 0 with h' | h'
    · exact mul_pos_of_neg_of_neg h' h
    · exfalso
      rw [if_pos h', if_neg (not_le.mpr h)] at h1
      rcases hε j with e | e <;> rcases hε' j with e' | e' <;>
      simp only [e, e'] at h1 hj <;> first | (exact absurd rfl hj) | (linarith [h1.1, h1.2])
    · exfalso
      rw [if_neg (not_le.mpr h'), if_pos h.le] at h1
      rcases hε j with e | e <;> rcases hε' j with e' | e' <;>
      simp only [e, e'] at h1 hj <;> first | (exact absurd rfl hj) | (linarith [h1.1, h1.2])
    · refine mul_pos (lt_of_le_of_ne h' fun e0 => ?_) h
      subst e0
      have := hη2 (by simpa using hη)
      rcases hε j with e | e <;> simp [e, Real.zero_rpow (hα j).ne', abs_of_pos h, h.le] at h1 <;>
        (have := Real.rpow_pos_of_pos h (α j); linarith [h1.1, h1.2])

lemma curve_bdd {n : ℕ} (α ε ε' : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hε' : ∀ i, ε' i = 1 ∨ ε' i = -1) (j : Fin n) (R : ℝ) (t : ℝ)
    (h : ‖curve α ε ε' t‖ ≤ R) : |t| ≤ (max R 0) ^ (α j)⁻¹ := by
  have h1 := (norm_le_pi_norm (curve α ε ε' t) j).trans h
  have h2 : ‖curve α ε ε' t j‖ = |t| ^ α j := by
    simp only [curve, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    split_ifs <;> rcases hε j with e | e <;> rcases hε' j with e' | e' <;> simp [e, e']
  rw [h2] at h1
  calc |t| = (|t| ^ α j) ^ (α j)⁻¹ := (Real.rpow_rpow_inv (abs_nonneg t) (hα j).ne').symm
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg t) _) (h1.trans (le_max_left _ _))
        (inv_nonneg.mpr (hα j).le)

lemma integ {n : ℕ} (α ε ε' : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hε' : ∀ i, ε' i = 1 ∨ ε' i = -1) (j : Fin n)
    (h : (Fin n → ℝ) → ℝ) (hc : Continuous h) (hs : HasCompactSupport h) (x : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t => h (x - curve α ε ε' t) / t) {t : ℝ | δ < |t|} := by
  have hk : HasCompactSupport (fun t => h (x - curve α ε ε' t)) := by
    obtain ⟨R, hR⟩ := hs.isCompact.isBounded.exists_norm_le
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) ((max (‖x‖ + R) 0) ^ (α j)⁻¹)) ?_
    intro t ht
    have h1 := hR _ (subset_tsupport _ ht)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    refine curve_bdd α ε ε' hα hε hε' j _ t ?_
    calc ‖curve α ε ε' t‖ = ‖x - (x - curve α ε ε' t)‖ := by congr 1; abel
      _ ≤ ‖x‖ + R := (norm_sub_le _ _).trans (by gcongr)
  have hi : Integrable (fun t => h (x - curve α ε ε' t)) :=
    (hc.comp (continuous_const.sub (curve_cont α ε ε' hα))).integrable_of_hasCompactSupport hk
  have m : MeasurableSet {t : ℝ | δ < |t|} := measurableSet_lt measurable_const (by fun_prop)
  refine (hi.integrableOn.mul_bdd (c := δ⁻¹) (g := fun t : ℝ => t⁻¹)
    (by fun_prop) ?_)
  filter_upwards [ae_restrict_mem m] with t ht
  rw [norm_inv, Real.norm_eq_abs]
  exact inv_anti₀ hδ (le_of_lt ht)

/-- The symbol is invariant under translation by the curve. -/
lemma invariant {n : ℕ} (α ε ε' : Fin n → ℝ) (hα : ∀ i, 0 < α i)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hε' : ∀ i, ε' i = 1 ∨ ε' i = -1) (hj : ∃ j, ε j ≠ ε' j)
    (b : (Fin n → ℝ) → ℝ) (hbc : Continuous b)
    (hz : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ᵐ x, Tendsto (fun δ => truncComm (curve α ε ε') b f δ x) (𝓝[>] 0) (𝓝 0))
    (x₀ : Fin n → ℝ) (t₀ : ℝ) : b (x₀ - curve α ε ε' t₀) = b x₀ := by
  by_cases h0 : t₀ = 0
  · rw [h0, curve_zero α ε ε' hα, sub_zero]
  by_contra hne
  set γ := curve α ε ε' with hγ
  have hγc : Continuous γ := curve_cont α ε ε' hα
  set y₀ := x₀ - γ t₀ with hy₀
  set d := b x₀ - b y₀ with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨ρ, hρ, η, hη, hsg⟩ := same_sign α ε ε' hα hε hε' hj t₀ h0
  -- neighbourhoods on which `d * (b x - b y) > 0`
  have hopen : IsOpen {q : (Fin n → ℝ) × (Fin n → ℝ) | 0 < d * (b q.1 - b q.2)} :=
    isOpen_lt continuous_const (by fun_prop)
  obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.mp hopen (x₀, y₀) (mul_self_pos.mpr hd0)
  set r1 := min r (ρ / 2) with hr1
  have hr1p : 0 < r1 := lt_min hr (half_pos hρ)
  let φ : ContDiffBump y₀ := ⟨r1 / 2, r1, half_pos hr1p, half_lt_self hr1p⟩
  have hφ := hz φ φ.contDiff φ.hasCompactSupport
  -- pick a good x in the ball
  obtain ⟨x, hx1, hx2⟩ : ∃ x ∈ Metric.ball x₀ r1,
      Tendsto (fun δ => truncComm γ b φ δ x) (𝓝[>] 0) (𝓝 0) := by
    by_contra hcon
    push Not at hcon
    have : volume (Metric.ball x₀ r1) = 0 :=
      measure_mono_null (fun x hx => hcon x hx) (ae_iff.mp hφ)
    exact (Metric.measure_ball_pos volume x₀ hr1p).ne' this
  have hball : ∀ t, φ (x - γ t) ≠ 0 →
      0 < d * (b x - b (x - γ t)) ∧ η ≤ |t| ∧ 0 < t * t₀ := by
    intro t ht
    have h1 : x - γ t ∈ Metric.ball y₀ r1 := by
      have : x - γ t ∈ Function.support φ := ht
      rwa [φ.support_eq] at this
    constructor
    · suffices hmem : (x, x - γ t) ∈ Metric.ball (x₀, y₀) r from hr' hmem
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le hx1 (min_le_left _ _)) (lt_of_lt_of_le h1 (min_le_left _ _))
    · refine hsg t ?_
      have e : γ t - γ t₀ = (x - x₀) - ((x - γ t) - y₀) := by rw [hy₀]; abel
      rw [dist_eq_norm, e]
      have a1 : ‖x - x₀‖ < ρ / 2 := by
        rw [← dist_eq_norm]; exact lt_of_lt_of_le hx1 (min_le_right _ _)
      have a2 : ‖(x - γ t) - y₀‖ < ρ / 2 := by
        rw [← dist_eq_norm]; exact lt_of_lt_of_le h1 (min_le_right _ _)
      exact (norm_sub_le _ _).trans_lt (by linarith)
  set F : ℝ → ℝ := fun t => d * t₀ * ((b x - b (x - γ t)) * φ (x - γ t) / t) with hF
  have hFnn : ∀ t, 0 ≤ F t := by
    intro t
    by_cases ht : φ (x - γ t) = 0
    · simp [hF, ht]
    · obtain ⟨h1, h2, h3⟩ := hball t ht
      have t0 : t ≠ 0 := by rintro rfl; simp at h3
      have e : F t = (d * (b x - b (x - γ t))) * (t * t₀) * φ (x - γ t) / t ^ 2 := by
        simp only [hF]; field_simp
      rw [e]
      have := φ.nonneg (x := x - γ t)
      positivity
  have hF0 : F t₀ ≠ 0 := by
    have h1 : φ (x - γ t₀) ≠ 0 := by
      have : x - γ t₀ ∈ Function.support φ := by
        rw [φ.support_eq, Metric.mem_ball, dist_eq_norm]
        have : x - γ t₀ - y₀ = x - x₀ := by rw [hy₀]; abel
        rw [this, ← dist_eq_norm]; exact hx1
      exact this
    have h2 := (hball t₀ h1).1
    have h3 : b x - b (x - γ t₀) ≠ 0 := right_ne_zero_of_mul h2.ne'
    exact mul_ne_zero (mul_ne_zero hd0 h0) (div_ne_zero (mul_ne_zero h3 h1) h0)
  have hsmall : ∀ t, |t| < η → F t = 0 := by
    intro t ht
    have : φ (x - γ t) = 0 := by
      by_contra h
      exact absurd (hball t h).2.1 (not_le.mpr ht)
    simp [hF, this]
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      have : F =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hη] with t ht
        exact hsmall t (by simpa using ht)
      exact continuousAt_const.congr this.symm
    · have hφc : Continuous φ := φ.continuous
      have hn : Continuous fun t => (b x - b (x - γ t)) * φ (x - γ t) := by fun_prop
      exact continuousAt_const.mul (hn.continuousAt.div continuousAt_id ht)
  obtain ⟨j, hj⟩ := hj
  have hbφ : Continuous fun y => b y * φ y := hbc.mul φ.continuous
  have hbφs : HasCompactSupport fun y => b y * φ y := φ.hasCompactSupport.mul_left
  have hFs : HasCompactSupport F := by
    obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) ((max (‖x‖ + R) 0) ^ (α j)⁻¹)) ?_
    intro t ht
    have h1' : φ (x - γ t) ≠ 0 := by
      intro h; exact ht (by simp [hF, h])
    have h1 := hR _ (subset_tsupport _ h1')
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    refine curve_bdd α ε ε' hα hε hε' j _ t ?_
    calc ‖curve α ε ε' t‖ = ‖x - (x - γ t)‖ := by congr 1; rw [hγ]; abel
      _ ≤ ‖x‖ + R := (norm_sub_le _ _).trans (by gcongr)
  have hpos : 0 < ∫ t, F t :=
    hFc.integral_pos_of_hasCompactSupport_nonneg_nonzero hFs hFnn hF0
  have hev : ∀ δ, 0 < δ → δ < η → d * t₀ * truncComm γ b φ δ x = ∫ t, F t := by
    intro δ h1 h2
    have i1 := integ α ε ε' hα hε hε' j φ φ.continuous φ.hasCompactSupport x h1
    have i2 := integ α ε ε' hα hε hε' j (fun y => b y * φ y) hbφ hbφs x h1
    have m : MeasurableSet {t : ℝ | δ < |t|} := measurableSet_lt measurable_const (by fun_prop)
    unfold truncComm
    rw [← integral_const_mul, ← integral_sub (i1.const_mul _) i2, ← integral_const_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {t : ℝ | δ < |t|}) (f := F)]
    · refine setIntegral_congr_fun m fun t _ => ?_
      simp only [hF]; ring
    · intro t ht
      exact hsmall t (lt_of_le_of_lt (not_lt.mp ht) h2)
  have hlim : Tendsto (fun δ => d * t₀ * truncComm γ b φ δ x) (𝓝[>] 0) (𝓝 (d * t₀ * 0)) :=
    hx2.const_mul _
  have hlim2 : Tendsto (fun δ => d * t₀ * truncComm γ b φ δ x) (𝓝[>] 0) (𝓝 (∫ t, F t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ
    exact (hev δ hδ.1 hδ.2).symm
  have := tendsto_nhds_unique hlim hlim2
  rw [mul_zero] at this
  linarith

/-- A continuous function invariant under translation by the curve is constant. -/
lemma const_of_invariant {n : ℕ} (α ε ε' : Fin n → ℝ) (hm : StrictMono α) (hα : ∀ i, 0 < α i)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (b : (Fin n → ℝ) → ℝ) (hbc : Continuous b)
    (hi : ∀ x t, b (x - curve α ε ε' t) = b x) (v : Fin n → ℝ) : b v = b 0 := by
  let P : AddSubgroup (Fin n → ℝ) :=
    { carrier := {v | ∀ x, b (x - v) = b x}
      zero_mem' := fun x => by simp
      add_mem' := fun {u v} hu hv x => by rw [← sub_sub, hv, hu]
      neg_mem' := fun {u} hu x => by rw [← hu (x - -u)]; congr 1; abel }
  have hPc : IsClosed (P : Set (Fin n → ℝ)) := by
    have : (P : Set (Fin n → ℝ)) = ⋂ x, {v | b (x - v) = b x} := by
      ext v; simp [P]
    rw [this]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  let D : ℝ → Fin n → ℝ := fun t i => ε i * (α i * t ^ (α i - 1))
  have hderiv : ∀ t, 0 < t → HasDerivAt (curve α ε ε') (D t) t := by
    intro t ht
    rw [hasDerivAt_pi]
    intro i
    have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := α i) (Or.inl ht.ne')).const_mul (ε i)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [curve, hs.le, abs_of_pos hs]
  have hDP : ∀ t, 0 < t → ∀ s : ℝ, s • D t ∈ P := by
    intro t ht s
    by_cases hs : s = 0
    · simp [hs, P.zero_mem]
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp (hderiv t ht)).const_smul s
    have h2 : Tendsto (fun k : ℕ => s * ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
        simpa [one_div] using this
      · filter_upwards with k
        have : ((k : ℝ) + 1) ≠ 0 := by positivity
        exact mul_ne_zero hs (inv_ne_zero this)
    have h3 := h1.comp h2
    refine hPc.mem_of_tendsto h3 (Eventually.of_forall fun k => ?_)
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have e : s • (s * ((k : ℝ) + 1)⁻¹)⁻¹ • (curve α ε ε' (t + s * ((k : ℝ) + 1)⁻¹) - curve α ε ε' t)
        = (k + 1) • (curve α ε ε' (t + s * ((k : ℝ) + 1)⁻¹) - curve α ε ε' t) := by
      rw [smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]
      congr 1
      push_cast
      field_simp
    simp only [Function.comp_apply]
    rw [e]
    exact P.nsmul_mem (P.sub_mem (fun x => hi x _) (fun x => hi x _)) _
  -- the largest linear subspace
  let V : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | ∀ s : ℝ, s • v ∈ P}
      zero_mem' := fun s => by simp [P.zero_mem]
      add_mem' := fun {u v} hu hv s => by rw [smul_add]; exact P.add_mem (hu s) (hv s)
      smul_mem' := fun c v hv s => by rw [smul_smul]; exact hv _ }
  let l : Fin n → ℝ := fun i => (2 : ℝ) ^ (α i - 1)
  have hl : Function.Injective l := by
    intro i j hij
    have := (Real.strictMono_rpow_of_base_gt_one (b := 2) (by norm_num)).injective hij
    exact hm.injective (by linarith)
  let c : Fin n → ℝ := fun i => ε i * α i
  have hc : ∀ i, c i ≠ 0 := fun i => mul_ne_zero (by rcases hε i with h | h <;> simp [h]) (hα i).ne'
  have hpow : ∀ k : ℕ, (fun i => c i * l i ^ k) ∈ V := by
    intro k s
    have : (fun i => c i * l i ^ k) = D (2 ^ k) := by
      funext i
      simp only [c, l, D]
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ)]
      ring
    rw [this]
    exact hDP _ (by positivity) s
  have hpoly : ∀ q : Polynomial ℝ, (fun i => c i * q.eval (l i)) ∈ V := by
    intro q
    have : (fun i => c i * q.eval (l i)) =
        ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • (fun i => c i * l i ^ k) := by
      funext i
      rw [Polynomial.eval_eq_sum_range, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    exact V.sum_mem fun k _ => V.smul_mem _ (hpow k)
  have hv : v ∈ V := by
    have := hpoly (Lagrange.interpolate Finset.univ l (fun i => v i / c i))
    convert this using 1
    funext i
    rw [Lagrange.eval_interpolate_at_node _ hl.injOn (Finset.mem_univ i)]
    field_simp [hc i]
  have h1 := hv 1
  rw [one_smul] at h1
  have h2 := h1 v
  rw [sub_self] at h2
  exact h2.symm

lemma osc_scale {n : ℕ} (α : Fin n → ℝ) (b : (Fin n → ℝ) → ℝ) (κ : ℝ) {c : ℝ}
    (hc : 0 < c) (hb : ∀ c : ℝ, 0 < c → ∀ x, b (dil α c x) = c ^ κ * b x)
    (a : Fin n → ℝ) {l : ℝ} (hl : 0 < l) :
    ⨍ y in box α (dil α c a) (c * l), |b y - ⨍ z in box α (dil α c a) (c * l), b z| =
      c ^ κ * ⨍ y in box α a l, |b y - ⨍ z in box α a l, b z| := by
  have hpre : dil α c ⁻¹' (box α (dil α c a) (c * l)) = box α a l := by
    ext x
    simp only [box, Set.mem_preimage, Set.mem_Icc, Pi.le_def, dil]
    have h : ∀ i, 0 < c ^ α i := fun i => Real.rpow_pos_of_pos hc _
    simp only [Real.mul_rpow hc.le hl.le, ← mul_add, mul_le_mul_iff_right₀ (h _)]
  obtain ⟨k, k0, kt, hk⟩ := dil_map α hc
  have av : ∀ g : (Fin n → ℝ) → ℝ,
      ⨍ y in box α (dil α c a) (c * l), g y = ⨍ y in box α a l, g (dil α c y) := by
    intro g
    have h1 : Measure.map (dil α c) (volume.restrict (box α a l)) =
        k • volume.restrict (box α (dil α c a) (c * l)) := by
      rw [← hpre, ← (dil_emb α hc).restrict_map, hk, Measure.restrict_smul]
    have h2 : ∫ y in box α a l, g (dil α c y) =
        k.toReal * ∫ y in box α (dil α c a) (c * l), g y := by
      rw [← (dil_emb α hc).integral_map, h1, integral_smul_measure, smul_eq_mul]
    have h3 : volume (box α a l) = k * volume (box α (dil α c a) (c * l)) := by
      have := congrArg (fun μ => μ Set.univ) h1
      simpa [(dil_emb α hc).map_apply] using this
    have k' : k.toReal ≠ 0 := (ENNReal.toReal_pos k0 kt).ne'
    rw [setAverage_eq, setAverage_eq, h2, Measure.real, Measure.real, h3, ENNReal.toReal_mul,
      smul_eq_mul, smul_eq_mul]
    field_simp
  rw [av]
  simp only [av, hb c hc]
  have e : ⨍ z in box α a l, c ^ κ * b z = c ^ κ * ⨍ z in box α a l, b z := by
    simp only [setAverage_eq, smul_eq_mul, integral_const_mul]; ring
  rw [e]
  simp only [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hc κ)]
  simp only [setAverage_eq, smul_eq_mul, integral_const_mul]; ring

lemma const_of_bmo {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) (b : (Fin n → ℝ) → ℝ) (κ : ℝ)
    (hκ : 0 < κ) (hbc : Continuous b)
    (hb : ∀ c : ℝ, 0 < c → ∀ x, b (dil α c x) = c ^ κ * b x) (hB : BMOCurve α b)
    (v : Fin n → ℝ) : b v = b 0 := by
  obtain ⟨C, hC⟩ := hB
  -- a box with `0` and `v` in the interior
  obtain ⟨a, l, hl, ha⟩ : ∃ (a : Fin n → ℝ) (l : ℝ), 0 < l ∧
      ∀ i, a i < 0 ∧ a i < v i ∧ 0 < a i + l ^ α i ∧ v i < a i + l ^ α i := by
    have h1 : ∀ i, ∀ᶠ l : ℝ in atTop, 2 * (‖v‖ + 1) < l ^ α i := fun i =>
      (tendsto_rpow_atTop (hα i)).eventually_gt_atTop _
    obtain ⟨l, hl, hl0⟩ := ((eventually_all.mpr h1).and (eventually_gt_atTop 0)).exists
    refine ⟨fun _ => -(‖v‖ + 1), l, hl0, fun i => ?_⟩
    have h2 := abs_le.mp (norm_le_pi_norm v i)
    have h3 := norm_nonneg v
    have h4 := hl i
    refine ⟨by linarith, by linarith [h2.1], by linarith, by linarith [h2.2]⟩
  set Q := box α a l with hQ
  have hQo : Set.pi Set.univ (fun i => Set.Ioo (a i) (a i + l ^ α i)) ⊆ Q := by
    intro x hx
    exact ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩
  have hOo : IsOpen (Set.pi Set.univ (fun i => Set.Ioo (a i) (a i + l ^ α i))) :=
    isOpen_set_pi Set.finite_univ fun i _ => isOpen_Ioo
  have hm0 : 0 < volume Q := lt_of_lt_of_le
    (hOo.measure_pos volume ⟨0, fun i _ => ⟨(ha i).1, (ha i).2.2.1⟩⟩) (measure_mono hQo)
  have hQc : IsCompact Q := isCompact_Icc
  set m := ⨍ z in Q, b z
  have hcont : Continuous fun y => |b y - m| := by fun_prop
  have hosc : ⨍ y in Q, |b y - m| ≤ 0 := by
    by_contra hp
    push Not at hp
    set A := ⨍ y in Q, |b y - m|
    have h1 : ∀ c : ℝ, 0 < c → c ^ κ * A ≤ C := fun c hc => by
      rw [← osc_scale α b κ hc hb a hl]
      exact hC _ _ (mul_pos hc hl)
    have hC0 : 0 ≤ C := (mul_nonneg (Real.rpow_nonneg zero_le_one κ) hp.le).trans (h1 1 one_pos)
    have hp' : 0 < (C + 1) / A := by positivity
    have := h1 (((C + 1) / A) ^ κ⁻¹) (Real.rpow_pos_of_pos hp' _)
    rw [Real.rpow_inv_rpow hp'.le hκ.ne', div_mul_cancel₀ _ hp.ne'] at this
    linarith
  have hint : ∫ y in Q, |b y - m| = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun y => abs_nonneg _)
    rw [setAverage_eq, smul_eq_mul] at hosc
    have : 0 < (volume.real Q)⁻¹ :=
      inv_pos.mpr (ENNReal.toReal_pos hm0.ne' hQc.measure_lt_top.ne)
    nlinarith
  have hae : (fun y => |b y - m|) =ᵐ[volume.restrict Q] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y => abs_nonneg _)
      (hcont.continuousOn.integrableOn_compact hQc)).mp hint
  have heq := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hQo hae) hOo
    hcont.continuousOn continuousOn_const
  have e1 := heq (x := v) fun i _ => ⟨(ha i).2.1, (ha i).2.2.2⟩
  have e2 := heq (x := 0) fun i _ => ⟨(ha i).1, (ha i).2.2.1⟩
  simp only [Pi.zero_apply, abs_eq_zero, sub_eq_zero] at e1 e2
  rw [e1, e2]

end CurvComm

open CurvComm OMA.S_arxiv_2609_18613_c2 MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_18613_c2.main := by
  intro n α ε ε' hα hm hε hε' hj p hp1 hp b κ hbc hκ hb
  have hb0 : b 0 = 0 := by
    have h := hb 2 (by norm_num) 0
    have e : (fun i => (2 : ℝ) ^ α i * (0 : Fin n → ℝ) i) = 0 := by funext i; simp
    rw [e] at h
    have h2 : (1 : ℝ) < 2 ^ κ := Real.one_lt_rpow (by norm_num) hκ
    have : (2 ^ κ - 1) * b 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have h1 : CommBounded (curve α ε ε') p b → ∀ x, b x = 0 := fun hB x => by
    rw [const_of_invariant α ε ε' hm hα hε b hbc
      (fun x t => invariant α ε ε' hα hε hε' hj b hbc
        (zero_of_bounded α ε ε' hα b hbc κ hκ hp0 hp.ne hb hB) x t) x, hb0]
  have h2 : BMOCurve α b → ∀ x, b x = 0 := fun hB x => by
    rw [const_of_bmo α hα b κ hκ hbc hb hB x, hb0]
  have h3 : (∀ x, b x = 0) → CommBounded (curve α ε ε') p b := fun hz =>
    ⟨0, fun f _ _ => ⟨fun _ => 0, by simp [truncComm, hz], by simp⟩⟩
  have h4 : (∀ x, b x = 0) → BMOCurve α b := fun hz =>
    ⟨0, fun a l _ => by simp [hz, average]⟩
  exact ⟨⟨fun h => h4 (h1 h), fun h => h3 (h2 h)⟩, ⟨h1, h3⟩⟩
