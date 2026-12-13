import OMAStatements.S_mo_322052
import Mathlib
-- Credit: @pankajarm

open Filter Set Topology MeasureTheory

lemma x214h_deriv (L : ℝ) (hL : 0 < L) (u ut : ℝ → ℝ → ℝ)
    (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hut : Continuous (fun p : ℝ × ℝ => ut p.1 p.2))
    (hdt : ∀ t x : ℝ, HasDerivAt (fun s => u s x) (ut t x) t) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ x in (0 : ℝ)..L, u t x) (∫ x in (0 : ℝ)..L, ut t₀ x) t₀ := by
  have hK : IsCompact (Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc (0 : ℝ) L) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hut.continuousOn
  have hcu : ∀ t, Continuous (fun x => u t x) := fun t =>
    hu.comp (continuous_const.prodMk continuous_id)
  have hcut : ∀ t, Continuous (fun x => ut t x) := fun t =>
    hut.comp (continuous_const.prodMk continuous_id)
  have hs : Icc (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => u t x) (F' := fun t x => ut t x) (bound := fun _ => M) hs
    (Eventually.of_forall (fun t => (hcu t).aestronglyMeasurable))
    ((hcu t₀).intervalIntegrable _ _) (hcut t₀).aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · refine Eventually.of_forall (fun x hx t ht => ?_)
    rw [uIoc_of_le hL.le] at hx
    exact hM (t, x) ⟨ht, Ioc_subset_Icc_self hx⟩
  · exact Eventually.of_forall (fun x _ t _ => hdt t x)

lemma x214h_part1 (L : ℝ) (u ux uxx ut : ℝ → ℝ → ℝ) (gR gL : ℝ → ℝ)
    (hL : 0 < L)
    (hu : Continuous (fun p : ℝ × ℝ => u p.1 p.2))
    (hut : Continuous (fun p : ℝ × ℝ => ut p.1 p.2))
    (huxx : ∀ t : ℝ, Continuous (fun x : ℝ => uxx t x))
    (hgR : Continuous gR) (hgL : Continuous gL)
    (hdt : ∀ t x : ℝ, HasDerivAt (fun s => u s x) (ut t x) t)
    (hdx : ∀ t x : ℝ, HasDerivAt (fun y => ux t y) (uxx t x) x)
    (heq : ∀ t x : ℝ, ut t x = uxx t x)
    (h0 : ∀ x : ℝ, u 0 x = 0)
    (hbd : ∀ t : ℝ, ux t L = gR t ∧ ux t 0 = gL t) (t : ℝ) :
    (∫ x in (0 : ℝ)..L, u t x) = ∫ s in (0 : ℝ)..t, (gR s - gL s) := by
  have hD : ∀ s, HasDerivAt (fun t => ∫ x in (0 : ℝ)..L, u t x) (gR s - gL s) s := by
    intro s
    have h := x214h_deriv L hL u ut hu hut hdt s
    have e : (∫ x in (0 : ℝ)..L, ut s x) = gR s - gL s := by
      simp only [heq]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdx s x)
        ((huxx s).intervalIntegrable _ _), (hbd s).1, (hbd s).2]
    rwa [e] at h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
    ((hgR.sub hgL).intervalIntegrable _ _)]
  simp [h0]

theorem OMA.solution : type_of% @OMA.S_mo_322052.main := by
  intro L u ux uxx ut gR gL hL hu hut huxx hgR hgL hdt hdx heq h0 hbd
  have P1 := x214h_part1 L u ux uxx ut gR gL hL hu hut huxx hgR hgL hdt hdx heq h0 hbd
  have hcu : ∀ t, Continuous (fun x => u t x) := fun t =>
    hu.comp (continuous_const.prodMk continuous_id)
  refine ⟨P1, ?_, ?_⟩
  · intro C hC t ht
    rw [← P1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun x => u t x) (C := C) (fun x hx => by
        rw [uIoc_of_le hL.le] at hx
        exact hC t ht x (Ioc_subset_Icc_self hx))
    rw [sub_zero, abs_of_pos hL] at this
    simpa using this
  · intro c hc
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := hc (ε / (2 * L)) (by positivity)
    refine ⟨max T 0, fun t ht => ?_⟩
    rw [← P1, Real.dist_eq]
    have e : (∫ x in (0 : ℝ)..L, u t x) - c * L = ∫ x in (0 : ℝ)..L, (u t x - c) := by
      rw [intervalIntegral.integral_sub ((hcu t).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const]
      simp [mul_comm]
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
      (f := fun x => u t x - c) (C := ε / (2 * L)) (fun x hx => by
        rw [uIoc_of_le hL.le] at hx
        exact hT t (le_trans (le_max_left _ _) ht) x (Ioc_subset_Icc_self hx))
    rw [sub_zero, abs_of_pos hL] at this
    have h2 : ε / (2 * L) * L = ε / 2 := by field_simp
    rw [Real.norm_eq_abs] at this
    linarith
