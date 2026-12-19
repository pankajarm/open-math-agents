import OMAStatements.S_mo_381910
import Mathlib

-- Credit: @pankajarm

open Set Real Filter Topology
open scoped ContDiff Interval

namespace OMA.X285W2


open OMA.S_mo_381910

lemma rise_zero (a : ℝ) (u : ℝ → ℝ) (x : ℝ) : rise a u 0 x = 0 := by
  simp [rise]

lemma rise_add (a : ℝ) (u : ℝ → ℝ) (hu : Continuous u) (s t x : ℝ) :
    rise a u (s + t) x = rise a u t x + rise a u s (x + a * t) := by
  have hc : Continuous fun τ => u (x + a * τ) := hu.comp (by fun_prop)
  unfold rise
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  congr 1
  have := intervalIntegral.integral_comp_add_right (fun τ => u (x + a * τ)) t (a := 0) (b := s)
  simp only [zero_add] at this
  rw [← this]
  congr 1; ext τ; ring_nf

lemma rise_deriv (a : ℝ) (u : ℝ → ℝ) (hu : Continuous u) (x t : ℝ) :
    HasDerivAt (fun s => rise a u s x) (u (x + a * t)) t := by
  have hc : Continuous fun τ => u (x + a * τ) := hu.comp (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma part2 (a : ℝ) (u : ℝ → ℝ) (hu : Continuous u) (hp : Function.Periodic u (2*π)) :
    Flow (fun z : Unit × (ℝ × ℝ) => (a,u z.2.1))
        (fun t z => (z.2.1+a*t,z.2.2+rise a u t z.2.1)) ∧
      ∀ t, Function.Periodic (rise a u t) (2*π) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro z; simp [rise_zero]
  · intro t s z
    simp only
    rw [rise_add a u hu]
    ext <;> simp <;> ring
  · intro z t
    simp only
    refine HasDerivAt.prodMk ?_ ?_
    · simpa using ((hasDerivAt_id t).const_mul a).const_add z.2.1
    · exact (rise_deriv a u hu z.2.1 t).const_add _
  · intro t x
    unfold rise
    congr 1; ext τ
    rw [show x + 2 * π + a * τ = (x + a * τ) + 2 * π by ring, hp]



open OMA.S_mo_381910

lemma iter_cos (N : ℝ) : ∀ (j : ℕ) (c θ : ℝ),
    iteratedDeriv j (fun x => c * cos (N * x + θ)) =
      fun x => c * N ^ j * cos (N * x + θ + j * (π / 2)) := by
  intro j
  induction j with
  | zero => intro c θ; ext x; simp
  | succ j ih =>
    intro c θ
    rw [iteratedDeriv_succ']
    have hd : deriv (fun x => c * cos (N * x + θ)) = fun x => (c * N) * cos (N * x + (θ + π / 2)) := by
      ext x
      have : HasDerivAt (fun x => c * cos (N * x + θ)) (c * (-sin (N * x + θ) * N)) x := by
        have h1 : HasDerivAt (fun x => N * x + θ) N x := by
          simpa using ((hasDerivAt_id x).const_mul N).add_const θ
        exact (h1.cos).const_mul c
      rw [this.deriv, ← add_assoc, cos_add_pi_div_two]; ring
    rw [hd, ih]
    ext x; push_cast; ring_nf

lemma rise_full (N : ℕ) (hN : 0 < N) (c θ : ℝ) (x : ℝ) :
    rise (2 * π / N) (fun x => c * cos (N * x + θ)) 1 x = 0 := by
  unfold rise
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have key : ∀ s : ℝ, c * cos (N * (x + 2 * π / N * s) + θ) = c * cos (N * x + θ + 2 * π * s) := by
    intro s; congr 2; field_simp; ring
  simp_rw [key]
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s => c * sin (N * x + θ + 2 * π * s) / (2 * π))
      (c * cos (N * x + θ + 2 * π * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s => N * x + θ + 2 * π * s) (2 * π) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * π)).const_add (N * x + θ)
    have := ((h1.sin).const_mul c).div_const (2 * π)
    have h2 : (2:ℝ) * π ≠ 0 := by positivity
    exact this.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp only [mul_one, mul_zero, add_zero]
    rw [sin_add_two_pi]; ring
  · exact (by fun_prop : Continuous fun s => c * cos (N * x + θ + 2 * π * s)).intervalIntegrable _ _

lemma part3 (k : ℕ) : ∀ r > (0:ℝ), ∀ δ > (0:ℝ), ∃ a ∈ Ioo (0:ℝ) δ, ∃ u,
      Small k r a u ∧ |observe k a u - observe k 0 u| ≥ r := by
  intro r hr δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * π / min δ r)
  have hm : 0 < min δ r := lt_min hδ hr
  have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN0
  have ha : 2 * π / N < min δ r := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hm] at hN; linarith
  set c : ℝ := r / (N:ℝ) ^ k with hc
  set θ : ℝ := -(k * (π / 2)) with hθ
  have hcpos : 0 < c := by positivity
  refine ⟨2 * π / N, ⟨by positivity, lt_of_lt_of_le ha (min_le_left _ _)⟩,
    fun x => c * cos (N * x + θ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [abs_of_pos (by positivity)]; exact (lt_of_lt_of_le ha (min_le_right _ _)).le
  · intro x
    simp only
    rw [show (N:ℝ) * (x + 2 * π) + θ = (N * x + θ) + (N : ℕ) * (2 * π) by ring,
      cos_add_nat_mul_two_pi]
  · fun_prop
  · intro j hj x
    rw [iter_cos]
    rw [abs_mul, abs_mul, abs_of_pos hcpos, abs_of_pos (by positivity)]
    calc c * (N:ℝ) ^ j * |cos (↑N * x + θ + ↑j * (π / 2))| ≤ c * (N:ℝ) ^ j * 1 := by
          gcongr; exact abs_cos_le_one _
      _ ≤ c * (N:ℝ) ^ k := by rw [mul_one]; gcongr
      _ = r := by rw [hc]; field_simp
  · have h1 : observe k (2 * π / N) (fun x => c * cos (N * x + θ)) = 0 := by
      unfold observe
      have : rise (2 * π / N) (fun x => c * cos (N * x + θ)) 1 = fun _ => 0 := by
        ext x; exact rise_full N hN0 c θ x
      rw [this]; simp
    have h2 : observe k 0 (fun x => c * cos (N * x + θ)) = r := by
      unfold observe
      have : rise 0 (fun x => c * cos (N * x + θ)) 1 = fun x => c * cos (N * x + θ) := by
        ext x; simp [rise]
      rw [this, iter_cos]
      simp only [mul_zero, zero_add, hθ, neg_add_cancel, cos_zero, mul_one, hc]
      try field_simp
    rw [h1, h2]; simp [abs_of_pos hr]

lemma part4 (k : ℕ) : ¬ FirstOrder k := by
  rintro ⟨L, hL, h⟩
  obtain ⟨δ, hδ, hd⟩ := h (1/4) (by norm_num)
  obtain ⟨a, ha, u, hs, hge⟩ := part3 k (δ / 2) (by positivity) δ hδ
  have hr : δ / 2 ∈ Ioo (0:ℝ) δ := ⟨by positivity, by linarith⟩
  have hs0 : Small k (δ / 2) 0 u := ⟨by simp; positivity, hs.2⟩
  have hsa0 : Small k (δ / 2) a 0 := by
    refine ⟨hs.1, ?_, contDiff_const, ?_⟩
    · intro x; rfl
    · intro j _ x
      have : iteratedDeriv j (0 : ℝ → ℝ) x = 0 := by
        rw [show (0 : ℝ → ℝ) = fun _ => 0 from rfl, iteratedDeriv_const]; split_ifs <;> rfl
      rw [this]; simp; positivity
  have e1 := hd _ hr a u hs
  have e2 := hd _ hr 0 u hs0
  have e3 := hd _ hr a 0 hsa0
  have hobs0 : observe k a 0 = 0 := by
    unfold observe
    have : rise a 0 1 = fun _ => 0 := by ext x; simp [rise]
    rw [this]; simp
  rw [hobs0] at e3
  have hL1 := hL a u
  have hL2 := hL 0 u
  have hL00 : L 0 0 = 0 := by have := hL 0 0; linarith
  rw [hL1] at e1
  rw [abs_le] at e1 e2 e3
  rcases le_abs'.mp hge with h' | h' <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]



section Nem

variable {I : Type} [TopologicalSpace I] [CompactSpace I]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- uniform continuity of a continuous map near a compact set -/
lemma unif_near_compact {Z : Type} [NormedAddCommGroup Z] (F : W → Z) (hF : Continuous F)
    (C : Set W) (hC : IsCompact C) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x ∈ C, ∀ y, dist x y < ρ → dist (F x) (F y) < ε := by
  have := hC.uniformContinuousAt_of_continuousAt F (fun a _ => hF.continuousAt)
    (Metric.dist_mem_uniformity hε)
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_uniformity_dist.mp this
  exact ⟨ρ, hρ, fun x hx y hxy => h hxy hx⟩

/-- pointwise application -/
noncomputable def mulL {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    C(I, W →L[ℝ] Z) →L[ℝ] C(I, W) →L[ℝ] C(I, Z) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(I, W →L[ℝ] Z)) (γ : C(I, W)) => (⟨fun s => A s (γ s), by fun_prop⟩ : C(I, Z)))
      (fun A B γ => by ext s; simp)
      (fun c A γ => by ext s; simp)
      (fun A γ δ => by ext s; simp)
      (fun c A γ => by ext s; simp))
    1 (fun A γ => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro s
      simp only [LinearMap.mk₂_apply, ContinuousMap.coe_mk, one_mul]
      calc ‖A s (γ s)‖ ≤ ‖A s‖ * ‖γ s‖ := (A s).le_opNorm _
        _ ≤ ‖A‖ * ‖γ‖ := by
          gcongr
          · exact A.norm_coe_le_norm s
          · exact γ.norm_coe_le_norm s)

@[simp] lemma mulL_apply {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : C(I, W →L[ℝ] Z)) (γ : C(I, W)) (s : I) : mulL A γ s = A s (γ s) := rfl

lemma norm_mulL_le {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : C(I, W →L[ℝ] Z)) : ‖(mulL A : C(I, W) →L[ℝ] C(I, Z))‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (fun γ => ?_)
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro s
  rw [mulL_apply]
  calc ‖A s (γ s)‖ ≤ ‖A s‖ * ‖γ s‖ := (A s).le_opNorm _
    _ ≤ ‖A‖ * ‖γ‖ := by
      gcongr
      · exact A.norm_coe_le_norm s
      · exact γ.norm_coe_le_norm s

/-- Nemytskii operator -/
def nem {Z : Type} [NormedAddCommGroup Z] (F : W → Z) (hF : Continuous F) (γ : C(I, W)) :
    C(I, Z) := (⟨F, hF⟩ : C(W, Z)).comp γ

@[simp] lemma nem_apply {Z : Type} [NormedAddCommGroup Z] (F : W → Z) (hF : Continuous F)
    (γ : C(I, W)) (s : I) : nem F hF γ s = F (γ s) := rfl

lemma nem_continuous {Z : Type} [NormedAddCommGroup Z] (F : W → Z) (hF : Continuous F) :
    Continuous (nem (I := I) F hF) :=
  ContinuousMap.continuous_postcomp _

lemma nem_hasFDerivAt {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : W → Z) (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F)) (γ : C(I, W)) :
    HasFDerivAt (nem (I := I) F hF.continuous) (mulL (nem (fderiv ℝ F) hF' γ)) γ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨ρ, hρ, hU⟩ := unif_near_compact (fderiv ℝ F) hF' (range γ)
    (isCompact_range γ.continuous) c hc
  have hball : ∀ᶠ h in 𝓝 (0 : C(I, W)), ‖h‖ < ρ := by
    have := Metric.ball_mem_nhds (0 : C(I, W)) hρ
    filter_upwards [this] with h hh
    simpa using hh
  filter_upwards [hball] with h hh
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro s
  simp only [ContinuousMap.sub_apply, nem_apply, ContinuousMap.add_apply, mulL_apply]
  have hs : ‖h s‖ < ρ := lt_of_le_of_lt (h.norm_coe_le_norm s) hh
  have key := (convex_ball (γ s) ρ).norm_image_sub_le_of_norm_fderiv_le'
    (f := F) (φ := fderiv ℝ F (γ s)) (C := c) (x := γ s) (y := γ s + h s)
    (fun x _ => hF x) (fun x hx => by
      have := hU (γ s) (mem_range_self s) x (by rw [dist_comm]; exact hx)
      rw [dist_eq_norm] at this
      rw [norm_sub_rev]; exact this.le)
    (Metric.mem_ball_self hρ) (by simpa using hs)
  simp only [add_sub_cancel_left] at key
  calc _ ≤ c * ‖h s‖ := key
    _ ≤ c * ‖h‖ := by gcongr; exact h.norm_coe_le_norm s

lemma nem_contDiff : ∀ (n : ℕ) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (F : W → Z) (hF : ContDiff ℝ n F) (hc : Continuous F),
    ContDiff ℝ n (nem (I := I) F hc) := by
  intro n
  induction n with
  | zero =>
    intro Z _ _ F hF hc
    rw [Nat.cast_zero, contDiff_zero]
    exact nem_continuous _ _
  | succ n ih =>
    intro Z _ _ F hF hc
    have hF1 : ContDiff ℝ (n + 1) F := by exact_mod_cast hF
    rw [contDiff_succ_iff_fderiv] at hF1
    obtain ⟨hd, -, hn⟩ := hF1
    have hcont : Continuous (fderiv ℝ F) := hn.continuous
    have hD : ∀ γ, HasFDerivAt (nem (I := I) F hc)
        (mulL (nem (fderiv ℝ F) hcont γ)) γ := nem_hasFDerivAt F hd hcont
    have : ContDiff ℝ ((n : ℕ∞ω) + 1) (nem (I := I) F hc) := by
      rw [contDiff_succ_iff_fderiv]
      refine ⟨fun γ => (hD γ).differentiableAt, by simp, ?_⟩
      have he : fderiv ℝ (nem (I := I) F hc) =
          fun γ => mulL (nem (fderiv ℝ F) hcont γ) := by
        ext1 γ; exact (hD γ).fderiv
      rw [he]
      exact mulL.contDiff.comp (ih (fderiv ℝ F) hn hcont)
    exact_mod_cast this

end Nem


section Ops

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def constL (I : Type) [TopologicalSpace I] [CompactSpace I] :
    W →L[ℝ] C(I, W) :=
  LinearMap.mkContinuous
    { toFun := fun w => ContinuousMap.const I w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun w => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro s; exact le_of_eq (by rw [one_mul]; rfl))

@[simp] lemma constL_apply (I : Type) [TopologicalSpace I] [CompactSpace I] (w : W) (s : I) :
    constL I w s = w := rfl

noncomputable def primJ {T : ℝ} (hT : 0 ≤ T) : C(Icc (0:ℝ) T, W) →L[ℝ] C(Icc (0:ℝ) T, W) :=
  LinearMap.mkContinuous
    { toFun := fun γ => ⟨fun s => ∫ τ in (0:ℝ)..(s:ℝ), (ContinuousMap.IccExtend hT γ) τ,
        (intervalIntegral.continuous_primitive
          (fun a b => (ContinuousMap.continuous _).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun γ δ => by
        ext s
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        rw [← intervalIntegral.integral_add
          ((ContinuousMap.continuous _).intervalIntegrable _ _)
          ((ContinuousMap.continuous _).intervalIntegrable _ _)]
        congr 1
      map_smul' := fun c γ => by
        ext s
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, RingHom.id_apply]
        rw [← intervalIntegral.integral_smul]
        congr 1 }
    T (fun γ => by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro s
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have h1 : ∀ x ∈ Set.uIoc (0:ℝ) s, ‖(ContinuousMap.IccExtend hT γ) x‖ ≤ ‖γ‖ := by
        intro x _
        simp only [ContinuousMap.coe_IccExtend, Set.IccExtend]
        exact γ.norm_coe_le_norm _
      have := intervalIntegral.norm_integral_le_of_norm_le_const h1
      have hs : |(s:ℝ) - 0| ≤ T := by
        rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2
      calc _ ≤ ‖γ‖ * |(s:ℝ) - 0| := this
        _ ≤ ‖γ‖ * T := by gcongr
        _ = T * ‖γ‖ := by ring)

lemma primJ_apply {T : ℝ} (hT : 0 ≤ T) (γ : C(Icc (0:ℝ) T, W)) (s : Icc (0:ℝ) T) :
    primJ hT γ s = ∫ τ in (0:ℝ)..(s:ℝ), (ContinuousMap.IccExtend hT γ) τ := rfl

lemma norm_primJ_le {T : ℝ} (hT : 0 ≤ T) : ‖(primJ hT : C(Icc (0:ℝ) T, W) →L[ℝ] _)‖ ≤ T :=
  LinearMap.mkContinuous_norm_le _ hT _

end Ops


section FlowLemmas

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def IsFlowA (F : W → W) (Φ : ℝ → W → W) : Prop :=
  (∀ w, Φ 0 w = w) ∧ (∀ s t w, Φ (s + t) w = Φ s (Φ t w)) ∧
    ∀ w t, HasDerivAt (fun s => Φ s w) (F (Φ t w)) t

lemma IsFlowA.cont {F : W → W} {Φ : ℝ → W → W} (h : IsFlowA F Φ) (w : W) :
    Continuous fun s => Φ s w :=
  continuous_iff_continuousAt.mpr fun t => (h.2.2 w t).continuousAt

lemma bootstrap (h : ℝ → ℝ) (hc : Continuous h) (T ρ c : ℝ) (hcρ : c < ρ) (h0 : h 0 < ρ)
    (hyp : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, h s < ρ) → h t ≤ c) :
    ∀ t ∈ Icc 0 T, h t ≤ c := by
  set A := Icc 0 T ∩ {t | ρ ≤ h t} with hA
  have hAc : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hc)
  rcases A.eq_empty_or_nonempty with hE | hne
  · intro t ht
    apply hyp t ht
    intro s hs
    by_contra hcon
    have : s ∈ A := ⟨⟨hs.1, hs.2.trans ht.2⟩, not_lt.mp hcon⟩
    rw [hE] at this; exact this
  · exfalso
    have hmem := hAc.sInf_mem hne
    set t1 := sInf A
    have hbelow : ∀ s ∈ Icc 0 T, s < t1 → h s < ρ := by
      intro s hs hlt
      by_contra hcon
      have : s ∈ A := ⟨hs, not_lt.mp hcon⟩
      exact absurd (csInf_le hAc.bddBelow this) (not_le.mpr hlt)
    rcases eq_or_lt_of_le hmem.1.1 with h1 | h1
    · rw [← h1] at hmem; exact absurd hmem.2 (not_le.mpr h0)
    · have hle : h t1 ≤ c := by
        have ht : Filter.Tendsto h (𝓝[<] t1) (𝓝 (h t1)) :=
          hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsLT h1] with t ht'
        have htI : t ∈ Icc 0 T := ⟨ht'.1.le, ht'.2.le.trans hmem.1.2⟩
        apply hyp t htI
        intro s hs
        exact hbelow s ⟨hs.1, hs.2.trans htI.2⟩ (lt_of_le_of_lt hs.2 ht'.2)
      have h2 : ρ ≤ h t1 := hmem.2
      linarith

lemma flow_gronwall {F : W → W} {Φ : ℝ → W → W} (hF : ContDiff ℝ 1 F) (h : IsFlowA F Φ)
    (T : ℝ) (hT : 0 ≤ T) (w0 : W) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ w, dist w w0 < δ → ∀ s ∈ Icc 0 T, dist (Φ s w) (Φ s w0) < ε := by
  have hDF : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hdiff : Differentiable ℝ F := hF.differentiable one_ne_zero
  set C := (fun s => Φ s w0) '' Icc 0 T
  have hC : IsCompact C := isCompact_Icc.image (h.cont w0)
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hDF.continuousOn
  obtain ⟨ρ, hρ, hU⟩ := unif_near_compact (fderiv ℝ F) hDF C hC 1 one_pos
  set K : NNReal := ⟨max M 0 + 1, by positivity⟩ with hK
  have hLip : ∀ t ∈ Icc 0 T, LipschitzOnWith K F (Metric.ball (Φ t w0) ρ) := by
    intro t ht
    apply (convex_ball _ _).lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hdiff x)
    intro x hx
    rw [← NNReal.coe_le_coe, coe_nnnorm, hK]
    show ‖fderiv ℝ F x‖ ≤ max M 0 + 1
    have h1 := hU (Φ t w0) ⟨t, ht, rfl⟩ x (by rw [dist_comm]; exact hx)
    have h2 := hM (Φ t w0) ⟨t, ht, rfl⟩
    rw [dist_eq_norm] at h1
    have := norm_sub_norm_le (fderiv ℝ F x) (fderiv ℝ F (Φ t w0))
    rw [norm_sub_rev] at h1
    have := le_max_left M 0
    linarith
  set E := Real.exp ((K:ℝ) * T) with hE
  have hEpos : 0 < E := Real.exp_pos _
  refine ⟨min ρ ε / E, by positivity, ?_⟩
  intro w hw
  set d := dist w w0
  have hdE : d * E < min ρ ε := by rwa [lt_div_iff₀ hEpos] at hw
  have hbnd : ∀ t ∈ Icc 0 T, dist (Φ t w) (Φ t w0) ≤ d * E := by
    apply bootstrap (fun s => dist (Φ s w) (Φ s w0))
      ((h.cont w).dist (h.cont w0)) T ρ (d * E) (lt_of_lt_of_le hdE (min_le_left _ _))
    · simp only [h.1]
      have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
      have : d ≤ d * E := le_mul_of_one_le_right dist_nonneg hE1
      exact lt_of_le_of_lt this (lt_of_lt_of_le hdE (min_le_left _ _))
    · intro t ht hball
      have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => F)
        (s := fun τ => Metric.ball (Φ τ w0) ρ) (K := K) (a := 0) (b := t)
        (f := fun s => Φ s w) (g := fun s => Φ s w0) (δ := d)
        (fun τ hτ => hLip τ ⟨hτ.1, hτ.2.le.trans ht.2⟩)
        (h.cont w).continuousOn (fun τ _ => (h.2.2 w τ).hasDerivWithinAt)
        (fun τ hτ => hball τ ⟨hτ.1, hτ.2.le⟩)
        (h.cont w0).continuousOn (fun τ _ => (h.2.2 w0 τ).hasDerivWithinAt)
        (fun τ _ => Metric.mem_ball_self hρ)
        (by simp only [h.1]; exact le_rfl) t ⟨ht.1, le_rfl⟩
      refine this.trans ?_
      gcongr
      rw [hE, sub_zero]
      gcongr
      exact ht.2
  intro s hs
  exact lt_of_le_of_lt (hbnd s hs) (lt_of_lt_of_le hdE (min_le_right _ _))

end FlowLemmas


section Local

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

lemma flow_integral_eq {F : W → W} {Φ : ℝ → W → W} (hFc : Continuous F) (h : IsFlowA F Φ)
    {T : ℝ} (hT : 0 ≤ T) (w : W) (s : Icc (0:ℝ) T) (γ : C(Icc (0:ℝ) T, W))
    (hγ : ∀ τ : Icc (0:ℝ) T, γ τ = Φ τ w) :
    ∫ τ in (0:ℝ)..(s:ℝ), (ContinuousMap.IccExtend hT (nem F hFc γ)) τ = Φ s w - w := by
  have hcongr : EqOn (fun τ => (ContinuousMap.IccExtend hT (nem F hFc γ)) τ)
      (fun τ => F (Φ τ w)) (uIcc (0:ℝ) s) := by
    intro τ hτ
    rw [uIcc_of_le s.2.1] at hτ
    have hτ' : τ ∈ Icc (0:ℝ) T := ⟨hτ.1, hτ.2.trans s.2.2⟩
    simp only [ContinuousMap.coe_IccExtend, Set.IccExtend_of_mem hT _ hτ', nem_apply, hγ]
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : Continuous fun τ => F (Φ τ w) := hFc.comp (h.cont w)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => h.2.2 w τ)
    (hcont.intervalIntegrable _ _), h.1]

def flowCurve {F : W → W} {Φ : ℝ → W → W} (h : IsFlowA F Φ) (T : ℝ) (w : W) :
    C(Icc (0:ℝ) T, W) :=
  ⟨fun s => Φ s w, (h.cont w).comp continuous_subtype_val⟩

@[simp] lemma flowCurve_apply {F : W → W} {Φ : ℝ → W → W} (h : IsFlowA F Φ) (T : ℝ) (w : W)
    (s : Icc (0:ℝ) T) : flowCurve h T w s = Φ s w := rfl

noncomputable def implEq (F : W → W) (hFc : Continuous F) {T : ℝ} (hT : 0 ≤ T)
    (z : W × C(Icc (0:ℝ) T, W)) : C(Icc (0:ℝ) T, W) :=
  z.2 - constL _ z.1 - primJ hT (nem F hFc z.2)

theorem flow_local {F : W → W} {Φ : ℝ → W → W} (k : ℕ) (hk : 1 ≤ k) (hF : ContDiff ℝ k F)
    (h : IsFlowA F Φ) (p : W) (T M : ℝ) (hT : 0 ≤ T)
    (hM : ∀ s ∈ Icc 0 T, ‖fderiv ℝ F (Φ s p)‖ ≤ M) (hTM : T * M < 1) :
    ∀ s ∈ Icc 0 T, ContDiffAt ℝ k (Φ s) p := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast hk)
  have hFc : Continuous F := hF.continuous
  have hDF : Continuous (fderiv ℝ F) := hF1.continuous_fderiv one_ne_zero
  have hdiff : Differentiable ℝ F := hF1.differentiable one_ne_zero
  have hfI0 : ∀ w, implEq F hFc hT (w, flowCurve h T w) = 0 := by
    intro w; ext s
    simp only [implEq, ContinuousMap.sub_apply, constL_apply, primJ_apply,
      ContinuousMap.zero_apply]
    rw [flow_integral_eq hFc h hT w s (flowCurve h T w) (fun τ => rfl)]
    simp
  have hcd : ContDiff ℝ k (implEq F hFc hT) :=
    (contDiff_snd.sub ((constL _).contDiff.comp contDiff_fst)).sub
      ((primJ hT).contDiff.comp ((nem_contDiff k F hF hFc).comp contDiff_snd))
  have hder : HasFDerivAt (implEq F hFc hT) (ContinuousLinearMap.snd ℝ W _ -
      (constL _).comp (ContinuousLinearMap.fst ℝ W _) -
      (primJ hT).comp ((mulL (nem (fderiv ℝ F) hDF (flowCurve h T p))).comp
        (ContinuousLinearMap.snd ℝ W _))) (p, flowCurve h T p) := by
    have h1 : HasFDerivAt (nem F hFc) (mulL (nem (fderiv ℝ F) hDF (flowCurve h T p)))
        (flowCurve h T p) :=
      nem_hasFDerivAt (I := Icc (0:ℝ) T) F hdiff hDF (flowCurve h T p)
    have hs : HasFDerivAt (fun z : W × C(Icc (0:ℝ) T, W) => z.2)
        (ContinuousLinearMap.snd ℝ W C(Icc (0:ℝ) T, W)) (p, flowCurve h T p) := hasFDerivAt_snd
    have hf : HasFDerivAt (fun z : W × C(Icc (0:ℝ) T, W) => z.1)
        (ContinuousLinearMap.fst ℝ W C(Icc (0:ℝ) T, W)) (p, flowCurve h T p) := hasFDerivAt_fst
    have h2 := (constL (Icc (0:ℝ) T) : W →L[ℝ] _).hasFDerivAt.comp (p, flowCurve h T p) hf
    have h3 := (primJ hT : C(Icc (0:ℝ) T, W) →L[ℝ] _).hasFDerivAt.comp (p, flowCurve h T p)
      (h1.comp (p, flowCurve h T p) hs)
    exact (hs.sub h2).sub h3
  have hB : ‖(primJ hT).comp (mulL (nem (fderiv ℝ F) hDF (flowCurve h T p)))‖ < 1 := by
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hT⟩)
    have hA' : ‖nem (fderiv ℝ F) hDF (flowCurve h T p)‖ ≤ M := by
      rw [ContinuousMap.norm_le _ hM0]
      intro s; exact hM s s.2
    calc _ ≤ ‖(primJ hT : C(Icc (0:ℝ) T, W) →L[ℝ] _)‖ *
          ‖(mulL (nem (fderiv ℝ F) hDF (flowCurve h T p)) : C(Icc (0:ℝ) T, W) →L[ℝ] _)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ T * M := mul_le_mul (norm_primJ_le hT) ((norm_mulL_le _).trans hA')
          (by positivity) hT
      _ < 1 := hTM
  have hinv : (fderiv ℝ (implEq F hFc hT) (p, flowCurve h T p) ∘L
      ContinuousLinearMap.inr ℝ W _).IsInvertible := by
    rw [hder.fderiv]
    have : (ContinuousLinearMap.snd ℝ W _ -
        (constL _).comp (ContinuousLinearMap.fst ℝ W _) -
        (primJ hT).comp ((mulL (nem (fderiv ℝ F) hDF (flowCurve h T p))).comp
          (ContinuousLinearMap.snd ℝ W _))) ∘L
          ContinuousLinearMap.inr ℝ W (C(Icc (0:ℝ) T, W)) =
        1 - (primJ hT).comp (mulL (nem (fderiv ℝ F) hDF (flowCurve h T p))) := by
      ext γ s
      simp
    rw [this]
    let U := Units.oneSub (R := C(Icc (0:ℝ) T, W) →L[ℝ] C(Icc (0:ℝ) T, W)) _ hB
    refine ⟨ContinuousLinearEquiv.unitsEquiv ℝ _ U, ?_⟩
    ext x
    simp [U]
  have pn : ((k : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have cdf : ContDiffAt ℝ k (implEq F hFc hT) (p, flowCurve h T p) := hcd.contDiffAt
  have hψ := cdf.contDiffAt_implicitFunction pn hinv
  have hev := cdf.eventually_apply_eq_iff_implicitFunction pn hinv
  have hΓ : ContinuousAt (flowCurve h T) p := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := flow_gronwall hF1 h T hT p (ε/2) (by positivity)
    refine ⟨δ, hδ, fun w hw => ?_⟩
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).mpr
      fun s => (hd w hw s s.2).le) (by linarith)
  have htend : Tendsto (fun w => (w, flowCurve h T w)) (𝓝 p) (𝓝 (p, flowCurve h T p)) :=
    (continuousAt_id.prodMk hΓ).tendsto
  have hev2 : ∀ᶠ w in 𝓝 p, cdf.implicitFunction pn hinv w = flowCurve h T w := by
    filter_upwards [htend.eventually hev] with w hw
    exact hw.mp (by rw [hfI0 w, hfI0 p])
  intro s hs
  have : Φ s =ᶠ[𝓝 p] (ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc (0:ℝ) T)) ∘
      (cdf.implicitFunction pn hinv) := by
    filter_upwards [hev2] with w hw
    simp only [Function.comp_apply]
    rw [hw]; rfl
  exact (((ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc (0:ℝ) T)).contDiff.contDiffAt).comp p
    hψ).congr_of_eventuallyEq this

end Local


section Glue

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

theorem flow_fwd {F : W → W} {Φ : ℝ → W → W} (k : ℕ) (hk : 1 ≤ k) (hF : ContDiff ℝ k F)
    (h : IsFlowA F Φ) (t : ℝ) (ht : 0 ≤ t) : ContDiff ℝ k (Φ t) := by
  rw [contDiff_iff_contDiffAt]
  intro w0
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast hk)
  have hDF : Continuous (fderiv ℝ F) := hF1.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t + 1)).image (h.cont w0)
    |>.exists_bound_of_continuousOn hDF.continuousOn
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set T := 1 / (M' + 1) with hTdef
  have hTpos : 0 < T := by positivity
  have hTM : T * M' < 1 := by
    rw [hTdef, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (t / T)
  have hnpos : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
  set hs := t / n with hhs
  have hs0 : 0 ≤ hs := by positivity
  have hsT : hs ≤ T := by
    rw [hhs, div_le_iff₀ hnpos]
    rw [div_lt_iff₀ hTpos] at hn; linarith
  have hnhs : (n:ℝ) * hs = t := by rw [hhs]; field_simp
  have key : ∀ j : ℕ, j ≤ n → ContDiffAt ℝ k (Φ (j * hs)) w0 := by
    intro j
    induction j with
    | zero =>
      intro _
      have : Φ ((0:ℕ) * hs) = id := by funext w; simp [h.1]
      rw [this]; exact contDiffAt_id
    | succ j ih =>
      intro hj
      have hj' : j ≤ n := by omega
      have he : Φ (((j + 1 : ℕ) : ℝ) * hs) = Φ hs ∘ Φ (j * hs) := by
        funext w
        rw [Function.comp_apply, ← h.2.1]
        congr 1; push_cast; ring
      rw [he]
      refine ContDiffAt.comp w0 ?_ (ih hj')
      refine flow_local k hk hF h (Φ (j * hs) w0) hs M' hs0 ?_ ?_ hs ⟨hs0, le_rfl⟩
      · intro s hsI
        rw [← h.2.1]
        refine (hM _ ⟨s + j * hs, ⟨add_nonneg hsI.1 (by positivity), ?_⟩, rfl⟩).trans (le_max_left _ _)
        have : ((j:ℝ) + 1) * hs ≤ n * hs := by
          gcongr; exact_mod_cast hj
        nlinarith [hsI.2]
      · calc hs * M' ≤ T * M' := by gcongr
          _ < 1 := hTM
  have := key n le_rfl
  rwa [hnhs] at this

lemma IsFlowA.neg {F : W → W} {Φ : ℝ → W → W} (h : IsFlowA F Φ) :
    IsFlowA (-F) (fun s => Φ (-s)) := by
  refine ⟨fun w => by simp [h.1], fun s t w => by simp only [neg_add]; exact h.2.1 _ _ _, ?_⟩
  intro w t
  have := (h.2.2 w (-t)).scomp t (hasDerivAt_neg t)
  simp only [neg_one_smul] at this
  exact this

theorem flow_all {F : W → W} {Φ : ℝ → W → W} (k : ℕ) (hk : 1 ≤ k) (hF : ContDiff ℝ k F)
    (h : IsFlowA F Φ) (t : ℝ) : ContDiff ℝ k (Φ t) := by
  rcases le_or_gt 0 t with ht | ht
  · exact flow_fwd k hk hF h t ht
  · have := flow_fwd k hk hF.neg h.neg (-t) (by linarith)
    simpa using this

end Glue

section Param

theorem param_contDiff {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (hk : 1 ≤ k) (b : V × E → E) (g : ℝ → V × E → E) (hb : ContDiff ℝ k b)
    (hg : (∀ z, g 0 z = z.2) ∧ (∀ t s z, g (s+t) z = g s (z.1,g t z)) ∧
      ∀ z t, HasDerivAt (fun s => g s z) (b (z.1,g t z)) t) (t : ℝ) :
    ContDiff ℝ k (g t) := by
  have hflow : IsFlowA (fun z : V × E => ((0:V), b z)) (fun s z => (z.1, g s z)) := by
    refine ⟨fun w => by simp [hg.1], fun s t w => by simp [hg.2.1 t s w], ?_⟩
    intro w t
    exact (hasDerivAt_const t w.1).prodMk (hg.2.2 w t)
  have := flow_all k hk (contDiff_const.prodMk hb) hflow t
  exact contDiff_snd.comp this

theorem unif_part {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (G : V × E → E) (hG : ContDiff ℝ k G) :
    ∀ (K : Set E), IsCompact K → ∀ p : V, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
          ∀ q : V, ‖q-p‖ < δ → ∀ j ≤ k, ∀ x ∈ K,
            ‖iteratedFDeriv ℝ j (fun y => G (q,y)) x -
              iteratedFDeriv ℝ j (fun y => G (p,y)) x‖ < ε := by
  intro K hK p ε hε
  have hform : ∀ j ≤ k, ∀ q : V, ∀ x : E, iteratedFDeriv ℝ j (fun y => G (q,y)) x =
      (iteratedFDeriv ℝ j G (q, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ V E) := by
    intro j hj q x
    have e1 : (fun y => G (q, y)) =
        (fun z => G ((q, 0) + z)) ∘ (ContinuousLinearMap.inr ℝ V E) := by
      funext y; simp
    rw [e1, ContinuousLinearMap.iteratedFDeriv_comp_right _ _ _ (n := k)]
    · rw [iteratedFDeriv_comp_add_left]; simp
    · exact_mod_cast hj
    · exact hG.comp (contDiff_const.add contDiff_id)
  have hev : ∀ j ∈ {j : ℕ | j ≤ k}, ∀ᶠ q in 𝓝 p, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y => G (q,y)) x -
        iteratedFDeriv ℝ j (fun y => G (p,y)) x‖ < ε := by
    intro j hj
    have hHc : Continuous fun z : V × E =>
        (iteratedFDeriv ℝ j G z).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ V E) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ : Fin j => ContinuousLinearMap.inr ℝ V E)).continuous.comp
        (hG.continuous_iteratedFDeriv (by exact_mod_cast hj))
    obtain ⟨ρ, hρ, hU⟩ := unif_near_compact _ hHc ((fun x => (p, x)) '' K)
      (hK.image (by fun_prop)) ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨ρ, hρ, fun q hq x hx => ?_⟩
    rw [hform j hj q x, hform j hj p x, ← dist_eq_norm, dist_comm]
    refine hU (p, x) ⟨x, hx, rfl⟩ (q, x) ?_
    rw [Prod.dist_eq, dist_self, dist_comm]
    simpa using hq
  have := (Filter.eventually_all_finite (Set.finite_le_nat k)).mpr hev
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp this
  refine ⟨δ, hδ, fun q hq j hj x hx => hd (by rw [dist_eq_norm]; exact hq) j hj x hx⟩

end Param


end OMA.X285W2

theorem OMA.solution : type_of% @OMA.S_mo_381910.main := by
  intro k hk
  refine ⟨fun V E _ _ _ _ _ _ b g hb hg t =>
    ⟨OMA.X285W2.param_contDiff k hk b g hb hg t,
     OMA.X285W2.unif_part k (g t) (OMA.X285W2.param_contDiff k hk b g hb hg t)⟩,
    fun a u hu hp => OMA.X285W2.part2 a u hu hp, OMA.X285W2.part3 k, OMA.X285W2.part4 k⟩
