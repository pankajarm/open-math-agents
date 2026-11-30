import OMAStatements.S_mo_509427
import Mathlib

namespace OMA.S_mo_509427.Proof

open OMA.S_mo_509427 MeasureTheory Filter Topology

private lemma extendZero_apply {U : Set ℂ} (f : C(U, ℂ)) {z : ℂ} (hz : z ∈ U) :
    extendZero U f z = f ⟨z, hz⟩ := by
  simp [extendZero, hz]

private lemma isHolomorphic_of_mem_L {U : Set ℂ} (hU : IsOpen U) :
    ∀ {n : ℕ} {f : C(U, ℂ)}, f ∈ L U n → IsHolomorphic U f
  | 0, _, hf => hf
  | n + 1, g, ⟨f, hf, hfg⟩ => by
    have hfH : IsHolomorphic U f := isHolomorphic_of_mem_L hU hf
    have hd : DifferentiableOn ℂ (deriv (extendZero U f)) U := hfH.deriv hU
    refine hd.congr fun z hz => ?_
    rw [extendZero_apply g hz, ← hfg ⟨z, hz⟩]

private lemma contourIntegral_eq_of_eqOn {U : Set ℂ} {p : Polynomial ℂ}
    {f : C(U, ℂ)} {γ : ℝ → ℂ} (hγU : ∀ t, γ t ∈ U)
    {g : ℂ → ℂ} (hg : ∀ z ∈ U, g z = extendZero U f z) :
    contourIntegral U p f γ =
      ∫ t in (0 : ℝ)..1, p.eval (γ t) * g (γ t) * deriv γ t := by
  unfold contourIntegral
  congr 1
  ext t
  rw [hg (γ t) (hγU t)]

/-- A `C^∞` path in `U` from `z` to `w` that is constant `z` on `(-∞, 0]` and `w` on `[1, ∞)`. -/
private def FlatPath (U : Set ℂ) (z w : ℂ) (γ : ℝ → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) γ ∧ (∀ t, γ t ∈ U) ∧ (∀ t ≤ 0, γ t = z) ∧ (∀ t ≥ 1, γ t = w)

private lemma flatPath_refl {U : Set ℂ} {z : ℂ} (hz : z ∈ U) :
    FlatPath U z z (fun _ => z) :=
  ⟨contDiff_const, fun _ => hz, fun _ _ => rfl, fun _ _ => rfl⟩

private lemma flatPath_symm {U : Set ℂ} {z w : ℂ} {γ : ℝ → ℂ} (h : FlatPath U z w γ) :
    FlatPath U w z (fun t => γ (1 - t)) := by
  refine ⟨h.1.comp (contDiff_const.sub contDiff_id), fun t => h.2.1 (1 - t), ?_, ?_⟩
  · intro t ht
    exact h.2.2.2 (1 - t) (by linarith)
  · intro t ht
    exact h.2.2.1 (1 - t) (by linarith)

private noncomputable def concatPath (γ₁ γ₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ (1 : ℝ) / 2 then γ₁ (3 * t) else γ₂ (3 * t - 2)

private lemma concatPath_eq_left {U : Set ℂ} {z w u : ℂ} {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : FlatPath U z w γ₁) (h₂ : FlatPath U w u γ₂) {t : ℝ} (ht : t < 2 / 3) :
    concatPath γ₁ γ₂ t = γ₁ (3 * t) := by
  unfold concatPath
  split_ifs with h
  · rfl
  · push Not at h
    rw [h₂.2.2.1 (3 * t - 2) (by linarith), h₁.2.2.2 (3 * t) (by linarith)]

private lemma concatPath_eq_right {U : Set ℂ} {z w u : ℂ} {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : FlatPath U z w γ₁) (h₂ : FlatPath U w u γ₂) {t : ℝ} (ht : 1 / 3 < t) :
    concatPath γ₁ γ₂ t = γ₂ (3 * t - 2) := by
  unfold concatPath
  split_ifs with h
  · rw [h₁.2.2.2 (3 * t) (by linarith), h₂.2.2.1 (3 * t - 2) (by linarith)]
  · rfl

private lemma flatPath_trans {U : Set ℂ} {z w u : ℂ} {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : FlatPath U z w γ₁) (h₂ : FlatPath U w u γ₂) :
    FlatPath U z u (concatPath γ₁ γ₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t < 2 / 3
    · have hEq : concatPath γ₁ γ₂ =ᶠ[𝓝 t] fun s => γ₁ (3 * s) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs => concatPath_eq_left h₁ h₂ hs
      exact ((h₁.1.comp (contDiff_const.mul contDiff_id)).contDiffAt).congr_of_eventuallyEq hEq
    · have ht' : (1 : ℝ) / 3 < t := by linarith
      have hEq : concatPath γ₁ γ₂ =ᶠ[𝓝 t] fun s => γ₂ (3 * s - 2) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht') fun s hs => concatPath_eq_right h₁ h₂ hs
      exact ((h₂.1.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt).congr_of_eventuallyEq hEq
  · intro t
    unfold concatPath
    split_ifs
    · exact h₁.2.1 _
    · exact h₂.2.1 _
  · intro t ht
    rw [concatPath_eq_left h₁ h₂ (by linarith)]
    exact h₁.2.2.1 (3 * t) (by linarith)
  · intro t ht
    rw [concatPath_eq_right h₁ h₂ (by linarith)]
    exact h₂.2.2.2 (3 * t - 2) (by linarith)

private noncomputable def periodicLoop (σ : ℝ → ℂ) (t : ℝ) : ℂ :=
  σ (3 * Int.fract t - 1)

private lemma periodicLoop_isSmoothClosed {U : Set ℂ} {z : ℂ} {σ : ℝ → ℂ}
    (hσ : FlatPath U z z σ) : IsSmoothClosedCurve U (periodicLoop σ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t₀
    by_cases hInt : (⌊t₀⌋ : ℝ) = t₀
    · have hEq : periodicLoop σ =ᶠ[𝓝 t₀] fun _ => z := by
        have hmem : Set.Ioo (t₀ - 1 / 4) (t₀ + 1 / 4) ∈ 𝓝 t₀ :=
          Ioo_mem_nhds (by linarith) (by linarith)
        refine Filter.eventually_of_mem hmem fun s hs => ?_
        unfold periodicLoop
        by_cases hle : t₀ ≤ s
        · have hfl : ⌊s⌋ = ⌊t₀⌋ := by
            rw [Int.floor_eq_iff]
            exact ⟨by linarith [hs.1, hInt], by linarith [hs.2, hInt]⟩
          have hfr : Int.fract s = s - t₀ := by
            rw [Int.fract, hfl, hInt]
          exact hσ.2.2.1 (3 * Int.fract s - 1) (by rw [hfr]; linarith [hs.2])
        · push Not at hle
          have hfl : ⌊s⌋ = ⌊t₀⌋ - 1 := by
            rw [Int.floor_eq_iff]
            push_cast
            exact ⟨by linarith [hs.1, hInt], by linarith [hle, hInt]⟩
          have hfr : Int.fract s = s - t₀ + 1 := by
            rw [Int.fract, hfl]
            push_cast
            linarith [hInt]
          exact hσ.2.2.2 (3 * Int.fract s - 1) (by rw [hfr]; linarith [hs.1])
      exact contDiffAt_const.congr_of_eventuallyEq hEq
    · have hlt : (⌊t₀⌋ : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) hInt
      have hgt : t₀ < (⌊t₀⌋ : ℝ) + 1 := Int.lt_floor_add_one t₀
      have hmem : Set.Ioo (⌊t₀⌋ : ℝ) ((⌊t₀⌋ : ℝ) + 1) ∈ 𝓝 t₀ := Ioo_mem_nhds hlt hgt
      have hEq : periodicLoop σ =ᶠ[𝓝 t₀] fun s => σ (3 * (s - (⌊t₀⌋ : ℝ)) - 1) := by
        refine Filter.eventually_of_mem hmem fun s hs => ?_
        have hfl : ⌊s⌋ = ⌊t₀⌋ := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
        simp [periodicLoop, Int.fract, hfl]
      exact ((hσ.1.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub
        contDiff_const)).contDiffAt).congr_of_eventuallyEq hEq
  · intro t
    simp [periodicLoop, Int.fract_add_one]
  · intro t
    exact hσ.2.1 _

private lemma deriv_flatPath_eq_zero_left {U : Set ℂ} {z w : ℂ} {γ : ℝ → ℂ}
    (h : FlatPath U z w γ) {t : ℝ} (ht : t < 0) : deriv γ t = 0 := by
  have hEq : γ =ᶠ[𝓝 t] fun _ => z :=
    Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs => h.2.2.1 s hs.le
  rw [hEq.deriv_eq, deriv_const]

private lemma deriv_flatPath_eq_zero_right {U : Set ℂ} {z w : ℂ} {γ : ℝ → ℂ}
    (h : FlatPath U z w γ) {t : ℝ} (ht : 1 < t) : deriv γ t = 0 := by
  have hEq : γ =ᶠ[𝓝 t] fun _ => w :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => h.2.2.2 s hs.le
  rw [hEq.deriv_eq, deriv_const]

private noncomputable def pathInt (U : Set ℂ) (f : C(U, ℂ)) (γ : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, extendZero U f (γ t) * deriv γ t

private lemma continuous_integrand_flat {U : Set ℂ} (f : C(U, ℂ)) {z w : ℂ} {γ : ℝ → ℂ}
    (hγ : FlatPath U z w γ) :
    Continuous (fun t => extendZero U f (γ t) * deriv γ t) := by
  have hγ_cont : Continuous (fun t => (⟨γ t, hγ.2.1 t⟩ : U)) :=
    hγ.1.continuous.subtype_mk hγ.2.1
  have hf_cont : Continuous (fun t => extendZero U f (γ t)) := by
    have hEq : (fun t => extendZero U f (γ t)) = fun t => f ⟨γ t, hγ.2.1 t⟩ := by
      ext t; exact extendZero_apply f (hγ.2.1 t)
    rw [hEq]
    exact f.continuous.comp hγ_cont
  have hd_cont : Continuous (deriv γ) := hγ.1.continuous_deriv (by simp)
  exact hf_cont.mul hd_cont

private lemma pathInt_eq_zero_of_interval_left {U : Set ℂ} (f : C(U, ℂ)) {z w : ℂ} {γ : ℝ → ℂ}
    (hγ : FlatPath U z w γ) {a : ℝ} (ha : a ≤ 0) :
    ∫ t in a..0, extendZero U f (γ t) * deriv γ t = 0 := by
  have hEq : ∀ t ∈ Set.Ioo a 0, extendZero U f (γ t) * deriv γ t = 0 := fun t ht => by
    rw [deriv_flatPath_eq_zero_left hγ ht.2, mul_zero]
  have hAE : ∀ᵐ t ∂volume, t ∈ Set.uIoc a 0 → extendZero U f (γ t) * deriv γ t = 0 := by
    rw [Set.uIoc_of_le ha]
    have hne : ({0} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton 0
    filter_upwards [hne] with t ht hmem
    exact hEq t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  rw [intervalIntegral.integral_congr_ae hAE, intervalIntegral.integral_zero]

private lemma pathInt_eq_zero_of_interval_right {U : Set ℂ} (f : C(U, ℂ)) {z w : ℂ} {γ : ℝ → ℂ}
    (hγ : FlatPath U z w γ) {b : ℝ} (hb : 1 ≤ b) :
    ∫ t in (1 : ℝ)..b, extendZero U f (γ t) * deriv γ t = 0 := by
  have hAE : ∀ᵐ t ∂volume, t ∈ Set.uIoc 1 b → extendZero U f (γ t) * deriv γ t = 0 := by
    rw [Set.uIoc_of_le hb]
    filter_upwards with t hmem
    rw [deriv_flatPath_eq_zero_right hγ hmem.1, mul_zero]
  rw [intervalIntegral.integral_congr_ae hAE, intervalIntegral.integral_zero]

private lemma pathInt_symm {U : Set ℂ} (f : C(U, ℂ)) {z w : ℂ} {γ : ℝ → ℂ}
    (hγ : FlatPath U z w γ) :
    pathInt U f (fun t => γ (1 - t)) = -pathInt U f γ := by
  unfold pathInt
  have hderiv : ∀ t : ℝ, deriv (fun s => γ (1 - s)) t = -deriv γ (1 - t) := fun t => by
    have h1 : HasDerivAt γ (deriv γ (1 - t)) (1 - t) :=
      (hγ.1.differentiable (by simp) (1 - t)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h3 : HasDerivAt (fun s => γ (1 - s)) ((-1 : ℝ) • deriv γ (1 - t)) t := h1.scomp t h2
    simpa [neg_one_smul] using h3.deriv
  simp_rw [hderiv, mul_neg]
  rw [intervalIntegral.integral_neg]
  congr 1
  simpa using intervalIntegral.integral_comp_sub_left
    (fun s => extendZero U f (γ s) * deriv γ s) (1 : ℝ) (a := (0 : ℝ)) (b := 1)

private lemma pathInt_concat {U : Set ℂ} (f : C(U, ℂ)) {z w u : ℂ} {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : FlatPath U z w γ₁) (h₂ : FlatPath U w u γ₂) :
    pathInt U f (concatPath γ₁ γ₂) = pathInt U f γ₁ + pathInt U f γ₂ := by
  unfold pathInt
  have hc : Continuous (fun t => extendZero U f (concatPath γ₁ γ₂ t) * deriv (concatPath γ₁ γ₂) t) :=
    continuous_integrand_flat f (flatPath_trans h₁ h₂)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1)]
  congr 1
  · have hEq : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        extendZero U f (concatPath γ₁ γ₂ t) * deriv (concatPath γ₁ γ₂) t =
          (3 : ℝ) • (extendZero U f (γ₁ (3 * t)) * deriv γ₁ (3 * t)) := fun t ht => by
      have ht' : t < 2 / 3 := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        linarith [ht.2]
      have hEv : concatPath γ₁ γ₂ =ᶠ[𝓝 t] fun s => γ₁ (3 * s) :=
        Filter.eventually_of_mem (Iio_mem_nhds ht') fun s hs => concatPath_eq_left h₁ h₂ hs
      have h1 : HasDerivAt γ₁ (deriv γ₁ (3 * t)) (3 * t) :=
        (h₁.1.differentiable (by simp) (3 * t)).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by
        simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
      have hd : deriv (concatPath γ₁ γ₂) t = (3 : ℝ) • deriv γ₁ (3 * t) := by
        rw [hEv.deriv_eq]
        exact (h1.scomp t h2).deriv
      rw [concatPath_eq_left h₁ h₂ ht', hd, Complex.real_smul, Complex.real_smul]
      ring
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_smul]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun s => extendZero U f (γ₁ s) * deriv γ₁ s) (a := (0 : ℝ)) (b := 1 / 2)
      (by norm_num : (3 : ℝ) ≠ 0)
    have hmul : (3 : ℝ) • ∫ x in (0 : ℝ)..(1 / 2), extendZero U f (γ₁ (3 * x)) * deriv γ₁ (3 * x) =
        ∫ s in (0 : ℝ)..(3 / 2), extendZero U f (γ₁ s) * deriv γ₁ s := by
      rw [hsub, ← mul_smul]
      norm_num
    rw [hmul]
    have hc1 := continuous_integrand_flat f h₁
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable 0 1) (hc1.intervalIntegrable 1 (3 / 2)),
      pathInt_eq_zero_of_interval_right f h₁ (by norm_num), add_zero]
  · have hEq : ∀ t ∈ Set.uIcc ((1 : ℝ) / 2) 1,
        extendZero U f (concatPath γ₁ γ₂ t) * deriv (concatPath γ₁ γ₂) t =
          (3 : ℝ) • (extendZero U f (γ₂ (3 * t - 2)) * deriv γ₂ (3 * t - 2)) := fun t ht => by
      have ht' : (1 : ℝ) / 3 < t := by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)] at ht
        linarith [ht.1]
      have hEv : concatPath γ₁ γ₂ =ᶠ[𝓝 t] fun s => γ₂ (3 * s - 2) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht') fun s hs => concatPath_eq_right h₁ h₂ hs
      have h1 : HasDerivAt γ₂ (deriv γ₂ (3 * t - 2)) (3 * t - 2) :=
        (h₂.1.differentiable (by simp) (3 * t - 2)).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => 3 * s - 2) 3 t := by
        simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).sub_const (2 : ℝ)
      have hd : deriv (concatPath γ₁ γ₂) t = (3 : ℝ) • deriv γ₂ (3 * t - 2) := by
        rw [hEv.deriv_eq]
        exact (h1.scomp t h2).deriv
      rw [concatPath_eq_right h₁ h₂ ht', hd, Complex.real_smul, Complex.real_smul]
      ring
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_smul]
    have hsub := intervalIntegral.integral_comp_mul_sub
      (fun s => extendZero U f (γ₂ s) * deriv γ₂ s) (a := (1 : ℝ) / 2) (b := 1)
      (by norm_num : (3 : ℝ) ≠ 0) (2 : ℝ)
    have hmul : (3 : ℝ) • ∫ x in ((1 : ℝ) / 2)..1,
        extendZero U f (γ₂ (3 * x - 2)) * deriv γ₂ (3 * x - 2) =
        ∫ s in ((-1 : ℝ) / 2)..1, extendZero U f (γ₂ s) * deriv γ₂ s := by
      rw [hsub, ← mul_smul]
      norm_num
    rw [hmul]
    have hc2 := continuous_integrand_flat f h₂
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc2.intervalIntegrable (-1 / 2) 0) (hc2.intervalIntegrable 0 1),
      pathInt_eq_zero_of_interval_left f h₂ (by norm_num), zero_add]

private lemma pathInt_periodicLoop {U : Set ℂ} (f : C(U, ℂ)) {z : ℂ} {σ : ℝ → ℂ}
    (hσ : FlatPath U z z σ) :
    contourIntegral U 1 f (periodicLoop σ) = pathInt U f σ := by
  unfold contourIntegral pathInt
  simp only [Polynomial.eval_one, one_mul]
  have hAE : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      extendZero U f (periodicLoop σ t) * deriv (periodicLoop σ) t =
        (3 : ℝ) • (extendZero U f (σ (3 * t - 1)) * deriv σ (3 * t - 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    have hne : ({1} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact measure_singleton 1
    filter_upwards [hne] with t ht hmem
    have ht1 : t < 1 := lt_of_le_of_ne hmem.2 ht
    have hEv : periodicLoop σ =ᶠ[𝓝 t] fun s => σ (3 * s - 1) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds hmem.1 ht1) fun s hs => ?_
      have hfl : ⌊s⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hs.1.le, hs.2⟩
      simp [periodicLoop, Int.fract, hfl]
    have h1 : HasDerivAt σ (deriv σ (3 * t - 1)) (3 * t - 1) :=
      (hσ.1.differentiable (by simp) (3 * t - 1)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => 3 * s - 1) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).sub_const (1 : ℝ)
    have hd : deriv (periodicLoop σ) t = (3 : ℝ) • deriv σ (3 * t - 1) := by
      rw [hEv.deriv_eq]
      exact (h1.scomp t h2).deriv
    rw [hEv.eq_of_nhds, hd, Complex.real_smul, Complex.real_smul]
    ring
  rw [intervalIntegral.integral_congr_ae hAE, intervalIntegral.integral_smul]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (fun s => extendZero U f (σ s) * deriv σ s) (a := (0 : ℝ)) (b := 1)
    (by norm_num : (3 : ℝ) ≠ 0) (1 : ℝ)
  have hmul : (3 : ℝ) • ∫ x in (0 : ℝ)..1,
      extendZero U f (σ (3 * x - 1)) * deriv σ (3 * x - 1) =
      ∫ s in (-1 : ℝ)..2, extendZero U f (σ s) * deriv σ s := by
    rw [hsub, ← mul_smul]
    norm_num
  rw [hmul]
  have hc := continuous_integrand_flat f hσ
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 2),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 2),
    pathInt_eq_zero_of_interval_left f hσ (by norm_num),
    pathInt_eq_zero_of_interval_right f hσ (by norm_num), zero_add, add_zero]

private noncomputable def segPath (z w : ℂ) (t : ℝ) : ℂ :=
  z + (Real.smoothTransition t : ℂ) * (w - z)

private lemma flatPath_segPath {U : Set ℂ} {z w : ℂ} {r : ℝ}
    (hball : Metric.ball z r ⊆ U) (hw : w ∈ Metric.ball z r) :
    FlatPath U z w (segPath z w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff).mul contDiff_const)
  · intro t
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : segPath z w t - z = (Real.smoothTransition t : ℂ) * (w - z) := by
      simp [segPath]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    calc Real.smoothTransition t * ‖w - z‖
        ≤ 1 * ‖w - z‖ := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one t) (norm_nonneg _)
      _ = dist w z := by rw [one_mul, dist_eq_norm]
      _ < r := Metric.mem_ball.mp hw
  · intro t ht
    simp [segPath, Real.smoothTransition.zero_of_nonpos ht]
  · intro t ht
    simp [segPath, Real.smoothTransition.one_of_one_le ht]

private lemma exists_antideriv_of_contour_zero {U : Set ℂ} (hU : IsOpen U) (f : C(U, ℂ))
    (h0 : ∀ γ : ℝ → ℂ, IsSmoothClosedCurve U γ → contourIntegral U 1 f γ = 0) :
    ∃ F : C(U, ℂ), IsHolomorphic U F ∧ ∀ z : U, deriv (extendZero U F) z.1 = f z := by
  classical
  -- Path-connectedness equivalence relation via FlatPath
  let rel : U → U → Prop := fun z w => ∃ γ, FlatPath U z.1 w.1 γ
  have hEquiv : Equivalence rel :=
    { refl := fun z => ⟨fun _ => z.1, flatPath_refl z.2⟩
      symm := fun ⟨γ, hγ⟩ => ⟨fun t => γ (1 - t), flatPath_symm hγ⟩
      trans := fun ⟨γ₁, h₁⟩ ⟨γ₂, h₂⟩ => ⟨concatPath γ₁ γ₂, flatPath_trans h₁ h₂⟩ }
  let s : Setoid U := ⟨rel, hEquiv⟩
  -- Pick a representative in each equivalence class
  let rep : U → U := fun z => Quotient.out (Quotient.mk s z)
  have hrep_rel : ∀ z : U, rel (rep z) z := fun z =>
    Quotient.exact (Quotient.out_eq (Quotient.mk s z))
  have hrep_eq : ∀ z w : U, rel z w → rep z = rep w := fun z w hzw => by
    simp only [rep]
    rw [Quotient.sound hzw]
  -- Path integral independence of flat-ended smooth path
  have hindep : ∀ {z w : ℂ} {γ₁ γ₂ : ℝ → ℂ},
      FlatPath U z w γ₁ → FlatPath U z w γ₂ → pathInt U f γ₁ = pathInt U f γ₂ := by
    intro z w γ₁ γ₂ h₁ h₂
    let σ := concatPath γ₁ (fun t => γ₂ (1 - t))
    have hσ : FlatPath U z z σ := flatPath_trans h₁ (flatPath_symm h₂)
    have hloop : contourIntegral U 1 f (periodicLoop σ) = 0 :=
      h0 (periodicLoop σ) (periodicLoop_isSmoothClosed hσ)
    rw [pathInt_periodicLoop f hσ, pathInt_concat f h₁ (flatPath_symm h₂),
      pathInt_symm f h₂] at hloop
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hloop)
  -- Define F on ℂ
  let Ffun : ℂ → ℂ := fun z =>
    if hz : z ∈ U then pathInt U f (hrep_rel ⟨z, hz⟩).choose else 0
  have hF_add : ∀ {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) {γ : ℝ → ℂ},
      FlatPath U z w γ → Ffun w - Ffun z = pathInt U f γ := by
    intro z w hz hw γ hγ
    simp only [Ffun, dif_pos hz, dif_pos hw]
    have hrel : rel ⟨z, hz⟩ ⟨w, hw⟩ := ⟨γ, hγ⟩
    have hrep : rep ⟨z, hz⟩ = rep ⟨w, hw⟩ := hrep_eq ⟨z, hz⟩ ⟨w, hw⟩ hrel
    let γz := (hrep_rel ⟨z, hz⟩).choose
    have hγz : FlatPath U (rep ⟨z, hz⟩).1 z γz := (hrep_rel ⟨z, hz⟩).choose_spec
    let γw := (hrep_rel ⟨w, hw⟩).choose
    have hγw : FlatPath U (rep ⟨w, hw⟩).1 w γw := (hrep_rel ⟨w, hw⟩).choose_spec
    have hγz' : FlatPath U (rep ⟨w, hw⟩).1 z γz := hrep ▸ hγz
    have heq := hindep hγw (flatPath_trans hγz' hγ)
    rw [pathInt_concat f hγz' hγ] at heq
    rw [heq]
    ring
  -- Show HasDerivAt Ffun (f z) z for every z ∈ U
  have hDeriv : ∀ z : U, HasDerivAt Ffun (f z) z.1 := by
    intro z
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU z.1 z.2
    rw [hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hf_cont : ContinuousAt (extendZero U f) z.1 := by
      have hEq : extendZero U f =ᶠ[𝓝 z.1] fun w =>
          if hw : w ∈ U then f ⟨w, hw⟩ else 0 := Filter.EventuallyEq.rfl
      have hOn : ContinuousOn (extendZero U f) U := by
        intro w hw
        have h1 : ContinuousAt (fun x : U => f x) ⟨w, hw⟩ := f.continuous.continuousAt
        rw [Metric.continuousWithinAt_iff]
        intro δ hδ
        obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp h1 δ hδ
        refine ⟨η, hη_pos, fun x hx hdist => ?_⟩
        rw [extendZero_apply f hx, extendZero_apply f hw]
        exact hη (by simpa [Subtype.dist_eq] using hdist)
      exact hOn.continuousAt (hU.mem_nhds z.2)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 2) (half_pos hε)
    let δ := min r δ₁
    have hδ_pos : 0 < δ := lt_min hr_pos hδ₁_pos
    refine Filter.eventually_of_mem
      (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos)) self_mem_nhdsWithin) ?_
    intro h hh
    have hh_ne : h ≠ 0 := hh.2
    have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball] using hh.1
    have hw_ball : z.1 + h ∈ Metric.ball z.1 r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa using lt_of_lt_of_le hh_norm (min_le_left _ _)
    have hwU : z.1 + h ∈ U := hrU hw_ball
    have hseg := flatPath_segPath hrU hw_ball
    have hdiff := hF_add z.2 hwU hseg
    have hderiv_seg : ∀ t : ℝ,
        deriv (segPath z.1 (z.1 + h)) t = ((deriv Real.smoothTransition t : ℝ) : ℂ) * h := fun t => by
      have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) t).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (Real.smoothTransition s : ℂ))
          ((deriv Real.smoothTransition t : ℝ) : ℂ) t := h1.ofReal_comp
      have h3 : HasDerivAt (segPath z.1 (z.1 + h))
          (((deriv Real.smoothTransition t : ℝ) : ℂ) * (z.1 + h - z.1)) t :=
        (h2.mul_const (z.1 + h - z.1)).const_add z.1
      simpa using h3.deriv
    have hint_one : ∫ t in (0 : ℝ)..1, deriv Real.smoothTransition t = 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := Real.smoothTransition) (f' := deriv Real.smoothTransition)
        (fun t _ => ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) t).hasDerivAt)
        (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)).intervalIntegrable 0 1)
      rw [hftc, Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero]
    have hderiv_nonneg : ∀ t : ℝ, 0 ≤ deriv Real.smoothTransition t := fun t =>
      Real.smoothTransition.monotone.deriv_nonneg
    have hsub_eq : h⁻¹ • (Ffun (z.1 + h) - Ffun z.1) - f z =
        ∫ t in (0 : ℝ)..1,
          (extendZero U f (segPath z.1 (z.1 + h) t) - f z) *
            ((deriv Real.smoothTransition t : ℝ) : ℂ) := by
      rw [hdiff, pathInt]
      simp_rw [hderiv_seg]
      have h1 : ∫ t in (0 : ℝ)..1,
          extendZero U f (segPath z.1 (z.1 + h) t) * (((deriv Real.smoothTransition t : ℝ) : ℂ) * h) =
          h * ∫ t in (0 : ℝ)..1,
            extendZero U f (segPath z.1 (z.1 + h) t) * ((deriv Real.smoothTransition t : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext t; ring
      rw [h1, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hh_ne, one_mul]
      have h2 : f z = ∫ t in (0 : ℝ)..1, f z * ((deriv Real.smoothTransition t : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hint_one,
          Complex.ofReal_one, mul_one]
      conv_lhs => rw [h2]
      have hcA : IntervalIntegrable
          (fun t => extendZero U f (segPath z.1 (z.1 + h) t) * ((deriv Real.smoothTransition t : ℝ) : ℂ))
          volume 0 1 := by
        have hcont : Continuous (fun t => extendZero U f (segPath z.1 (z.1 + h) t)) := by
          have : (fun t => extendZero U f (segPath z.1 (z.1 + h) t)) =
              fun t => f ⟨segPath z.1 (z.1 + h) t, hseg.2.1 t⟩ := by
            ext t; exact extendZero_apply f (hseg.2.1 t)
          rw [this]
          exact f.continuous.comp (hseg.1.continuous.subtype_mk hseg.2.1)
        exact (hcont.mul (Complex.continuous_ofReal.comp
          ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)))).intervalIntegrable 0 1
      have hcB : IntervalIntegrable (fun t => f z * ((deriv Real.smoothTransition t : ℝ) : ℂ))
          volume 0 1 :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)))).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub hcA hcB]
      congr 1; ext t; ring
    rw [dist_eq_norm, hsub_eq]
    have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖(extendZero U f (segPath z.1 (z.1 + h) t) - f z) *
          ((deriv Real.smoothTransition t : ℝ) : ℂ)‖ ≤
          (ε / 2) * deriv Real.smoothTransition t := fun t _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hderiv_nonneg t)]
      refine mul_le_mul_of_nonneg_right ?_ (hderiv_nonneg t)
      have hdist_seg : dist (segPath z.1 (z.1 + h) t) z.1 < δ₁ := by
        rw [dist_eq_norm]
        have : segPath z.1 (z.1 + h) t - z.1 = (Real.smoothTransition t : ℂ) * h := by
          simp [segPath]
        rw [this, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
        calc Real.smoothTransition t * ‖h‖
            ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one t) (norm_nonneg _)
          _ = ‖h‖ := one_mul _
          _ < δ₁ := lt_of_lt_of_le hh_norm (min_le_right _ _)
      have hfz := hδ₁ hdist_seg
      rw [extendZero_apply f z.2, dist_eq_norm] at hfz
      exact hfz.le
    have hint_norm : ‖∫ t in (0 : ℝ)..1,
        (extendZero U f (segPath z.1 (z.1 + h) t) - f z) *
          ((deriv Real.smoothTransition t : ℝ) : ℂ)‖ ≤
        ∫ t in (0 : ℝ)..1, (ε / 2) * deriv Real.smoothTransition t :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall hbound)
        ((continuous_const.mul ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp))).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul, hint_one, mul_one] at hint_norm
    linarith
  -- Package Ffun as F : C(U, ℂ)
  have hF_cont : Continuous (fun z : U => Ffun z.1) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ((hDeriv z).continuousAt).comp continuous_subtype_val.continuousAt
  let F : C(U, ℂ) := ⟨fun z : U => Ffun z.1, hF_cont⟩
  have hF_ext : extendZero U F = Ffun := by
    ext z
    by_cases hz : z ∈ U
    · simp [extendZero, F, hz]
    · simp [extendZero, Ffun, hz]
  refine ⟨F, ?_, ?_⟩
  · intro z hz
    rw [hF_ext]
    exact (hDeriv ⟨z, hz⟩).differentiableAt.differentiableWithinAt
  · intro z
    rw [hF_ext]
    exact (hDeriv z).deriv

private lemma contourIntegral_ibp {U : Set ℂ} (hU : IsOpen U) {f g : C(U, ℂ)}
    (hf : IsHolomorphic U f) (hfg : ∀ z : U, deriv (extendZero U f) z.1 = g z)
    (q : Polynomial ℂ) {γ : ℝ → ℂ} (hγ : IsSmoothClosedCurve U γ) :
    contourIntegral U q g γ = -contourIntegral U q.derivative f γ := by
  unfold contourIntegral
  let H : ℝ → ℂ := fun t => q.eval (γ t) * extendZero U f (γ t)
  have hH_deriv : ∀ t : ℝ, HasDerivAt H
      ((q.derivative.eval (γ t) * extendZero U f (γ t) +
        q.eval (γ t) * extendZero U g (γ t)) * deriv γ t) t := by
    intro t
    have hγt : γ t ∈ U := hγ.2.2 t
    have hγd : HasDerivAt γ (deriv γ t) t := (hγ.1.differentiable (by simp) t).hasDerivAt
    have hq_d : HasDerivAt (fun z => q.eval z) (q.derivative.eval (γ t)) (γ t) :=
      q.hasDerivAt (γ t)
    have hq_comp : HasDerivAt (fun s => q.eval (γ s))
        (deriv γ t * q.derivative.eval (γ t)) t :=
      (hq_d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγd
    have hf_d : HasDerivAt (extendZero U f) (extendZero U g (γ t)) (γ t) := by
      have hd := (hf.differentiableAt (hU.mem_nhds hγt)).hasDerivAt
      rw [extendZero_apply g hγt, ← hfg ⟨γ t, hγt⟩]
      exact hd
    have hf_comp : HasDerivAt (fun s => extendZero U f (γ s))
        (deriv γ t * extendZero U g (γ t)) t :=
      (hf_d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγd
    have hprod := hq_comp.mul hf_comp
    have heq : deriv γ t * q.derivative.eval (γ t) * extendZero U f (γ t) +
        q.eval (γ t) * (deriv γ t * extendZero U g (γ t)) =
        (q.derivative.eval (γ t) * extendZero U f (γ t) +
          q.eval (γ t) * extendZero U g (γ t)) * deriv γ t := by ring
    exact heq ▸ hprod
  have hcont_f : Continuous (fun t => extendZero U f (γ t)) := by
    have : (fun t => extendZero U f (γ t)) = fun t => f ⟨γ t, hγ.2.2 t⟩ := by
      ext t; exact extendZero_apply f (hγ.2.2 t)
    rw [this]
    exact f.continuous.comp (hγ.1.continuous.subtype_mk hγ.2.2)
  have hcont_g : Continuous (fun t => extendZero U g (γ t)) := by
    have : (fun t => extendZero U g (γ t)) = fun t => g ⟨γ t, hγ.2.2 t⟩ := by
      ext t; exact extendZero_apply g (hγ.2.2 t)
    rw [this]
    exact g.continuous.comp (hγ.1.continuous.subtype_mk hγ.2.2)
  have hcont_dγ : Continuous (deriv γ) := hγ.1.continuous_deriv (by simp)
  have hint1 : IntervalIntegrable
      (fun t => q.derivative.eval (γ t) * extendZero U f (γ t) * deriv γ t) volume 0 1 :=
    (((q.derivative.continuous.comp hγ.1.continuous).mul hcont_f).mul hcont_dγ).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t => q.eval (γ t) * extendZero U g (γ t) * deriv γ t) volume 0 1 :=
    (((q.continuous.comp hγ.1.continuous).mul hcont_g).mul hcont_dγ).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hH_deriv t)
    (by
      have hEq : (fun t => (q.derivative.eval (γ t) * extendZero U f (γ t) +
          q.eval (γ t) * extendZero U g (γ t)) * deriv γ t) =
          fun t => q.derivative.eval (γ t) * extendZero U f (γ t) * deriv γ t +
            q.eval (γ t) * extendZero U g (γ t) * deriv γ t := by ext t; ring
      rw [hEq]
      exact hint1.add hint2)
  have hH01 : H 1 - H 0 = 0 := by
    have h10 : γ 1 = γ 0 := by simpa using hγ.2.1 0
    simp [H, h10]
  rw [hH01] at hftc
  have hsum : (∫ t in (0 : ℝ)..1, q.derivative.eval (γ t) * extendZero U f (γ t) * deriv γ t) +
      (∫ t in (0 : ℝ)..1, q.eval (γ t) * extendZero U g (γ t) * deriv γ t) = 0 := by
    rw [← intervalIntegral.integral_add hint1 hint2]
    have hEq : (fun t => q.derivative.eval (γ t) * extendZero U f (γ t) * deriv γ t +
        q.eval (γ t) * extendZero U g (γ t) * deriv γ t) =
        fun t => (q.derivative.eval (γ t) * extendZero U f (γ t) +
          q.eval (γ t) * extendZero U g (γ t)) * deriv γ t := by ext t; ring
    rw [hEq, hftc]
  exact eq_neg_of_add_eq_zero_right hsum

private noncomputable def polyAntideriv (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i / ((i : ℂ) + 1)) * Polynomial.X ^ (i + 1)

private lemma derivative_polyAntideriv (p : Polynomial ℂ) :
    (polyAntideriv p).derivative = p := by
  unfold polyAntideriv
  rw [map_sum]
  ext k
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ i : ℕ,
      (Polynomial.derivative
        (Polynomial.C (p.coeff i / ((i : ℂ) + 1)) * Polynomial.X ^ (i + 1))).coeff k =
      if i = k then p.coeff i else 0 := fun i => by
    rw [Polynomial.derivative_C_mul_X_pow]
    have hne : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    have hmul : p.coeff i / ((i : ℂ) + 1) * ((i + 1 : ℕ) : ℂ) = p.coeff i := by
      push_cast
      exact div_mul_cancel₀ _ hne
    rw [hmul, Nat.add_sub_cancel, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := Ne.symm h
      simp [h, h']
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    simp only [Finset.mem_range, not_lt] at hk
    omega

private lemma degree_polyAntideriv_lt {p : Polynomial ℂ} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) :
    (polyAntideriv p).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  by_cases hp0 : p = 0
  · subst hp0
    have h0 : polyAntideriv 0 = 0 := by
      unfold polyAntideriv
      simp
    rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hnd : p.natDegree < n := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact WithBot.coe_lt_coe.mp hp
    unfold polyAntideriv
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Finset.mem_range] at hi
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le (i + 1) _) ?_
    exact_mod_cast (show i + 1 < n + 1 by omega)

private lemma char_L {U : Set ℂ} (hU : IsOpen U) :
    ∀ n : ℕ, L U n =
      {f : C(U, ℂ) | IsHolomorphic U f ∧
        ∀ (p : Polynomial ℂ), p.degree < (n : WithBot ℕ) →
        ∀ (γ : ℝ → ℂ), IsSmoothClosedCurve U γ →
          contourIntegral U p f γ = 0} := by
  intro n
  induction n with
  | zero =>
    ext f
    simp only [L, Set.mem_ofPred_eq, iff_self_and]
    intro _ p hp γ _
    have hp0 : p = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hp
      exact absurd (WithBot.coe_lt_coe.mp hp) (Nat.not_lt_zero _)
    subst hp0
    simp [contourIntegral]
  | succ k ih =>
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, hfg⟩
      have hgH : IsHolomorphic U g := isHolomorphic_of_mem_L hU (n := k + 1) ⟨f, hf, hfg⟩
      rw [ih] at hf
      refine ⟨hgH, fun q hq γ hγ => ?_⟩
      rw [contourIntegral_ibp hU hf.1 hfg q hγ]
      have hqd : q.derivative.degree < (k : WithBot ℕ) := by
        by_cases hq0 : q.derivative = 0
        · rw [hq0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hq_ne : q ≠ 0 := fun h => hq0 (by simp [h])
          have hq_lt : q.natDegree < k + 1 := by
            rw [Polynomial.degree_eq_natDegree hq_ne] at hq
            exact WithBot.coe_lt_coe.mp hq
          have hle := Polynomial.natDegree_derivative_le q
          have hlt : q.derivative.natDegree < k := by
            by_cases h0 : q.natDegree = 0
            · exfalso
              exact hq0 (Polynomial.eq_C_of_natDegree_eq_zero h0 ▸ Polynomial.derivative_C)
            · omega
          rw [Polynomial.degree_eq_natDegree hq0]
          exact WithBot.coe_lt_coe.mpr hlt
      rw [hf.2 q.derivative hqd γ hγ, neg_zero]
    · rintro ⟨hgH, hg_int⟩
      have h1 : ∀ γ : ℝ → ℂ, IsSmoothClosedCurve U γ → contourIntegral U 1 g γ = 0 := by
        intro γ hγ
        apply hg_int 1 _ γ hγ
        rw [Polynomial.degree_one]
        exact WithBot.coe_lt_coe.mpr (Nat.succ_pos k)
      obtain ⟨f, hfH, hfg⟩ := exists_antideriv_of_contour_zero hU g h1
      refine ⟨f, ?_, hfg⟩
      rw [ih]
      refine ⟨hfH, fun p hp γ hγ => ?_⟩
      let q := polyAntideriv p
      have hq_deg : q.degree < ((k + 1 : ℕ) : WithBot ℕ) := degree_polyAntideriv_lt hp
      have hibp := contourIntegral_ibp hU hfH hfg q hγ
      rw [derivative_polyAntideriv p] at hibp
      have hqg := hg_int q hq_deg γ hγ
      rw [hqg] at hibp
      exact neg_eq_zero.mp hibp.symm

private lemma isClosed_holomorphic {U : Set ℂ} (hU : IsOpen U) :
    IsClosed {f : C(U, ℂ) | IsHolomorphic U f} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  rw [mem_closure_iff_clusterPt] at hf
  have : (𝓝 f ⊓ 𝓟 {g : C(U, ℂ) | IsHolomorphic U g}).NeBot := hf
  have htend : Tendsto (fun g : C(U, ℂ) => g)
      (𝓝 f ⊓ 𝓟 {g : C(U, ℂ) | IsHolomorphic U g}) (𝓝 f) :=
    tendsto_inf_left tendsto_id
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at htend
  have hloc : TendstoLocallyUniformlyOn (fun g : C(U, ℂ) => extendZero U g)
      (extendZero U f) (𝓝 f ⊓ 𝓟 {g : C(U, ℂ) | IsHolomorphic U g}) U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hKU hK
    let K' : Set U := Subtype.val ⁻¹' K
    have hK'_comp : IsCompact K' := by
      have h1 : K' = (fun x : U => x.1) ⁻¹' K := rfl
      have h2 : IsCompact ((Subtype.val : U → ℂ) ⁻¹' K) := by
        have himg : IsCompact (K.restrictPreimage (Subtype.val : U → ℂ) |> fun _ => K') := by
          have : (Subtype.val : U → ℂ) '' K' = K := by
            ext z
            constructor
            · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
            · intro hz; exact ⟨⟨z, hKU hz⟩, hz, rfl⟩
          exact (Topology.IsInducing.subtypeVal.isCompact_iff).mpr (by rw [this]; exact hK)
        exact himg
      exact h2
    have hunif := htend K' hK'_comp
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with g hg z hz
    have hz' : (⟨z, hKU hz⟩ : U) ∈ K' := hz
    rw [extendZero_apply f (hKU hz), extendZero_apply g (hKU hz)]
    exact hg ⟨z, hKU hz⟩ hz'
  have hev : ∀ᶠ g in 𝓝 f ⊓ 𝓟 {g : C(U, ℂ) | IsHolomorphic U g},
      DifferentiableOn ℂ (extendZero U g) U :=
    Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ hg => hg)
  exact hloc.differentiableOn hev hU

private lemma continuous_contourIntegral {U : Set ℂ} (p : Polynomial ℂ) {γ : ℝ → ℂ}
    (hγ : IsSmoothClosedCurve U γ) :
    Continuous (fun f : C(U, ℂ) => contourIntegral U p f γ) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [Metric.continuousAt_iff']
  intro ε hε
  let γU : ℝ → U := fun t => ⟨γ t, hγ.2.2 t⟩
  have hγU_cont : Continuous γU := hγ.1.continuous.subtype_mk hγ.2.2
  let K : Set U := γU '' Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image hγU_cont
  have hweight_cont : Continuous (fun t => ‖p.eval (γ t) * deriv γ t‖) :=
    ((p.continuous.comp hγ.1.continuous).mul (hγ.1.continuous_deriv (by simp))).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hweight_cont.continuousOn
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  have hM_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p.eval (γ t) * deriv γ t‖ ≤ M' := fun t ht => by
    have h1 := hM t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    linarith [le_max_left M 0]
  have htend : Tendsto (fun g : C(U, ℂ) => g) (𝓝 f) (𝓝 f) := tendsto_id
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at htend
  have hunif := Metric.tendstoUniformlyOn_iff.mp (htend K hK) (ε / (2 * M')) (by positivity)
  filter_upwards [hunif] with g hg
  rw [dist_eq_norm]
  unfold contourIntegral
  have hcont_fn : ∀ h : C(U, ℂ),
      IntervalIntegrable (fun t => p.eval (γ t) * extendZero U h (γ t) * deriv γ t) volume 0 1 := by
    intro h
    have hc : Continuous (fun t => extendZero U h (γ t)) := by
      have : (fun t => extendZero U h (γ t)) = fun t => h (γU t) := by
        ext t; exact extendZero_apply h (hγ.2.2 t)
      rw [this]
      exact h.continuous.comp hγU_cont
    exact (((p.continuous.comp hγ.1.continuous).mul hc).mul
      (hγ.1.continuous_deriv (by simp))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub (hcont_fn g) (hcont_fn f)]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖p.eval (γ t) * extendZero U g (γ t) * deriv γ t -
        p.eval (γ t) * extendZero U f (γ t) * deriv γ t‖ ≤ ε / 2 := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hfact : p.eval (γ t) * extendZero U g (γ t) * deriv γ t -
        p.eval (γ t) * extendZero U f (γ t) * deriv γ t =
        (p.eval (γ t) * deriv γ t) * (extendZero U g (γ t) - extendZero U f (γ t)) := by ring
    rw [hfact, norm_mul, extendZero_apply g (hγ.2.2 t), extendZero_apply f (hγ.2.2 t)]
    have hdg := hg (γU t) ⟨t, ht_icc, rfl⟩
    rw [dist_comm, dist_eq_norm] at hdg
    calc ‖p.eval (γ t) * deriv γ t‖ * ‖g (γU t) - f (γU t)‖
        ≤ M' * (ε / (2 * M')) := by
          exact mul_le_mul (hM_le t ht_icc) hdg.le (norm_nonneg _) hM'_pos.le
      _ = ε / 2 := by field_simp
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hbound
  rw [sub_zero, abs_one, mul_one] at hle
  exact lt_of_le_of_lt hle (half_lt_self hε)

private lemma isClosed_L {U : Set ℂ} (hU : IsOpen U) (n : ℕ) : IsClosed (L U n) := by
  rw [char_L hU n]
  have hEq : {f : C(U, ℂ) | IsHolomorphic U f ∧
      ∀ (p : Polynomial ℂ), p.degree < (n : WithBot ℕ) →
      ∀ (γ : ℝ → ℂ), IsSmoothClosedCurve U γ → contourIntegral U p f γ = 0} =
      {f : C(U, ℂ) | IsHolomorphic U f} ∩
      ⋂ (p : Polynomial ℂ) (_ : p.degree < (n : WithBot ℕ))
        (γ : ℝ → ℂ) (_ : IsSmoothClosedCurve U γ),
        (fun f : C(U, ℂ) => contourIntegral U p f γ) ⁻¹' {0} := by
    ext f
    simp
  rw [hEq]
  refine (isClosed_holomorphic hU).inter ?_
  refine isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_iInter fun γ => isClosed_iInter fun hγ => ?_
  exact isClosed_singleton.preimage (continuous_contourIntegral p hγ)

end OMA.S_mo_509427.Proof

theorem OMA.solution : type_of% @OMA.S_mo_509427.main := by
  intro U hU
  refine ⟨OMA.S_mo_509427.Proof.char_L hU, ?_, OMA.S_mo_509427.Proof.isClosed_L hU, ?_⟩
  · ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hf
      have h0 := hf 0
      rw [OMA.S_mo_509427.Proof.char_L hU 0] at h0
      refine ⟨h0.1, fun p γ hγ => ?_⟩
      have hn := hf (p.natDegree + 1)
      rw [OMA.S_mo_509427.Proof.char_L hU (p.natDegree + 1)] at hn
      refine hn.2 p ?_ γ hγ
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    · rintro ⟨hfH, hf_int⟩ n
      rw [OMA.S_mo_509427.Proof.char_L hU n]
      exact ⟨hfH, fun p _ γ hγ => hf_int p γ hγ⟩
  · exact isClosed_iInter (OMA.S_mo_509427.Proof.isClosed_L hU)
