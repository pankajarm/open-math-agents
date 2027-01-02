import OMAStatements.S_mo_335432_c2
import Mathlib

namespace mo_335432_c2_proof

open MeasureTheory
open OMA.S_mo_335432_c2

theorem quot {u w : ℂ → ℝ} {u' w' : ℂ →L[ℝ] ℝ} {z : ℂ} (hu : HasFDerivAt u u' z)
    (hw : HasFDerivAt w w' z) (h : w z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun y => u y / w y) z v = (u' v * w z - u z * w' v) / w z ^ 2 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add z
  have hz : z + (0:ℝ) • v = z := by simp
  have hdiff : DifferentiableAt ℝ (fun y => u y / w y) z := by
    simp only [div_eq_mul_inv]
    exact hu.differentiableAt.mul (hw.differentiableAt.inv h)
  have a1 : HasDerivAt (fun t : ℝ => u (z + t • v)) (u' v) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) (f := fun t : ℝ => z + t • v) (by simpa using hu) hl
  have a2 : HasDerivAt (fun t : ℝ => w (z + t • v)) (w' v) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) (f := fun t : ℝ => z + t • v) (by simpa using hw) hl
  have a3 : HasDerivAt (fun t : ℝ => u (z + t • v) / w (z + t • v))
      (fderiv ℝ (fun y => u y / w y) z v) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0:ℝ)) (f := fun t : ℝ => z + t • v)
      (l := fun y => u y / w y) (by simpa using hdiff.hasFDerivAt) hl
  have a4 := a1.fun_div a2 (by simpa using h)
  simpa using a3.unique a4

theorem loc {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hp : ∀ z ∈ U, 0 < (f z).im) {z : ℂ} (hz : z ∈ U) :
    ContDiffAt ℝ 1 (fun w => (deriv f w).im / (f w).im) z ∧
    ContDiffAt ℝ 1 (fun w => (deriv f w).re / (f w).im) z ∧
    fderiv ℝ (fun w => (deriv f w).im / (f w).im) z 1 +
      fderiv ℝ (fun w => (deriv f w).re / (f w).im) z Complex.I =
      -(((deriv f z).im / (f z).im) ^ 2 + ((deriv f z).re / (f z).im) ^ 2) := by
  have hn := hU.mem_nhds hz
  have h1 : ContDiffAt ℝ 1 f z :=
    ((hf.contDiffOn hU (n := 1)).contDiffAt hn).restrict_scalars ℝ
  have hf2 := hf.deriv hU
  have h2 : ContDiffAt ℝ 1 (deriv f) z :=
    ((hf2.contDiffOn hU (n := 1)).contDiffAt hn).restrict_scalars ℝ
  have hne := (hp z hz).ne'
  have him : ContDiffAt ℝ 1 (fun w => (f w).im) z := Complex.imCLM.contDiff.contDiffAt.comp z h1
  have him2 : ContDiffAt ℝ 1 (fun w => (deriv f w).im) z := Complex.imCLM.contDiff.contDiffAt.comp z h2
  have hre2 : ContDiffAt ℝ 1 (fun w => (deriv f w).re) z := Complex.reCLM.contDiff.contDiffAt.comp z h2
  refine ⟨him2.div him hne, hre2.div him hne, ?_⟩
  have d1 := ((hf.differentiableAt hn).hasDerivAt).hasFDerivAt.restrictScalars ℝ
  have d2 := ((hf2.differentiableAt hn).hasDerivAt).hasFDerivAt.restrictScalars ℝ
  have e1 := (Complex.imCLM.hasFDerivAt (x := f z)).comp z d1
  have e2 := (Complex.imCLM.hasFDerivAt (x := deriv f z)).comp z d2
  have e3 := (Complex.reCLM.hasFDerivAt (x := deriv f z)).comp z d2
  have k1 := quot e2 e1 hne 1
  have k2 := quot e3 e1 hne Complex.I
  simp only [Function.comp_def, Complex.imCLM_apply, Complex.reCLM_apply] at k1 k2
  rw [k1, k2]
  simp
  field_simp
  ring

theorem int0 {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (v : ℂ) :
    Integrable (fun z => fderiv ℝ g z v) ∧ ∫ z, fderiv ℝ g z v = 0 := by
  have hi : Integrable (fun z => fderiv ℝ g z v) :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) v)
  refine ⟨hi, ?_⟩
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ)) (𝕜 := ℝ)
    (f := fun _ : ℂ => (1:ℝ)) (g := g) (v := v) (by simp) (by simpa using hi)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hs) (by simp)
    (fun x _ => hg.differentiable (by simp) x)
  simpa using this

theorem glob {M : Set ℂ} {P φ : ℂ → ℝ} (hP : ∀ z ∈ M, ContDiffAt ℝ 1 P z) (hφ : ContDiff ℝ 1 φ)
    (hs : tsupport φ ⊆ M) : ContDiff ℝ 1 (fun z => φ z * P z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact hφ.contDiffAt.mul (hP z (hs hz))
  · have : (fun z => φ z * P z) =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem cacc {M : Set ℂ} {P Q φ : ℂ → ℝ} (hP : ∀ z ∈ M, ContDiffAt ℝ 1 P z)
    (hQ : ∀ z ∈ M, ContDiffAt ℝ 1 Q z)
    (hPQ : ∀ z ∈ M, fderiv ℝ P z 1 + fderiv ℝ Q z Complex.I = -(P z ^ 2 + Q z ^ 2))
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ M) :
    Integrable (fun z => φ z ^ 2 * (P z ^ 2 + Q z ^ 2)) ∧
    ∫ z, φ z ^ 2 * (P z ^ 2 + Q z ^ 2) ≤
      4 * ∫ z, ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z Complex.I) ^ 2) := by
  have gP := glob hP hφ hs
  have gQ := glob hQ hφ hs
  have gP2 : ContDiff ℝ 1 (fun z => φ z * (φ z * P z)) := hφ.mul gP
  have gQ2 : ContDiff ℝ 1 (fun z => φ z * (φ z * Q z)) := hφ.mul gQ
  have cP : HasCompactSupport (fun z => φ z * (φ z * P z)) := hc.mul_right
  have cQ : HasCompactSupport (fun z => φ z * (φ z * Q z)) := hc.mul_right
  obtain ⟨iP, zP⟩ := int0 gP2 cP 1
  obtain ⟨iQ, zQ⟩ := int0 gQ2 cQ Complex.I
  have i1 : Integrable (fun z => φ z ^ 2 * (P z ^ 2 + Q z ^ 2)) := by
    have e : (fun z => φ z ^ 2 * (P z ^ 2 + Q z ^ 2)) =
        fun z => φ z * (P z * (φ z * P z) + Q z * (φ z * Q z)) := by funext z; ring
    have hcs : HasCompactSupport (fun z => φ z ^ 2 * (P z ^ 2 + Q z ^ 2)) := by
      rw [e]; exact hc.mul_right
    refine Continuous.integrable_of_hasCompactSupport ?_ hcs
    have e2 : (fun z => φ z ^ 2 * (P z ^ 2 + Q z ^ 2)) =
        fun z => (φ z * P z) ^ 2 + (φ z * Q z) ^ 2 := by funext z; ring
    rw [e2]
    exact (gP.continuous.pow 2).add (gQ.continuous.pow 2)
  have i2 : ∀ v, Integrable (fun z => (fderiv ℝ φ z v) ^ 2) := by
    intro v
    have h1 : Continuous fun z => fderiv ℝ φ z v :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    refine (h1.pow 2).integrable_of_hasCompactSupport ?_
    have := (hc.fderiv_apply (𝕜 := ℝ) v)
    simp only [pow_two]
    exact this.mul_right
  have i3 : Integrable (fun z => (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z Complex.I) ^ 2) :=
    (i2 1).add (i2 Complex.I)
  have i4 : Integrable (fun z => fderiv ℝ (fun z => φ z * (φ z * P z)) z 1 +
      fderiv ℝ (fun z => φ z * (φ z * Q z)) z Complex.I) := iP.add iQ
  refine ⟨i1, ?_⟩
  have pt : ∀ z, φ z ^ 2 * (P z ^ 2 + Q z ^ 2) ≤
      4 * ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z Complex.I) ^ 2) +
      (-2) * (fderiv ℝ (fun z => φ z * (φ z * P z)) z 1 +
        fderiv ℝ (fun z => φ z * (φ z * Q z)) z Complex.I) := by
    intro z
    by_cases hz : z ∈ tsupport φ
    · have hM := hs hz
      have dφ := hφ.differentiable (by simp) z
      have dP := (hP z hM).differentiableAt (by simp)
      have dQ := (hQ z hM).differentiableAt (by simp)
      have h := hPQ z hM
      rw [fderiv_fun_mul dφ (dφ.fun_mul dP), fderiv_fun_mul dφ (dφ.fun_mul dQ), fderiv_fun_mul dφ dP,
        fderiv_fun_mul dφ dQ]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      generalize fderiv ℝ φ z 1 = a at *
      generalize fderiv ℝ φ z Complex.I = b at *
      generalize fderiv ℝ P z 1 = p at *
      generalize fderiv ℝ Q z Complex.I = q at *
      have hp : p = -(P z ^ 2 + Q z ^ 2) - q := by linarith
      subst hp
      linear_combination (- (φ z * P z - 2 * a) ^ 2 - (φ z * Q z - 2 * b) ^ 2)*0 + sq_nonneg (φ z * P z - 2 * a) + sq_nonneg (φ z * Q z - 2 * b)
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hz' : ∀ R : ℂ → ℝ, fderiv ℝ (fun z => φ z * (φ z * R z)) z = 0 := by
        intro R
        have : (fun z => φ z * (φ z * R z)) =ᶠ[nhds z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
          rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
        rw [this.fderiv_eq]; simp
      rw [hz' P, hz' Q, h0]
      simp; positivity
  have := integral_mono i1 ((i3.const_mul 4).add (i4.const_mul (-2))) pt
  refine this.trans ?_
  have e : ∫ z, (4 * ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z Complex.I) ^ 2) +
      (-2) * (fderiv ℝ (fun z => φ z * (φ z * P z)) z 1 +
        fderiv ℝ (fun z => φ z * (φ z * Q z)) z Complex.I)) =
      4 * ∫ z, ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z Complex.I) ^ 2) := by
    rw [integral_add (i3.const_mul 4) (i4.const_mul (-2)), integral_const_mul,
      integral_const_mul, integral_add iP iQ, zP, zQ]
    simp
  exact e.le

theorem same {M : Set ℂ} {ι : Type} (F : MultiValued M ι) {i j : ι} {z : ℂ} (hi : z ∈ F.U i)
    (hj : z ∈ F.U j) : deriv (F.f i) z / ((F.f i z).im : ℂ) = deriv (F.f j) z / ((F.f j z).im : ℂ) := by
  obtain ⟨a, b, ha, h⟩ := F.monodromy i j z ⟨hi, hj⟩
  have h1 : deriv (F.f i) z = (a : ℂ) ^ 2 * deriv (F.f j) z := by
    rw [Filter.EventuallyEq.deriv_eq (f := fun w => (a : ℂ) ^ 2 * F.f j w + b) h, deriv_add_const, deriv_const_mul]
    exact (F.holo j).differentiableAt ((F.isOpen j).mem_nhds hj)
  have h2 : (F.f i z).im = a ^ 2 * (F.f j z).im := by
    have h0 : F.f i z = (a : ℂ) ^ 2 * F.f j z + b :=
      Filter.Eventually.self_of_nhds (p := fun w => F.f i w = (a : ℂ) ^ 2 * F.f j w + b) h
    rw [h0, Complex.add_im, Complex.ofReal_im, add_zero, ← Complex.ofReal_pow,
      Complex.im_ofReal_mul]
  rw [h1, h2]
  have : (a : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos ha 2).ne'
  push_cast
  rw [mul_div_mul_left _ _ this]

theorem par_univ : Parabolic Set.univ := by
  intro K hK _ ε hε
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ K ⊆ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
    exact ⟨max R 1, by positivity, hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  let s : ℕ → ℝ := fun k => (R * 2 ^ k)⁻¹
  have hs : ∀ k, 0 < s k := fun k => by positivity
  let χ : ℕ → ℂ → ℝ := fun k z => b (s k • z)
  have hχ : ∀ k, ContDiff ℝ 1 (χ k) := fun k => hb.comp (contDiff_const_smul (s k))
  have hχc : ∀ k, HasCompactSupport (χ k) := fun k =>
    b.hasCompactSupport.comp_smul (hs k).ne'
  have hd : ∀ k z v, fderiv ℝ (χ k) z v = s k * fderiv ℝ b (s k • z) v := by
    intro k z v
    have h1 : HasFDerivAt (fun z : ℂ => s k • z) (s k • ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_id z).const_smul (s k)
    have h2 := ((hb.differentiable (by simp) (s k • z)).hasFDerivAt).comp z h1
    have h3 : fderiv ℝ (χ k) z = _ := h2.fderiv
    rw [h3]; simp
  let E : (ℂ → ℝ) → ℂ → ℝ := fun g z => (fderiv ℝ g z 1) ^ 2 + (fderiv ℝ g z Complex.I) ^ 2
  have hE : ∀ k, ∫ z, E (χ k) z = ∫ z, E b z := by
    intro k
    have e : ∀ z, E (χ k) z = s k ^ 2 * E b (s k • z) := by
      intro z; simp only [E, hd]; ring
    simp only [e]
    rw [integral_const_mul, Measure.integral_comp_smul volume (E b) (s k)]
    have := (hs k).ne'
    simp only [Complex.finrank_real_complex, smul_eq_mul, abs_inv, abs_pow, sq_abs]
    field_simp
  have hEi : ∀ k, Integrable (E (χ k)) := by
    intro k
    have h : ∀ v, Integrable (fun z => (fderiv ℝ (χ k) z v) ^ 2) := by
      intro v
      have h1 : Continuous fun z => fderiv ℝ (χ k) z v :=
        ((hχ k).continuous_fderiv (by simp)).clm_apply continuous_const
      refine (h1.pow 2).integrable_of_hasCompactSupport ?_
      have := ((hχc k).fderiv_apply (𝕜 := ℝ) v)
      simp only [pow_two]
      exact this.mul_right
    exact (h 1).add (h Complex.I)
  -- the derivative of `χ k` vanishes off the annulus
  have hin : ∀ k z, ‖z‖ < R * 2 ^ k → fderiv ℝ (χ k) z = 0 := by
    intro k z hz
    have : χ k =ᶠ[nhds z] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      refine b.one_of_mem_closedBall ?_
      have hw' : ‖w‖ < R * 2 ^ k := hw
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hs k).le, s]
      change _ ≤ (1:ℝ)
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    rw [this.fderiv_eq]; simp
  have hout : ∀ k z, R * 2 ^ (k + 1) < ‖z‖ → fderiv ℝ (χ k) z = 0 := by
    intro k z hz
    have : χ k =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      refine b.zero_of_le_dist ?_
      have hw' : R * 2 ^ (k + 1) < ‖w‖ := hw
      simp only [dist_zero_right, norm_smul, Real.norm_of_nonneg (hs k).le, s]
      change (2:ℝ) ≤ _
      rw [le_inv_mul_iff₀ (by positivity)]; rw [pow_succ] at hw'; linarith
    rw [this.fderiv_eq]; simp
  have horth : ∀ᵐ z : ℂ, ∀ j k : ℕ, j < k → ∀ v v', fderiv ℝ (χ j) z v * fderiv ℝ (χ k) z v' = 0 := by
    have hnull : ∀ᵐ z : ℂ, ∀ k : ℕ, ‖z‖ ≠ R * 2 ^ k := by
      rw [ae_all_iff]; intro k
      have := Measure.addHaar_sphere (volume : Measure ℂ) 0 (R * 2 ^ k)
      filter_upwards [compl_mem_ae_iff.mpr this] with z hz h
      exact hz (by simpa using h)
    filter_upwards [hnull] with z hz j k hjk v v'
    rcases lt_or_gt_of_ne (hz k) with h | h
    · rw [hin k z h]; simp
    · have : R * 2 ^ (j + 1) < ‖z‖ :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hjk) hR0.le) h
      rw [hout j z this]; simp
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ z, E b z) / ε)
  have hEb : 0 ≤ ∫ z, E b z := integral_nonneg fun z => by positivity
  have hN0 : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  let φ : ℂ → ℝ := fun z => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, χ k z
  have hφd : ∀ z v, fderiv ℝ φ z v = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, fderiv ℝ (χ k) z v := by
    intro z v
    have h1 : ∀ k ∈ Finset.range N, DifferentiableAt ℝ (χ k) z := fun k _ =>
      (hχ k).differentiable (by simp) z
    have h2 : fderiv ℝ φ z = (N : ℝ)⁻¹ • fderiv ℝ (fun z => ∑ k ∈ Finset.range N, χ k z) z :=
      fderiv_const_mul (DifferentiableAt.fun_sum h1) _
    rw [h2, fderiv_fun_sum h1]
    simp [sum_apply]
  refine ⟨φ, contDiff_const.mul (ContDiff.sum fun k _ => hχ k), ?_, Set.subset_univ _, ?_, ?_⟩
  · refine HasCompactSupport.mul_left (f := fun _ : ℂ => (N : ℝ)⁻¹) ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((Finset.range N).isCompact_biUnion fun k _ => hχc k) ?_
    intro z hz
    obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact Set.mem_biUnion hk (subset_tsupport _ hk')
  · intro z hz
    have hz' : ‖z‖ ≤ R := by simpa using hR hz
    have : ∀ k ∈ Finset.range N, χ k z = 1 := by
      intro k _
      refine b.one_of_mem_closedBall ?_
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hs k).le, s]
      change _ ≤ (1:ℝ)
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact hz'.trans (le_mul_of_one_le_right hR0.le (one_le_pow₀ (by norm_num)))
    simp only [φ]
    rw [Finset.sum_congr rfl this]
    simp [hN0.ne']
  · have sq : ∀ᵐ z : ℂ, E φ z = (N : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range N, E (χ k) z := by
      filter_upwards [horth] with z hz
      have h : ∀ v, (∑ k ∈ Finset.range N, fderiv ℝ (χ k) z v) ^ 2 =
          ∑ k ∈ Finset.range N, (fderiv ℝ (χ k) z v) ^ 2 := by
        intro v
        rw [pow_two, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_eq_single j (fun k _ hkj => ?_) (fun h => absurd hj h), pow_two]
        rcases lt_or_gt_of_ne hkj with h | h
        · rw [mul_comm]; exact hz k j h v v
        · exact hz j k h v v
      simp only [E, hφd, mul_pow, h, Finset.sum_add_distrib]
      ring
    change ∫ z, E φ z < ε
    rw [integral_congr_ae sq, integral_const_mul, integral_finsetSum _ fun k _ => hEi k]
    simp only [hE, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [div_lt_iff₀ hε] at hN
    have : (N : ℝ)⁻¹ ^ 2 * (N * ∫ z, E b z) = (∫ z, E b z) / N := by field_simp
    rw [this, div_lt_iff₀ hN0]; linarith

end mo_335432_c2_proof

open MeasureTheory
open OMA.S_mo_335432_c2
open mo_335432_c2_proof

theorem OMA.solution : type_of% @OMA.S_mo_335432_c2.main := by
  classical
  refine ⟨par_univ, ?_⟩
  intro M ι F
  have hM : ∀ z ∈ M, ∃ i, z ∈ F.U i := fun z hz => by
    rw [← F.cover] at hz; exact Set.mem_iUnion.mp hz
  have hUM : ∀ i, F.U i ⊆ M := fun i => by
    conv_rhs => rw [← F.cover]
    exact Set.subset_iUnion _ i
  let G : ℂ → ℂ := fun z => if h : z ∈ M then
    deriv (F.f (hM z h).choose) z / ((F.f (hM z h).choose z).im : ℂ) else 0
  have hG : ∀ i, ∀ z ∈ F.U i, G z = deriv (F.f i) z / ((F.f i z).im : ℂ) := by
    intro i z hz
    have h := hUM i hz
    simp only [G, h, dif_pos]
    exact same F (hM z h).choose_spec hz
  have hPQ : ∀ z ∈ M, ContDiffAt ℝ 1 (fun w => (G w).im) z ∧ ContDiffAt ℝ 1 (fun w => (G w).re) z ∧
      fderiv ℝ (fun w => (G w).im) z 1 + fderiv ℝ (fun w => (G w).re) z Complex.I =
        -((G z).im ^ 2 + (G z).re ^ 2) := by
    intro z hz
    obtain ⟨i, hi⟩ := hM z hz
    obtain ⟨h1, h2, h3⟩ := loc (F.isOpen i) (F.holo i) (F.im_pos i) hi
    have e1 : (fun w => (G w).im) =ᶠ[nhds z] fun w => (deriv (F.f i) w).im / (F.f i w).im := by
      filter_upwards [(F.isOpen i).mem_nhds hi] with w hw
      rw [hG i w hw, Complex.div_ofReal_im]
    have e2 : (fun w => (G w).re) =ᶠ[nhds z] fun w => (deriv (F.f i) w).re / (F.f i w).im := by
      filter_upwards [(F.isOpen i).mem_nhds hi] with w hw
      rw [hG i w hw, Complex.div_ofReal_re]
    refine ⟨h1.congr_of_eventuallyEq e1, h2.congr_of_eventuallyEq e2, ?_⟩
    rw [e1.fderiv_eq, e2.fderiv_eq, h3, hG i z hi, Complex.div_ofReal_im, Complex.div_ofReal_re]
  have hn : ∀ z, ‖G z‖ ^ 2 = (G z).im ^ 2 + (G z).re ^ 2 := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have est : ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ M →
        Integrable (fun z => φ z ^ 2 * ‖G z‖ ^ 2) ∧
        ∫ z, φ z ^ 2 * ‖G z‖ ^ 2 ≤
          4 * ∫ z, ((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z Complex.I) ^ 2) := by
    intro φ h1 h2 h3
    simp only [hn]
    exact cacc (fun z hz => (hPQ z hz).1) (fun z hz => (hPQ z hz).2.1) (fun z hz => (hPQ z hz).2.2) h1 h2 h3
  refine ⟨⟨G, hG, est⟩, fun hpar i z hz => ?_⟩
  by_contra hne
  have hz' := hUM i hz
  have hG0 : 0 < ‖G z‖ ^ 2 := by
    have : G z ≠ 0 := by
      rw [hG i z hz]
      exact div_ne_zero hne (by exact_mod_cast (F.im_pos i z hz).ne')
    positivity
  have hcont : ContinuousAt (fun w => ‖G w‖ ^ 2) z := by
    simp only [hn]
    exact ((hPQ z hz').1.continuousAt.pow 2).add ((hPQ z hz').2.1.continuousAt.pow 2)
  set δ := ‖G z‖ ^ 2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hev : ∀ᶠ w in nhds z, δ < ‖G w‖ ^ 2 ∧ w ∈ F.U i :=
    (hcont.eventually (lt_mem_nhds (by linarith : δ < ‖G z‖ ^ 2))).and ((F.isOpen i).mem_nhds hz)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hev
  have hvol : 0 < volume.real (Metric.closedBall z r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := hpar (Metric.closedBall z r) (isCompact_closedBall _ _)
    (fun w hw => hUM i (hball hw).2) (δ * volume.real (Metric.closedBall z r) / 4) (by positivity)
  obtain ⟨hi, hle⟩ := est φ h1 h2 h3
  have low : δ * volume.real (Metric.closedBall z r) ≤ ∫ w, φ w ^ 2 * ‖G w‖ ^ 2 := by
    have a1 : ∫ w in Metric.closedBall z r, δ ≤ ∫ w in Metric.closedBall z r, φ w ^ 2 * ‖G w‖ ^ 2 := by
      refine setIntegral_mono_on ?_ hi.integrableOn measurableSet_closedBall fun w hw => ?_
      · exact integrableOn_const measure_closedBall_lt_top.ne
      · rw [h4 w hw]; linarith [(hball hw).1]
    have a2 := setIntegral_le_integral (s := Metric.closedBall z r) hi
      (Filter.Eventually.of_forall fun w => by positivity)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at a1
    exact a1.trans a2
  linarith
