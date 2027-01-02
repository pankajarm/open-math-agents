import OMAStatements.S_mo_21453_c2
import Mathlib

/-!
Take `f (h, k) = φ h ψ k` and `g (h, k) = φ h` with `φ ≥ 0` a bump function on `H` and `ψ` a nonconstant continuous
function on `K` of integral zero (Urysohn, then subtract the mean). By Fubini the convolution is a multiple of `∫ ψ = 0`.
-/

namespace ConvZeroProof

open MeasureTheory

lemma zero_mean (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [ν.IsHaarMeasure] [Nontrivial K] :
    ∃ ψ : K → ℝ, Continuous ψ ∧ (∃ k, ψ k ≠ 0) ∧ ∫ k, ψ k ∂ν = 0 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne K
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isCompact (isCompact_singleton (x := a))
    (isClosed_singleton (x := b)) (Set.disjoint_singleton.mpr hab)
  set m := (ν Set.univ).toReal
  have hm : 0 < m := ENNReal.toReal_pos (isOpen_univ.measure_ne_zero ν Set.univ_nonempty)
    (measure_ne_top ν _)
  set c := (∫ k, u k ∂ν) / m
  refine ⟨fun k => u k - c, u.continuous.sub continuous_const, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 := hcon a
    have h2 := hcon b
    rw [hu0 rfl] at h1
    rw [hu1 rfl] at h2
    simp only [Pi.zero_apply, Pi.one_apply] at h1 h2
    linarith
  · have hi : Integrable (fun k => u k) ν := u.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi (integrable_const c), integral_const, smul_eq_mul]
    simp only [Measure.real, c, m]
    have hm' : (ν Set.univ).toReal ≠ 0 := hm.ne'
    rw [mul_div_cancel₀ _ hm', sub_self]

end ConvZeroProof

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_21453_c2.main := by
  intro H K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ ν _ _
  obtain ⟨φ, hφc, hφ0, hφ1⟩ := exists_continuous_nonneg_pos (1 : H)
  obtain ⟨ψ, hψc, ⟨k0, hk0⟩, hψ⟩ := ConvZeroProof.zero_mean K ν
  have hcs : ∀ F : H × K → ℝ, (∀ z, φ z.1 = 0 → F z = 0) → HasCompactSupport F := by
    intro F hF
    refine HasCompactSupport.intro (hφc.isCompact.prod isCompact_univ) ?_
    intro z hz
    apply hF
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hz ⟨h, Set.mem_univ _⟩
  set f : H × K → ℝ := fun z => φ z.1 * ψ z.2
  set g : H × K → ℝ := fun z => φ z.1
  have fc : Continuous f := (φ.continuous.comp continuous_fst).mul (hψc.comp continuous_snd)
  have gc : Continuous g := φ.continuous.comp continuous_fst
  have fs : HasCompactSupport f := hcs f (fun z h => by simp [f, h])
  have gs : HasCompactSupport g := hcs g (fun z h => by simp [g, h])
  refine ⟨f, g, fc, gc, fs, gs, fun p => ⟨fc.memLp_of_hasCompactSupport fs, gc.memLp_of_hasCompactSupport gs⟩,
    ?_, ?_, ?_⟩
  · intro h
    have := (fc.ae_eq_iff_eq (μ.prod ν) continuous_const).mp h
    have h2 : φ 1 * ψ k0 = 0 := congrFun this (1, k0)
    rcases mul_eq_zero.mp h2 with h2 | h2
    · exact hφ1 h2
    · exact hk0 h2
  · intro h
    have := (gc.ae_eq_iff_eq (μ.prod ν) continuous_const).mp h
    have h2 := congrFun this (1, k0)
    exact hφ1 h2
  · intro x
    have e : (fun t : H × K => f t * g (t⁻¹ * x)) =
        fun t => (φ t.1 * φ (t.1⁻¹ * x.1)) * ψ t.2 := by
      funext t
      simp only [f, g, Prod.fst_mul, Prod.fst_inv]
      ring
    rw [e, integral_prod_mul (fun h => φ h * φ (h⁻¹ * x.1)) ψ, hψ, mul_zero]
