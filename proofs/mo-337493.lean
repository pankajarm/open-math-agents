import OMAStatements.S_mo_337493
import Mathlib

open scoped ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_337493.main := by
  intro U curve o hU hc ht ho
  set t := OMA.S_mo_337493.tangent curve with ht_def
  have hts : ContDiffOn ℝ ∞ t U := by
    have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ curve y) U :=
      hc.fderiv_of_isOpen hU (by simp)
    exact h1.clm_apply contDiffOn_const
  have hn : ContDiffOn ℝ ∞ (fun q => ‖t q‖⁻¹) U :=
    (hts.norm ℝ ht).inv (fun q hq => by simpa using ht q hq)
  have he1 : ContDiffOn ℝ ∞ (fun q => ‖t q‖⁻¹ • t q) U := hn.smul hts
  have he2 : ContDiffOn ℝ ∞ (fun q => o • (Complex.I * (‖t q‖⁻¹ • t q))) U :=
    (contDiffOn_const.mul he1).const_smul o
  have frame : ∀ (v e : ℂ), v ≠ 0 → e = ‖v‖⁻¹ • v →
      OMA.S_mo_337493.IsMovingFrame o v e (o • (Complex.I * e)) := by
    intro v e hv he
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hne : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]
    have hoabs : ‖o‖ = 1 := by rcases ho with h | h <;> simp [h]
    refine ⟨hne, ?_, ?_, ?_, rfl⟩
    · rw [norm_smul, norm_mul, Complex.norm_I, hne, hoabs]; norm_num
    · rw [inner_smul_right, Complex.inner]
      simp [Complex.mul_re, Complex.mul_im]
      right; ring
    · rw [he, smul_smul, mul_inv_cancel₀ hnv, one_smul]
  refine ⟨fun q => ‖t q‖⁻¹ • t q, fun q => o • (Complex.I * (‖t q‖⁻¹ • t q)), he1, he2,
    fun q hq => frame _ _ (ht q hq) rfl, ?_⟩
  intro f₁ f₂ hf
  have h1 : Set.EqOn f₁ (fun q => ‖t q‖⁻¹ • t q) U := by
    intro q hq
    obtain ⟨-, -, -, h4, -⟩ := hf q hq
    have hnv : ‖t q‖ ≠ 0 := norm_ne_zero_iff.mpr (ht q hq)
    show f₁ q = ‖t q‖⁻¹ • t q
    calc f₁ q = ‖t q‖⁻¹ • (‖t q‖ • f₁ q) := by rw [smul_smul, inv_mul_cancel₀ hnv, one_smul]
      _ = ‖t q‖⁻¹ • t q := by rw [h4]
  refine ⟨h1, fun q hq => ?_⟩
  obtain ⟨-, -, -, -, h5⟩ := hf q hq
  show f₂ q = o • (Complex.I * (‖t q‖⁻¹ • t q))
  rw [h5, h1 hq]

