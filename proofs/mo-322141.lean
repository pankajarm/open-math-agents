import OMAStatements.S_mo_322141
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by
  intro n m hn M sphere q
  have hmem : ∀ y : OMA.S_mo_322141.Space n, y ∈ sphere ↔ ‖y‖ ^ 2 = 1 := fun y => Iff.rfl
  have hsph : sphere = Metric.sphere (0 : OMA.S_mo_322141.Space n) 1 := by
    ext y
    rw [hmem, mem_sphere_zero_iff_norm]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg y) (by norm_num)
  set e : OMA.S_mo_322141.Space n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) with he_def
  have he : e ∈ sphere := by rw [hmem, he_def, PiLp.norm_single]; norm_num
  have hne : -e ∈ sphere := by rw [hmem, norm_neg]; exact he
  have hnc : ¬ Convex ℝ sphere := by
    intro hc
    have h0 := hc he hne (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [hmem] at h0
    have : (1/2 : ℝ) • e + (1/2 : ℝ) • -e = 0 := by rw [smul_neg, add_neg_cancel]
    rw [this] at h0
    simp at h0
  have hcont : ContDiff ℝ ⊤ q := by
    show ContDiff ℝ ⊤ (OMA.S_mo_322141.quartic n m M)
    unfold OMA.S_mo_322141.quartic
    have hc : ∀ i, ContDiff ℝ ⊤ (fun x : OMA.S_mo_322141.Space n => x i) :=
      fun i => contDiff_piLp_apply 2
    fun_prop
  have hcomp : IsCompact sphere := hsph ▸ isCompact_sphere 0 1
  obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn ⟨e, he⟩ hcont.continuous.continuousOn
  refine ⟨hnc, x, hx, ⟨mem_image_of_mem q hx, ?_⟩, ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hmax hy
  · have H : IsLocalExtrOn q
        {y | OMA.S_mo_322141.normSquare n y = OMA.S_mo_322141.normSquare n x} x := by
      have hs : {y | OMA.S_mo_322141.normSquare n y = OMA.S_mo_322141.normSquare n x} = sphere := by
        ext y
        change ‖y‖ ^ 2 = ‖x‖ ^ 2 ↔ ‖y‖ ^ 2 = 1
        rw [(hmem x).1 hx]
      rw [hs]
      exact hmax.localize.isExtr
    have hq' : HasStrictFDerivAt q (fderiv ℝ q x) x :=
      hcont.contDiffAt.hasStrictFDerivAt (by simp)
    have hf' : HasStrictFDerivAt (OMA.S_mo_322141.normSquare n) (2 • innerSL ℝ x) x :=
      hasStrictFDerivAt_norm_sq x
    obtain ⟨a, b, hab, h⟩ := H.exists_multipliers_of_hasStrictFDerivAt_1d hf' hq'
    rw [hf'.hasFDerivAt.fderiv]
    have hxx : inner ℝ x x = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq]; exact (hmem x).1 hx
    have hb : b ≠ 0 := by
      rintro rfl
      have ha : a ≠ 0 := by rintro rfl; exact hab rfl
      have := congrArg (fun L => L x) h
      have hx0 : x ≠ 0 := by
        intro h0; rw [h0] at hxx; simp at hxx
      simp at this
      exact ha (this.resolve_right hx0)
    refine ⟨-a / b, ?_⟩
    ext v
    have := congrArg (fun L => L v) h
    simp at this
    simp
    field_simp
    linarith
  · rintro _ ⟨y, ⟨hy, _⟩, rfl⟩; exact hmax hy
