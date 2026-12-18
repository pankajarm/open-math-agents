import OMAStatements.S_mo_177308

open Set Metric Filter Topology
open scoped Manifold ContDiff

namespace OMA.P_mo_177308

open OMA.S_mo_177308

private abbrev S4 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

private noncomputable def x0 : S4 :=
  ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    simp⟩

private noncomputable def e4 : OpenPartialHomeomorph S4 (Model 4) :=
  chartAt (Model 4) x0

private noncomputable def G (c : Model 4) (r : ℝ) (q : Model 4 × ℝ) : Target 4 :=
  fun i =>
    match i with
    | ⟨0, _⟩ => (q.1 0 - c 0) ^ 2 - (r ^ 2 / 4) * (2 * q.2 - 1)
    | ⟨1, _⟩ => q.1 1 - c 1
    | ⟨2, _⟩ => q.1 2 - c 2
    | ⟨3, _⟩ => q.1 3 - c 3

private lemma contDiff_G (c : Model 4) (r : ℝ) : ContDiff ℝ ∞ (G c r) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : Model 4 × ℝ => (q.1 0 - c 0) ^ 2 - (r ^ 2 / 4) * (2 * q.2 - 1))
    have h0 : ContDiff ℝ ∞ (fun q : Model 4 × ℝ => q.1 0) :=
      ((EuclideanSpace.proj (0 : Fin 4) : Model 4 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ)).contDiff
    exact ((h0.sub contDiff_const).pow 2).sub
      (contDiff_const.mul ((contDiff_const.mul contDiff_snd).sub contDiff_const))
  · change ContDiff ℝ ∞ (fun q : Model 4 × ℝ => q.1 1 - c 1)
    exact (((EuclideanSpace.proj (1 : Fin 4) : Model 4 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ)).contDiff).sub contDiff_const
  · change ContDiff ℝ ∞ (fun q : Model 4 × ℝ => q.1 2 - c 2)
    exact (((EuclideanSpace.proj (2 : Fin 4) : Model 4 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ)).contDiff).sub contDiff_const
  · change ContDiff ℝ ∞ (fun q : Model 4 × ℝ => q.1 3 - c 3)
    exact (((EuclideanSpace.proj (3 : Fin 4) : Model 4 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ)).contDiff).sub contDiff_const

private lemma hasFDerivAt_G (c : Model 4) (r : ℝ) (q : Model 4 × ℝ) :
    HasFDerivAt (G c r)
      (ContinuousLinearMap.pi fun i =>
        match i with
        | ⟨0, _⟩ =>
            (2 * (q.1 0 - c 0)) • ((EuclideanSpace.proj (0 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ)) -
              (r ^ 2 / 2) • (ContinuousLinearMap.snd ℝ (Model 4) ℝ)
        | ⟨1, _⟩ => (EuclideanSpace.proj (1 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ)
        | ⟨2, _⟩ => (EuclideanSpace.proj (2 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ)
        | ⟨3, _⟩ => (EuclideanSpace.proj (3 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ))
      q := by
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · change HasFDerivAt (fun p : Model 4 × ℝ => (p.1 0 - c 0) ^ 2 - (r ^ 2 / 4) * (2 * p.2 - 1)) _ q
    have h0 : HasFDerivAt (fun p : Model 4 × ℝ => p.1 0 - c 0)
        ((EuclideanSpace.proj (0 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ)) q :=
      (((EuclideanSpace.proj (0 : Fin 4) : Model 4 →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (Model 4) ℝ)).hasFDerivAt (x := q)).sub_const (c 0)
    have hsq : HasFDerivAt (fun p : Model 4 × ℝ => (p.1 0 - c 0) ^ 2)
        ((2 * (q.1 0 - c 0)) • ((EuclideanSpace.proj (0 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Model 4) ℝ))) q := by
      have := h0.pow 2
      simpa [mul_comm, pow_one] using this
    have ht : HasFDerivAt (fun p : Model 4 × ℝ => (r ^ 2 / 4) * (2 * p.2 - 1))
        ((r ^ 2 / 2) • (ContinuousLinearMap.snd ℝ (Model 4) ℝ)) q := by
      have h1 : HasFDerivAt (fun p : Model 4 × ℝ => 2 * p.2 - 1)
          ((2 : ℝ) • ContinuousLinearMap.snd ℝ (Model 4) ℝ) q :=
        (((ContinuousLinearMap.snd ℝ (Model 4) ℝ).hasFDerivAt (x := q)).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      have h2 := h1.const_mul (r ^ 2 / 4)
      have heq : (r ^ 2 / 4) • (2 : ℝ) • ContinuousLinearMap.snd ℝ (Model 4) ℝ =
          (r ^ 2 / 2) • ContinuousLinearMap.snd ℝ (Model 4) ℝ := by
        rw [smul_smul]; congr 1; ring
      rwa [heq] at h2
    exact hsq.sub ht
  · change HasFDerivAt (fun p : Model 4 × ℝ => p.1 1 - c 1) _ q
    exact (((EuclideanSpace.proj (1 : Fin 4) : Model 4 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (Model 4) ℝ)).hasFDerivAt (x := q)).sub_const (c 1)
  · change HasFDerivAt (fun p : Model 4 × ℝ => p.1 2 - c 2) _ q
    exact (((EuclideanSpace.proj (2 : Fin 4) : Model 4 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (Model 4) ℝ)).hasFDerivAt (x := q)).sub_const (c 2)
  · change HasFDerivAt (fun p : Model 4 × ℝ => p.1 3 - c 3) _ q
    exact (((EuclideanSpace.proj (3 : Fin 4) : Model 4 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ (Model 4) ℝ)).hasFDerivAt (x := q)).sub_const (c 3)

private lemma surjective_fderiv_G (c : Model 4) {r : ℝ} (hr : r ≠ 0) (q : Model 4 × ℝ) :
    Function.Surjective (fderiv ℝ (G c r) q) := by
  rw [(hasFDerivAt_G c r q).fderiv]
  intro v
  let dy : Model 4 := WithLp.toLp 2 (fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => v 1
    | ⟨2, _⟩ => v 2
    | ⟨3, _⟩ => v 3)
  let dt : ℝ := -(2 * v 0 / r ^ 2)
  refine ⟨(dy, dt), ?_⟩
  ext i
  fin_cases i
  · simp [dy, dt]
    field_simp [hr]
  · simp [dy]
  · simp [dy]
  · simp [dy]

private lemma surjective_fderiv_G_slice (c : Model 4) (r : ℝ) (y : Model 4) (hy : y 0 - c 0 ≠ 0) (t : ℝ) :
    Function.Surjective (fderiv ℝ (fun z => G c r (z, t)) y) := by
  have hcomp : HasFDerivAt (fun z => G c r (z, t))
      ((fderiv ℝ (G c r) (y, t)).comp (ContinuousLinearMap.inl ℝ (Model 4) ℝ)) y := by
    have h1 := hasFDerivAt_G c r (y, t)
    have h2 : HasFDerivAt (fun z : Model 4 => (z, t)) (ContinuousLinearMap.inl ℝ (Model 4) ℝ) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
    rw [← (hasFDerivAt_G c r (y, t)).fderiv] at h1
    exact h1.comp y h2
  rw [hcomp.fderiv, (hasFDerivAt_G c r (y, t)).fderiv]
  intro v
  let dy : Model 4 := WithLp.toLp 2 (fun i : Fin 4 =>
    match i with
    | ⟨0, _⟩ => v 0 / (2 * (y 0 - c 0))
    | ⟨1, _⟩ => v 1
    | ⟨2, _⟩ => v 2
    | ⟨3, _⟩ => v 3)
  refine ⟨dy, ?_⟩
  ext i
  fin_cases i
  · simp [dy]
    field_simp [hy]
  · simp [dy]
  · simp [dy]
  · simp [dy]

private lemma finite_regular_zero_set_absurd
    (g : Model 4 → Target 3) (y₁ : Model 4) (U : Set (Model 4))
    (hU : U ∈ 𝓝 y₁)
    (hg : ContDiffAt ℝ ∞ g y₁)
    (hg0 : g y₁ = 0)
    (hsurj : Function.Surjective (fderiv ℝ g y₁))
    (hfin : (U ∩ g ⁻¹' {0}).Finite) : False := by
  set L : Model 4 →L[ℝ] Target 3 := fderiv ℝ g y₁
  -- Since `finrank (Model 4) = 4 > 3 = finrank (Target 3)`, `ker L` is nontrivial.
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L.toLinearMap) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have hrange : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 3 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
      simp [Target]
    have hdom : Module.finrank ℝ (Model 4) = 4 := by simp [Model]
    omega
  have hker_nontriv : ∃ v : Model 4, v ≠ 0 ∧ L v = 0 := by
    by_contra h
    push_neg at h
    have hbot : LinearMap.ker L.toLinearMap = ⊥ := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨fun hv => by_contra fun hne => h v hne hv, fun hv => by rw [hv, map_zero]⟩
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  rcases hker_nontriv with ⟨v, hv_ne, hv_ker⟩
  have hker_dim1 : Module.finrank ℝ (LinearMap.ker L.toLinearMap) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have hrange : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 3 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
      simp [Target]
    have hdom : Module.finrank ℝ (Model 4) = 4 := by simp [Model]
    omega
  -- Define `Φ y = (g y, inner ℝ v (y - y₁))` from `Model 4` to `Target 3 × ℝ`.
  let Φ : Model 4 → Target 3 × ℝ := fun y => (g y, inner ℝ v (y - y₁))
  let DΦ : Model 4 →L[ℝ] Target 3 × ℝ := L.prod (innerSL ℝ v)
  have hDΦ_ker : LinearMap.ker DΦ.toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hwL : L w = 0 := congrArg Prod.fst hw
    have hwin : inner ℝ v w = 0 := congrArg Prod.snd hw
    have hspan : Submodule.span ℝ {v} = LinearMap.ker L.toLinearMap := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hv_ker
      · rw [finrank_span_singleton hv_ne, hker_dim1]
    have hw_mem : w ∈ Submodule.span ℝ {v} := by
      rw [hspan]; exact hwL
    rw [Submodule.mem_span_singleton] at hw_mem
    rcases hw_mem with ⟨c, rfl⟩
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at hwin
    have hc : c = 0 := by
      have hnorm : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
      exact (mul_eq_zero.mp hwin).resolve_right hnorm
    rw [hc, zero_smul]
  have hDΦ_range : LinearMap.range DΦ.toLinearMap = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrk := LinearMap.finrank_range_add_finrank_ker DΦ.toLinearMap
    have hker0 : Module.finrank ℝ (LinearMap.ker DΦ.toLinearMap) = 0 := by
      rw [hDΦ_ker, finrank_bot]
    have hdom : Module.finrank ℝ (Model 4) = 4 := by simp [Model]
    have hcod : Module.finrank ℝ (Target 3 × ℝ) = 4 := by simp [Target]
    omega
  let eDΦ : Model 4 ≃L[ℝ] Target 3 × ℝ :=
    ContinuousLinearEquiv.ofBijective DΦ hDΦ_ker hDΦ_range
  have hΦ_deriv : HasStrictFDerivAt Φ (eDΦ : Model 4 →L[ℝ] Target 3 × ℝ) y₁ := by
    have hg_strict : HasStrictFDerivAt g L y₁ :=
      (hg.hasStrictFDerivAt (by simp))
    have hin_strict : HasStrictFDerivAt (fun y : Model 4 => inner ℝ v (y - y₁)) (innerSL ℝ v) y₁ := by
      have h1 : HasStrictFDerivAt (fun y : Model 4 => y - y₁) (ContinuousLinearMap.id ℝ (Model 4)) y₁ :=
        (hasStrictFDerivAt_id y₁).sub_const y₁
      simpa using (innerSL ℝ v).hasStrictFDerivAt.comp y₁ h1
    exact hg_strict.prodMk hin_strict
  let φ := hΦ_deriv.toOpenPartialHomeomorph Φ
  have hsrc_mem : y₁ ∈ φ.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source hΦ_deriv
  have htgt_mem : Φ y₁ ∈ φ.target := φ.map_source hsrc_mem
  have hsymm_eq : φ.symm (Φ y₁) = y₁ := φ.left_inv hsrc_mem
  have hopen : φ.target ∈ 𝓝 (Φ y₁) := φ.open_target.mem_nhds htgt_mem
  have hU_mem : φ.symm ⁻¹' U ∈ 𝓝 (Φ y₁) :=
    φ.continuousAt_symm htgt_mem (by rwa [hsymm_eq])
  have hnhds : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (Φ y₁) := inter_mem hopen hU_mem
  rw [Metric.mem_nhds_iff] at hnhds
  rcases hnhds with ⟨δ, hδ_pos, hδ⟩
  have hmem : ∀ n : ℕ, ((0 : Target 3), δ / ((n : ℝ) + 2)) ∈ φ.target ∩ φ.symm ⁻¹' U := by
    intro n
    apply hδ
    rw [Metric.mem_ball, Prod.dist_eq]
    have hpos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ_pos (by positivity)
    have hlt : δ / ((n : ℝ) + 2) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    simp only [Φ, hg0, sub_self, inner_zero_right, Prod.dist_eq, dist_self, max_lt_iff, hδ_pos,
      true_and, Real.dist_eq, sub_zero, abs_of_pos hpos, hlt]
  have hinj : Function.Injective (fun n : ℕ => φ.symm ((0 : Target 3), δ / ((n : ℝ) + 2))) := by
    intro m n hmn
    have h1 := congrArg Φ hmn
    have hm_t : ((0 : Target 3), δ / ((m : ℝ) + 2)) ∈ φ.target := (hmem m).1
    have hn_t : ((0 : Target 3), δ / ((n : ℝ) + 2)) ∈ φ.target := (hmem n).1
    have hφm : Φ (φ.symm ((0 : Target 3), δ / ((m : ℝ) + 2))) = ((0 : Target 3), δ / ((m : ℝ) + 2)) :=
      φ.right_inv hm_t
    have hφn : Φ (φ.symm ((0 : Target 3), δ / ((n : ℝ) + 2))) = ((0 : Target 3), δ / ((n : ℝ) + 2)) :=
      φ.right_inv hn_t
    rw [hφm, hφn] at h1
    have h2 : δ / ((m : ℝ) + 2) = δ / ((n : ℝ) + 2) := congrArg Prod.snd h1
    have h3 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have hne : δ ≠ 0 := ne_of_gt hδ_pos
      have hm0 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hn0 : ((n : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hne, hm0, hn0] at h2
      linarith
    exact_mod_cast add_right_cancel h3
  have hsub : Set.range (fun n : ℕ => φ.symm ((0 : Target 3), δ / ((n : ℝ) + 2))) ⊆ U ∩ g ⁻¹' {0} := by
    rintro _ ⟨n, rfl⟩
    refine ⟨(hmem n).2, ?_⟩
    have hφn : Φ (φ.symm ((0 : Target 3), δ / ((n : ℝ) + 2))) = ((0 : Target 3), δ / ((n : ℝ) + 2)) :=
      φ.right_inv (hmem n).1
    exact congrArg Prod.fst hφn
  exact (Set.infinite_range_of_injective hinj).mono hsub hfin

private lemma main_disproof : ¬ (type_of% @OMA.S_mo_177308.main) := by
  intro hmain
  have he_src : x0 ∈ e4.source := mem_chart_source (Model 4) x0
  have he_tgt : e4 x0 ∈ e4.target := e4.map_source he_src
  have hopen_tgt : IsOpen e4.target := e4.open_target
  rcases Metric.isOpen_iff.mp hopen_tgt (e4 x0) he_tgt with ⟨r, hr_pos, hr_ball⟩
  set c : Model 4 := e4 x0
  let U : Set (S4 × ℝ) := e4.source ×ˢ Set.univ
  let F : S4 × ℝ → Target 4 := fun p => G c r (e4 p.1, p.2)
  let W : Set (S4 × ℝ) := {p ∈ U | p.2 ∈ Icc (0 : ℝ) 1 ∧ F p = 0}
  have hW_sub_U : W ⊆ U := fun _ hp => hp.1
  -- Compactness of `W`: `W` is the continuous image of `Icc (-r/2) (r/2)`.
  let γ : ℝ → S4 × ℝ := fun s =>
    (e4.symm (c + s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)), 1 / 2 + 2 * s ^ 2 / r ^ 2)
  have hball_pt : ∀ s ∈ Icc (-(r / 2)) (r / 2),
      c + s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ e4.target := by
    intro s hs
    apply hr_ball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hsingle : ‖(EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : Model 4)‖ = 1 := by simp
    rw [hsingle, mul_one]
    have habs : |s| ≤ r / 2 := abs_le.mpr hs
    linarith
  have hW_eq_img : W = γ '' Icc (-(r / 2)) (r / 2) := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨hxU, _⟩, ht, hF⟩
      have hF0 : (e4 x 0 - c 0) ^ 2 - (r ^ 2 / 4) * (2 * t - 1) = 0 := congrFun hF 0
      have hF1 : e4 x 1 - c 1 = 0 := congrFun hF 1
      have hF2 : e4 x 2 - c 2 = 0 := congrFun hF 2
      have hF3 : e4 x 3 - c 3 = 0 := congrFun hF 3
      let s : ℝ := e4 x 0 - c 0
      have hs_sq : s ^ 2 = (r ^ 2 / 4) * (2 * t - 1) := sub_eq_zero.mp hF0
      have hs_le : s ^ 2 ≤ (r / 2) ^ 2 := by
        have ht1 : 2 * t - 1 ≤ 1 := by linarith [ht.2]
        nlinarith [sq_nonneg r]
      have hs_mem : s ∈ Icc (-(r / 2)) (r / 2) := by
        have habs : |s| ≤ r / 2 := by
          rw [← abs_of_pos (half_pos hr_pos)]
          exact sq_le_sq.mp hs_le
        exact abs_le.mp habs
      refine ⟨s, hs_mem, ?_⟩
      apply Prod.ext
      · have hex : c + s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) = e4 x := by
          ext i
          fin_cases i
          · simp [s]
          · simp [sub_eq_zero.mp hF1]
          · simp [sub_eq_zero.mp hF2]
          · simp [sub_eq_zero.mp hF3]
        dsimp [γ]
        rw [hex, e4.left_inv hxU]
      · dsimp [γ]
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        field_simp [hr_ne]
        linarith
    · rintro ⟨s, hs, hst⟩
      rw [← hst]
      have hmem_tgt := hball_pt s hs
      have hsrc : e4.symm (c + s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) ∈ e4.source :=
        e4.map_target hmem_tgt
      have hright : e4 (e4.symm (c + s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) =
          c + s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := e4.right_inv hmem_tgt
      refine ⟨⟨hsrc, trivial⟩, ?_, ?_⟩
      · have hs_sq : s ^ 2 ≤ (r / 2) ^ 2 := by nlinarith [hs.1, hs.2]
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        dsimp [γ]
        constructor
        · have : 0 ≤ 2 * s ^ 2 / r ^ 2 := by positivity
          linarith
        · have : 2 * s ^ 2 / r ^ 2 ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hr_pos) two_pos]
            nlinarith
          linarith
      · ext i
        fin_cases i
        · change (e4 (e4.symm _) 0 - c 0) ^ 2 - (r ^ 2 / 4) * (2 * (1 / 2 + 2 * s ^ 2 / r ^ 2) - 1) = 0
          rw [hright]
          simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, ite_true,
            smul_eq_mul, mul_one, add_sub_cancel_left]
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          field_simp [hr_ne]
          ring
        · change e4 (e4.symm _) 1 - c 1 = 0; rw [hright]; simp
        · change e4 (e4.symm _) 2 - c 2 = 0; rw [hright]; simp
        · change e4 (e4.symm _) 3 - c 3 = 0; rw [hright]; simp
  have hW_compact : IsCompact W := by
    rw [hW_eq_img]
    refine isCompact_Icc.image_of_continuousOn ?_
    refine ContinuousOn.prodMk ?_ ?_
    · refine e4.continuousOn_symm.comp ?_ hball_pt
      exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    · exact (continuous_const.add ((continuous_const.mul (continuous_pow 2)).div_const _)).continuousOn
  -- Verify `FramedCobordism (𝓡 4) 1 W`.
  have hFramed : FramedCobordism (𝓡 4) 1 W := by
    refine ⟨hW_compact, ?_, U, F, e4.open_source.prod isOpen_univ, ?_, rfl, ?_, ?_⟩
    · intro p hp
      exact ⟨by simp [ModelWithCorners.interior_eq_univ], hp.2.1⟩
    · have he_smooth : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e4 e4.source :=
        contMDiffOn_chart
      have hpair : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ, Model 4 × ℝ) ∞
          (fun p : S4 × ℝ => (e4 p.1, p.2)) U :=
        (he_smooth.comp contMDiffOn_fst (fun p hp => hp.1)).prodMk_space contMDiffOn_snd
      exact (contDiff_G c r).contMDiff.comp_contMDiffOn hpair
    · intro p hp
      have hpU : p.1 ∈ e4.source := hp.1.1
      have hp' : (e4.symm (e4 p.1), p.2) = p := by ext <;> simp [e4.left_inv hpU]
      have hcomp : F ∘ (fun q : Model 4 × ℝ => (e4.symm q.1, q.2)) =ᶠ[𝓝 (e4 p.1, p.2)] G c r := by
        have hnhds : e4.target ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (e4 p.1, p.2) :=
          (e4.open_target.prod isOpen_univ).mem_nhds ⟨e4.map_source hpU, trivial⟩
        filter_upwards [hnhds] with q hq
        simp only [Function.comp_apply, F, e4.right_inv hq.1]
      have hsm_F : MDifferentiableAt ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ, Target 4) F (e4.symm (e4 p.1), p.2) := by
        have h1 : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ, Target 4) ∞ F U := by
          have he_smooth : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e4 e4.source := contMDiffOn_chart
          have hpair : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ, Model 4 × ℝ) ∞
              (fun p : S4 × ℝ => (e4 p.1, p.2)) U :=
            (he_smooth.comp contMDiffOn_fst (fun p hp => hp.1)).prodMk_space contMDiffOn_snd
          exact (contDiff_G c r).contMDiff.comp_contMDiffOn hpair
        rw [hp']
        exact (h1.contMDiffAt ((e4.open_source.prod isOpen_univ).mem_nhds hp.1)).mdifferentiableAt (by simp)
      have hsm_symm : MDifferentiableAt 𝓘(ℝ, Model 4 × ℝ) ((𝓡 4).prod 𝓘(ℝ))
          (fun q : Model 4 × ℝ => (e4.symm q.1, q.2)) (e4 p.1, p.2) := by
        have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e4.symm (e4 p.1) :=
          (contMDiffOn_chart_symm (I := 𝓡 4) (x := x0) (n := ∞)).contMDiffAt
            (e4.open_target.mem_nhds (e4.map_source hpU))
        have hfst : ContMDiffAt 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ Prod.fst (e4 p.1, p.2) :=
          contDiffAt_fst.contMDiffAt
        have hsnd : ContMDiffAt 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ) ∞ Prod.snd (e4 p.1, p.2) :=
          contDiffAt_snd.contMDiffAt
        exact ((h1.comp (e4 p.1, p.2) hfst).prodMk hsnd).mdifferentiableAt (by simp)
      have hchain : mfderiv 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, Target 4) (G c r) (e4 p.1, p.2) =
          (mfderiv ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ, Target 4) F (e4.symm (e4 p.1), p.2)).comp
            (mfderiv 𝓘(ℝ, Model 4 × ℝ) ((𝓡 4).prod 𝓘(ℝ))
              (fun q : Model 4 × ℝ => (e4.symm q.1, q.2)) (e4 p.1, p.2)) := by
        rw [← hcomp.mfderiv_eq]
        exact mfderiv_comp (e4 p.1, p.2) hsm_F hsm_symm
      have hsurj_G : Function.Surjective (mfderiv 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, Target 4) (G c r) (e4 p.1, p.2)) := by
        rw [mfderiv_eq_fderiv]
        exact surjective_fderiv_G c (ne_of_gt hr_pos) (e4 p.1, p.2)
      have hsurj' : Function.Surjective (mfderiv ((𝓡 4).prod 𝓘(ℝ)) 𝓘(ℝ, Target 4) F (e4.symm (e4 p.1), p.2)) := by
        intro v
        rcases hsurj_G v with ⟨w, hw⟩
        refine ⟨mfderiv 𝓘(ℝ, Model 4 × ℝ) ((𝓡 4).prod 𝓘(ℝ))
          (fun q : Model 4 × ℝ => (e4.symm q.1, q.2)) (e4 p.1, p.2) w, ?_⟩
        have hw' : (mfderiv 𝓘(ℝ, Model 4 × ℝ) 𝓘(ℝ, Target 4) (G c r) (e4 p.1, p.2)) w = v := hw
        rw [hchain] at hw'
        exact hw'
      rwa [hp'] at hsurj'
    · intro t x hx ht01
      have hxU : x ∈ e4.source := hx.1.1
      rcases ht01 with rfl | rfl
      · -- `t = 0`: impossible!
        have hF0 : (e4 x 0 - c 0) ^ 2 - (r ^ 2 / 4) * (2 * (0 : ℝ) - 1) = 0 := congrFun hx.2.2 0
        nlinarith [sq_nonneg (e4 x 0 - c 0), sq_pos_of_pos hr_pos]
      · -- `t = 1`: `(e4 x 0 - c 0)^2 = r^2 / 4 ≠ 0`!
        have hF0 : (e4 x 0 - c 0) ^ 2 - (r ^ 2 / 4) * (2 * (1 : ℝ) - 1) = 0 := congrFun hx.2.2 0
        have hy_ne : e4 x 0 - c 0 ≠ 0 := by
          intro h0
          rw [h0] at hF0
          nlinarith [sq_pos_of_pos hr_pos]
        have hcomp : (fun y => F (y, 1)) ∘ e4.symm =ᶠ[𝓝 (e4 x)] (fun z => G c r (z, 1)) := by
          filter_upwards [e4.open_target.mem_nhds (e4.map_source hxU)] with z hz
          simp only [Function.comp_apply, F, e4.right_inv hz]
        have hx' : e4.symm (e4 x) = x := e4.left_inv hxU
        have hsm_F1 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Target 4) (fun y => F (y, 1)) (e4.symm (e4 x)) := by
          rw [hx']
          have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e4 x :=
            (contMDiffOn_chart (I := 𝓡 4) (x := x0) (n := ∞)).contMDiffAt (e4.open_source.mem_nhds hxU)
          have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 × ℝ) ∞ (fun y => (e4 y, (1 : ℝ))) x :=
            h1.prodMk_space contMDiffAt_const
          exact ((contDiff_G c r).contMDiff.contMDiffAt.comp x h2).mdifferentiableAt (by simp)
        have hsm_symm : MDifferentiableAt (𝓡 4) (𝓡 4) e4.symm (e4 x) :=
          ((contMDiffOn_chart_symm (I := 𝓡 4) (x := x0) (n := ∞)).contMDiffAt
            (e4.open_target.mem_nhds (e4.map_source hxU))).mdifferentiableAt (by simp)
        have hchain : mfderiv (𝓡 4) 𝓘(ℝ, Target 4) (fun z => G c r (z, 1)) (e4 x) =
            (mfderiv (𝓡 4) 𝓘(ℝ, Target 4) (fun y => F (y, 1)) (e4.symm (e4 x))).comp
              (mfderiv (𝓡 4) (𝓡 4) e4.symm (e4 x)) := by
          rw [← hcomp.mfderiv_eq]
          exact mfderiv_comp (e4 x) hsm_F1 hsm_symm
        have hsurj_G1 : Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, Target 4) (fun z => G c r (z, 1)) (e4 x)) := by
          rw [mfderiv_eq_fderiv]
          exact surjective_fderiv_G_slice c r (e4 x) hy_ne 1
        have hsurj' : Function.Surjective (mfderiv (𝓡 4) 𝓘(ℝ, Target 4) (fun y => F (y, 1)) (e4.symm (e4 x))) := by
          intro v
          rcases hsurj_G1 v with ⟨w, hw⟩
          refine ⟨mfderiv (𝓡 4) (𝓡 4) e4.symm (e4 x) w, ?_⟩
          have hw' : ((mfderiv (𝓡 4) 𝓘(ℝ, Target 4) (fun z => G c r (z, 1)) (e4 x)) w) = v := hw
          rw [hchain] at hw'
          exact hw'
        rwa [hx'] at hsurj'
  -- `slice W 0 = ∅`, so `IsRegularZeroSet (𝓡 4) 3 (slice W 0)`.
  have hslice0 : slice W 0 = ∅ := by
    ext x
    simp only [slice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hx
    have hF0 : (e4 x 0 - c 0) ^ 2 - (r ^ 2 / 4) * (2 * (0 : ℝ) - 1) = 0 := congrFun hx.2.2 0
    nlinarith [sq_nonneg (e4 x 0 - c 0), sq_pos_of_pos hr_pos]
  have hReg0 : IsRegularZeroSet (𝓡 4) (4 - 1) (slice W 0) := by
    rw [hslice0]
    refine ⟨fun _ _ => 1, contMDiff_const, ?_, fun _ hx => False.elim hx⟩
    ext x
    simp only [mem_empty_iff_false, mem_preimage, mem_singleton_iff, false_iff]
    intro h0
    have := congrFun h0 0
    norm_num at this
  -- Apply `hmain` to get `IsRegularZeroSet (𝓡 4) 3 (slice W 1)`.
  have hReg1 := hmain 4 1 (Model 4) S4 (𝓡 4) (by omega) W hFramed hReg0
  rcases hReg1 with ⟨f, hf_smooth, hf_zero, hf_surj⟩
  -- Pick `x₁ = e4.symm (c + (r/2) • e_0) ∈ slice W 1`.
  let y₁ : Model 4 := c + (r / 2) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hy₁_tgt : y₁ ∈ e4.target := hball_pt (r / 2) ⟨by linarith, le_rfl⟩
  let x₁ : S4 := e4.symm y₁
  have hx₁_W1 : x₁ ∈ slice W 1 := by
    change (x₁, 1) ∈ W
    rw [hW_eq_img]
    refine ⟨r / 2, ⟨by linarith, le_rfl⟩, ?_⟩
    apply Prod.ext
    · rfl
    · dsimp [γ]
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      field_simp [hr_ne]
      ring
  -- Define `g : Model 4 → Target 3 := f ∘ e4.symm`.
  let g : Model 4 → Target 3 := fun y => f (e4.symm y)
  have hg_smooth : ContDiffAt ℝ ∞ g y₁ := by
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e4.symm y₁ :=
      (contMDiffOn_chart_symm (I := 𝓡 4) (x := x0)).contMDiffAt (e4.open_target.mem_nhds hy₁_tgt)
    exact (hf_smooth.contMDiffAt.comp y₁ h1).contDiffAt
  have hg0 : g y₁ = 0 := by
    have : x₁ ∈ f ⁻¹' {0} := by rw [← hf_zero]; exact hx₁_W1
    exact this
  have hsurj_g : Function.Surjective (fderiv ℝ g y₁) := by
    have h1 : MDifferentiableAt (𝓡 4) (𝓡 4) e4.symm y₁ :=
      ((contMDiffOn_chart_symm (I := 𝓡 4) (x := x0) (n := ∞)).contMDiffAt
        (e4.open_target.mem_nhds hy₁_tgt)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Target 3) f x₁ :=
      hf_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hchain : mfderiv (𝓡 4) 𝓘(ℝ, Target 3) g y₁ =
        (mfderiv (𝓡 4) 𝓘(ℝ, Target 3) f x₁).comp (mfderiv (𝓡 4) (𝓡 4) e4.symm y₁) :=
      mfderiv_comp y₁ h2 h1
    have hsurj_symm : Function.Surjective (mfderiv (𝓡 4) (𝓡 4) e4.symm y₁) := by
      have hy₁' : e4 x₁ = y₁ := e4.right_inv hy₁_tgt
      have h3 : MDifferentiableAt (𝓡 4) (𝓡 4) e4 x₁ :=
        ((contMDiffOn_chart (I := 𝓡 4) (x := x0) (n := ∞)).contMDiffAt
          (e4.open_source.mem_nhds (e4.map_target hy₁_tgt))).mdifferentiableAt (by simp)
      have hid : e4.symm ∘ e4 =ᶠ[𝓝 x₁] id := by
        filter_upwards [e4.open_source.mem_nhds (e4.map_target hy₁_tgt)] with z hz
        exact e4.left_inv hz
      have hcomp := mfderiv_comp x₁ (by rwa [hy₁']) h3
      rw [hid.mfderiv_eq, mfderiv_id] at hcomp
      have hsurj_e4x1 : Function.Surjective (mfderiv (𝓡 4) (𝓡 4) e4.symm (e4 x₁)) := by
        intro w
        refine ⟨mfderiv (𝓡 4) (𝓡 4) e4 x₁ w, ?_⟩
        have hw : (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 4) x₁)) w = w := rfl
        rw [hcomp] at hw
        exact hw
      rwa [hy₁'] at hsurj_e4x1
    intro v
    rcases hf_surj x₁ hx₁_W1 v with ⟨w, hw⟩
    rcases hsurj_symm w with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [← mfderiv_eq_fderiv]
    change (mfderiv (𝓡 4) 𝓘(ℝ, Target 3) g y₁) u = v
    rw [hchain]
    simpa [hu] using hw
  -- Finally, `e4.target ∩ g ⁻¹' {0}` has at most 2 points!
  have hfin : (e4.target ∩ g ⁻¹' {0}).Finite := by
    let y₂ : Model 4 := c + (-(r / 2)) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
    refine (Set.toFinite ({y₁, y₂} : Set (Model 4))).subset ?_
    intro y ⟨hy_tgt, hy_zero⟩
    have hx_W1 : e4.symm y ∈ slice W 1 := by
      rw [hf_zero]; exact hy_zero
    have hF : F (e4.symm y, 1) = 0 := hx_W1.2.2
    have hright : e4 (e4.symm y) = y := e4.right_inv hy_tgt
    have hF0 : (y 0 - c 0) ^ 2 - (r ^ 2 / 4) * (2 * (1 : ℝ) - 1) = 0 := by
      simpa [F, G, hright] using congrFun hF 0
    have hF1 : y 1 - c 1 = 0 := by simpa [F, G, hright] using congrFun hF 1
    have hF2 : y 2 - c 2 = 0 := by simpa [F, G, hright] using congrFun hF 2
    have hF3 : y 3 - c 3 = 0 := by simpa [F, G, hright] using congrFun hF 3
    have hsq : (y 0 - c 0) ^ 2 = (r / 2) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      ext i
      fin_cases i
      · simp [y₁]; linarith
      · simp [y₁]; linarith
      · simp [y₁]; linarith
      · simp [y₁]; linarith
    · right
      ext i
      fin_cases i
      · simp [y₂]; linarith
      · simp [y₂]; linarith
      · simp [y₂]; linarith
      · simp [y₂]; linarith
  exact finite_regular_zero_set_absurd g y₁ e4.target (e4.open_target.mem_nhds hy₁_tgt)
    hg_smooth hg0 hsurj_g hfin

end OMA.P_mo_177308

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177308.main) :=
  OMA.P_mo_177308.main_disproof
