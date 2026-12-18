import OMAStatements.S_mo_371225

namespace OMA.P_mo_371225

open Set Filter MeasureTheory OMA.S_mo_371225

private noncomputable def x₁ : E 3 := 0
private noncomputable def x₂ : E 3 := EuclideanSpace.single 0 (10 : ℝ)
private def B₁ : Set (E 3) := Metric.ball x₁ 1
private def B₂ : Set (E 3) := Metric.ball x₂ 1
private def Ω : Set (E 3) := B₁ ∪ B₂

private lemma dist_x₁_x₂ : dist x₁ x₂ = 10 := by
  rw [x₁, x₂, dist_zero_left, EuclideanSpace.single, PiLp.norm_single]
  norm_num

private lemma disjoint_B₁_B₂ : Disjoint B₁ B₂ := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  have h1 : dist y x₁ < 1 := Metric.mem_ball.mp hy1
  have h2 : dist y x₂ < 1 := Metric.mem_ball.mp hy2
  have h12 : dist x₁ x₂ ≤ dist x₁ y + dist y x₂ := dist_triangle x₁ y x₂
  rw [dist_comm x₁ y, dist_x₁_x₂] at h12
  linarith

private lemma isOpen_Ω : IsOpen Ω :=
  Metric.isOpen_ball.union Metric.isOpen_ball

private lemma isBounded_Ω : Bornology.IsBounded Ω :=
  Metric.isBounded_ball.union Metric.isBounded_ball

private lemma finiteMeasure_dx_Ω : IsFiniteMeasure (dx Ω) := by
  have hlt : volume Ω < ⊤ := isBounded_Ω.measure_lt_top
  exact ⟨by simpa [dx] using hlt⟩

private lemma smoothBoundary_ball (a : E 3) (x : E 3) (hx : x ∈ frontier (Metric.ball a 1)) :
    ∃ (U : Set (E 3)) (ρ : E 3 → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞)) ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
        ∀ y ∈ U, y ∈ Metric.ball a 1 ↔ ρ y < 0 := by
  have hnorm : ‖x - a‖ = 1 := by
    have hcl : x ∈ Metric.closedBall a 1 := Metric.closure_ball_subset_closedBall hx.1
    have hnot : x ∉ Metric.ball a 1 := by
      rw [← Metric.isOpen_ball.interior_eq]
      exact hx.2
    rw [Metric.mem_closedBall, dist_eq_norm] at hcl
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    linarith
  refine ⟨Metric.ball a 2, fun y => inner ℝ (y - a) (y - a) - 1, Metric.isOpen_ball, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, hnorm]; norm_num
  · exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).sub
      contDiff_const |>.contDiffOn
  · dsimp only; rw [real_inner_self_eq_norm_sq, hnorm]; norm_num
  · have hsub : HasFDerivAt (fun y : E 3 => y - a) (ContinuousLinearMap.id ℝ (E 3)) x :=
      (hasFDerivAt_id x).sub_const a
    have h2 := (hsub.inner ℝ hsub).sub_const (1 : ℝ)
    rw [h2.fderiv]
    intro h0
    have hval := congr_arg (fun L : E 3 →L[ℝ] ℝ => L (x - a)) h0
    simp [fderivInnerCLM_apply, hnorm] at hval
  · intro y _
    dsimp only
    rw [Metric.mem_ball, dist_eq_norm, real_inner_self_eq_norm_sq]
    have hnn : 0 ≤ ‖y - a‖ := norm_nonneg _
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

private lemma smoothBoundary_Ω : SmoothBoundary Ω := by
  intro x hx
  rcases frontier_union_subset B₁ B₂ hx with ⟨hx1, _⟩ | ⟨_, hx2⟩
  · rcases smoothBoundary_ball x₁ x hx1 with ⟨U, ρ, hUo, hxU, hρs, hρ0, hρd, hρiff⟩
    refine ⟨U ∩ Metric.ball x₁ 2, ρ, hUo.inter Metric.isOpen_ball,
      ⟨hxU, ?_⟩, hρs.mono inter_subset_left, hρ0, hρd, ?_⟩
    · have hcl : x ∈ Metric.closedBall x₁ 1 := Metric.closure_ball_subset_closedBall hx1.1
      rw [Metric.mem_closedBall] at hcl
      rw [Metric.mem_ball]; linarith
    · intro y ⟨hyU, hy2⟩
      have hnot2 : y ∉ B₂ := by
        intro hyB2
        have h1 : dist y x₁ < 2 := Metric.mem_ball.mp hy2
        have h2 : dist y x₂ < 1 := Metric.mem_ball.mp hyB2
        have h12 : dist x₁ x₂ ≤ dist x₁ y + dist y x₂ := dist_triangle x₁ y x₂
        rw [dist_comm x₁ y, dist_x₁_x₂] at h12
        linarith
      simp only [Ω, mem_union, hnot2, or_false]
      exact hρiff y hyU
  · rcases smoothBoundary_ball x₂ x hx2 with ⟨U, ρ, hUo, hxU, hρs, hρ0, hρd, hρiff⟩
    refine ⟨U ∩ Metric.ball x₂ 2, ρ, hUo.inter Metric.isOpen_ball,
      ⟨hxU, ?_⟩, hρs.mono inter_subset_left, hρ0, hρd, ?_⟩
    · have hcl : x ∈ Metric.closedBall x₂ 1 := Metric.closure_ball_subset_closedBall hx2.1
      rw [Metric.mem_closedBall] at hcl
      rw [Metric.mem_ball]; linarith
    · intro y ⟨hyU, hy2⟩
      have hnot1 : y ∉ B₁ := by
        intro hyB1
        have h1 : dist y x₁ < 1 := Metric.mem_ball.mp hyB1
        have h2 : dist y x₂ < 2 := Metric.mem_ball.mp hy2
        have h12 : dist x₁ x₂ ≤ dist x₁ y + dist y x₂ := dist_triangle x₁ y x₂
        rw [dist_comm x₁ y, dist_x₁_x₂] at h12
        linarith
      simp only [Ω, mem_union, hnot1, false_or]
      exact hρiff y hyU

private noncomputable def bump : ContDiffBump x₂ := ⟨2, 3, by norm_num, by norm_num⟩
private noncomputable def v : E 3 → ℝ := bump

private lemma v_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) v := bump.contDiff

private lemma v_eq_one_on_B₂ {y : E 3} (hy : y ∈ B₂) : v y = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall]
  have h : dist y x₂ < 1 := Metric.mem_ball.mp hy
  dsimp [bump]; linarith

private lemma v_eq_zero_on_B₁ {y : E 3} (hy : y ∈ B₁) : v y = 0 := by
  apply bump.zero_of_le_dist
  have h1 : dist y x₁ < 1 := Metric.mem_ball.mp hy
  have h12 : dist x₁ x₂ ≤ dist x₁ y + dist y x₂ := dist_triangle x₁ y x₂
  rw [dist_comm x₁ y, dist_x₁_x₂] at h12
  dsimp [bump]; linarith

private lemma gradient_v_eq_zero_on_Ω {y : E 3} (hy : y ∈ Ω) : gradient v y = 0 := by
  have hfd : HasFDerivAt v (0 : E 3 →L[ℝ] ℝ) y := by
    rcases hy with hy1 | hy2
    · have hev : v =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy1] with z hz
        exact v_eq_zero_on_B₁ hz
      exact (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev
    · have hev : v =ᶠ[nhds y] (fun _ => (1 : ℝ)) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy2] with z hz
        exact v_eq_one_on_B₂ hz
      exact (hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hev
  rw [gradient, hfd.fderiv]
  simp

private lemma v_memLp (r : ENNReal) : MemLp v r (dx Ω) := by
  have : IsFiniteMeasure (dx Ω) := finiteMeasure_dx_Ω
  refine MemLp.of_bound v_contDiff.continuous.aestronglyMeasurable 1 ?_
  filter_upwards with y
  dsimp [v]
  rw [abs_of_nonneg (bump.nonneg' y)]
  exact bump.le_one

private noncomputable def uState : State 3 := ⟨v, 0, v⟩

private lemma hOne_uState : HOne Ω uState := by
  refine ⟨v_memLp 2, MemLp.zero, ?_⟩
  intro ε hε
  refine ⟨v, v_contDiff, ?_, ?_, ?_⟩
  · have h0 : (v - uState.val) = 0 := sub_self v
    rw [h0, eLpNorm_zero]; exact hε
  · have hae : (gradient v - uState.grad) =ᵐ[dx Ω] (0 : E 3 → E 3) := by
      change ∀ᵐ y ∂volume.restrict Ω, (gradient v - uState.grad) y = 0
      rw [ae_restrict_iff' isOpen_Ω.measurableSet]
      filter_upwards with y hy
      simp [uState, gradient_v_eq_zero_on_Ω hy]
    rw [eLpNorm_congr_ae hae, eLpNorm_zero]; exact hε
  · have h0 : (v - uState.trace) = 0 := sub_self v
    rw [h0, eLpNorm_zero]; exact hε

private noncomputable def A : E 3 → Coeff 3 := fun _ => ContinuousLinearMap.id ℝ (E 3)
private def f : E 3 → ℝ := fun _ => 1
private def g : E 3 → ℝ := fun _ => 0

private lemma eLpNorm_zero_lt {F : Type*} [Zero F] [ENorm F] (h0 : ‖(0 : F)‖ₑ = 0)
    (p ε : ENNReal) (hε : 0 < ε) :
    eLpNorm (0 : E 3 → F) p (dx Ω) < ε := by
  have heq : eLpNorm (0 : E 3 → F) p (dx Ω) = 0 := by
    unfold eLpNorm eLpNorm' eLpNormEssSup
    split_ifs with hp0 hpt
    · rfl
    · simp [h0]; rfl
    · simp [h0]
      have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      exact Or.inl ⟨Or.inl hp, hp⟩
  rw [heq]; exact hε

private lemma sobolevTwo_A : SobolevTwo Ω (ENNReal.ofReal 2) A := by
  have : IsFiniteMeasure (dx Ω) := finiteMeasure_dx_Ω
  let D : E 3 → (E 3 →L[ℝ] Coeff 3) := 0
  let H : E 3 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E 3) (Coeff 3) := 0
  have h0D : ‖(0 : E 3 →L[ℝ] Coeff 3)‖ₑ = 0 := by
    rw [enorm_eq_nnnorm]
    exact congr_arg ENNReal.ofNNReal (Subtype.ext ContinuousLinearMap.opNorm_zero)
  have h0H : ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E 3) (Coeff 3))‖ₑ = 0 := by
    rw [enorm_eq_nnnorm]
    exact congr_arg ENNReal.ofNNReal (Subtype.ext ContinuousMultilinearMap.opNorm_zero)
  have h0A : ‖(0 : Coeff 3)‖ₑ = 0 := by
    rw [enorm_eq_nnnorm]; exact congr_arg ENNReal.ofNNReal (by ext; exact norm_zero)
  refine ⟨D, H, ?_,
    ⟨aestronglyMeasurable_zero, eLpNorm_zero_lt h0D _ _ ENNReal.zero_lt_top⟩,
    ⟨aestronglyMeasurable_zero, eLpNorm_zero_lt h0H _ _ ENNReal.zero_lt_top⟩, ?_⟩
  · exact ⟨aestronglyMeasurable_const, by
      calc eLpNorm A (ENNReal.ofReal 2) (dx Ω)
          ≤ (dx Ω Set.univ) ^ (ENNReal.ofReal 2).toReal⁻¹ *
              ENNReal.ofReal ‖ContinuousLinearMap.id ℝ (E 3)‖ :=
            eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall fun _ => le_rfl)
        _ < ⊤ := ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top (dx Ω) Set.univ))
            ENNReal.ofReal_lt_top⟩
  intro ε hε
  refine ⟨A, contDiff_const, ?_, ?_, ?_⟩
  · rw [sub_self]; exact eLpNorm_zero_lt h0A _ _ hε
  · have hf : fderiv ℝ A - D = 0 := by
      funext x
      change fderiv ℝ (fun _ => ContinuousLinearMap.id ℝ (E 3)) x - 0 = 0
      rw [fderiv_const_apply]; exact sub_self (0 : E 3 →L[ℝ] Coeff 3)
    rw [hf]; exact eLpNorm_zero_lt h0D _ _ hε
  · have hh : iteratedFDeriv ℝ 2 A - H = 0 := by
      change iteratedFDeriv ℝ 2 (fun _ => ContinuousLinearMap.id ℝ (E 3)) - 0 = 0
      rw [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0), sub_zero]
    rw [hh]; exact eLpNorm_zero_lt h0H _ _ hε

private lemma coercive_fg : Coercive Ω A f g := by
  refine ⟨1, by norm_num, fun w _ => ?_⟩
  simp only [one_mul, energy, A, f, g, ContinuousLinearMap.id_apply, zero_mul, integral_zero,
    add_zero, real_inner_self_eq_norm_sq, sq]
  exact le_rfl

private lemma weakSolution_uState : WeakSolution Ω A f g v uState := by
  refine ⟨hOne_uState, fun w hw => ?_⟩
  refine ⟨(v_memLp 2).integrable_mul hw.1, ?_⟩
  simp [energy, A, f, g, uState]

end OMA.P_mo_371225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371225.main) := by
  intro hmain
  have : MeasureTheory.IsFiniteMeasure (OMA.S_mo_371225.dx OMA.P_mo_371225.Ω) :=
    OMA.P_mo_371225.finiteMeasure_dx_Ω
  rcases hmain 3 OMA.P_mo_371225.Ω 2 3 OMA.P_mo_371225.A OMA.P_mo_371225.f OMA.P_mo_371225.g
    (by norm_num) OMA.P_mo_371225.isOpen_Ω OMA.P_mo_371225.isBounded_Ω
    OMA.P_mo_371225.smoothBoundary_Ω (by norm_num) (by norm_num)
    OMA.P_mo_371225.sobolevTwo_A (MeasureTheory.memLp_const 1) MeasureTheory.MemLp.zero
    (fun _ _ _ _ => rfl)
    ⟨1, 1, by norm_num, fun _ _ w => by simp [OMA.P_mo_371225.A]⟩
    OMA.P_mo_371225.coercive_fg with ⟨G, hRep, c, hc, hG⟩
  have hae := hRep 2 OMA.P_mo_371225.v OMA.P_mo_371225.uState (by norm_num)
    (OMA.P_mo_371225.v_memLp _) OMA.P_mo_371225.weakSolution_uState
  -- Extract a point x ∈ B₁ where the representation holds
  have hB1_pos : (0 : ENNReal) < MeasureTheory.volume OMA.P_mo_371225.B₁ :=
    Metric.measure_ball_pos MeasureTheory.volume OMA.P_mo_371225.x₁ zero_lt_one
  have hae_B1 : ∀ᵐ x ∂(MeasureTheory.volume.restrict OMA.P_mo_371225.B₁),
      MeasureTheory.Integrable (fun y => G x y * OMA.P_mo_371225.v y)
        (OMA.S_mo_371225.dx OMA.P_mo_371225.Ω) ∧
      OMA.P_mo_371225.uState.val x =
        ∫ y, G x y * OMA.P_mo_371225.v y ∂OMA.S_mo_371225.dx OMA.P_mo_371225.Ω := by
    exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.subset_union_left hae
  have hne_B1 : (MeasureTheory.volume.restrict OMA.P_mo_371225.B₁) ≠ 0 := by
    intro h0
    have h1 : (MeasureTheory.volume.restrict OMA.P_mo_371225.B₁) Set.univ = 0 := by simp [h0]
    simp only [MeasureTheory.Measure.restrict_apply_univ] at h1
    exact hB1_pos.ne' h1
  have : Filter.NeBot (MeasureTheory.ae (MeasureTheory.volume.restrict OMA.P_mo_371225.B₁)) :=
    MeasureTheory.ae_neBot.mpr hne_B1
  have hae_mem : ∀ᵐ x ∂(MeasureTheory.volume.restrict OMA.P_mo_371225.B₁),
      x ∈ OMA.P_mo_371225.B₁ :=
    MeasureTheory.ae_restrict_mem Metric.isOpen_ball.measurableSet
  rcases (hae_mem.and hae_B1).exists with ⟨x, hxB1, hInt, hEq⟩
  have hvx0 : OMA.P_mo_371225.uState.val x = 0 := OMA.P_mo_371225.v_eq_zero_on_B₁ hxB1
  rw [hvx0] at hEq
  -- Split integral over Ω = B₁ ∪ B₂
  have hsplit : ∫ y, G x y * OMA.P_mo_371225.v y ∂OMA.S_mo_371225.dx OMA.P_mo_371225.Ω =
      ∫ y in OMA.P_mo_371225.B₂, G x y ∂MeasureTheory.volume := by
    rw [OMA.S_mo_371225.dx, OMA.P_mo_371225.Ω,
      MeasureTheory.setIntegral_union OMA.P_mo_371225.disjoint_B₁_B₂ Metric.isOpen_ball.measurableSet
        (hInt.mono_measure (MeasureTheory.Measure.restrict_mono Set.subset_union_left le_rfl))
        (hInt.mono_measure (MeasureTheory.Measure.restrict_mono Set.subset_union_right le_rfl))]
    have h1 : ∫ y in OMA.P_mo_371225.B₁, G x y * OMA.P_mo_371225.v y ∂MeasureTheory.volume = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [OMA.P_mo_371225.v_eq_zero_on_B₁ hy, mul_zero]
    have h2 : ∫ y in OMA.P_mo_371225.B₂, G x y * OMA.P_mo_371225.v y ∂MeasureTheory.volume =
        ∫ y in OMA.P_mo_371225.B₂, G x y ∂MeasureTheory.volume := by
      refine MeasureTheory.setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun y hy => ?_
      rw [OMA.P_mo_371225.v_eq_one_on_B₂ hy, mul_one]
    rw [h1, zero_add, h2]
  rw [hsplit] at hEq
  have hIntB2 : MeasureTheory.IntegrableOn (fun y => G x y) OMA.P_mo_371225.B₂ MeasureTheory.volume := by
    have hsub : MeasureTheory.IntegrableOn (fun y => G x y * OMA.P_mo_371225.v y)
        OMA.P_mo_371225.B₂ MeasureTheory.volume :=
      hInt.mono_measure (MeasureTheory.Measure.restrict_mono Set.subset_union_right le_rfl)
    exact hsub.congr_fun (fun y hy => by dsimp only; rw [OMA.P_mo_371225.v_eq_one_on_B₂ hy, mul_one])
      Metric.isOpen_ball.measurableSet
  have hB2_lt : MeasureTheory.volume OMA.P_mo_371225.B₂ < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hB2_pos : (0 : ENNReal) < MeasureTheory.volume OMA.P_mo_371225.B₂ :=
    Metric.measure_ball_pos MeasureTheory.volume OMA.P_mo_371225.x₂ zero_lt_one
  have hle : ∫ _ in OMA.P_mo_371225.B₂, c ∂MeasureTheory.volume ≤
      ∫ y in OMA.P_mo_371225.B₂, G x y ∂MeasureTheory.volume := by
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const hB2_lt.ne)
      hIntB2 Metric.isOpen_ball.measurableSet fun y hy => ?_
    have hxcl : x ∈ closure OMA.P_mo_371225.Ω := subset_closure (Set.mem_union_left _ hxB1)
    have hycl : y ∈ closure OMA.P_mo_371225.Ω := subset_closure (Set.mem_union_right _ hy)
    have hne : x ≠ y := fun hxy => Set.disjoint_left.mp OMA.P_mo_371225.disjoint_B₁_B₂ hxB1 (hxy ▸ hy)
    exact hG x hxcl y hycl hne
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def, ← hEq] at hle
  have hvol_pos : 0 < (MeasureTheory.volume OMA.P_mo_371225.B₂).toReal :=
    ENNReal.toReal_pos hB2_pos.ne' hB2_lt.ne
  have hprod_pos : 0 < (MeasureTheory.volume OMA.P_mo_371225.B₂).toReal * c :=
    mul_pos hvol_pos hc
  linarith
