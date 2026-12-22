import OMAStatements.S_mo_257565
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_257565

open Function Filter Set Metric
open scoped Topology

lemma cap_mem_closure (h : ℂ → ℂ → ℂ) (H : motion h) {t w : ℂ} (ht : t ∈ disk) (hw : w ∈ cap) :
    ((t, h t w) : Plane) ∈ closure (graph h) := by
  have hcl : w ∈ closure disk := by rw [closure_ball _ one_ne_zero]; exact hw
  have hc : ContinuousWithinAt (fun u => ((t, h t u) : Plane)) disk w := by
    refine continuousWithinAt_const.prodMk ?_
    have h1 : ContinuousWithinAt (uncurry h) (disk ×ˢ cap) (t, w) := H.2.2.2 _ ⟨ht, hw⟩
    have h2 : ContinuousWithinAt (fun u : ℂ => ((t, u) : ℂ × ℂ)) disk w :=
      continuousWithinAt_const.prodMk continuousWithinAt_id
    have h3 := h1.comp h2 (fun u hu => ⟨ht, ball_subset_closedBall hu⟩)
    exact h3
  refine closure_mono ?_ (hc.mem_closure_image hcl)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨ht, u, hu, rfl⟩

lemma rim_not_mem (h : ℂ → ℂ → ℂ) (H : motion h) {t w : ℂ} (ht : t ∈ disk) (hw : w ∈ rim) :
    ((t, h t w) : Plane) ∉ graph h := by
  rintro ⟨-, u, hu, hEq⟩
  have := H.2.2.1 t ht (ball_subset_closedBall hu) (sphere_subset_closedBall hw) hEq
  subst this
  simp only [mem_ball, mem_sphere_iff_norm, sub_zero, dist_zero_right] at hu hw
  linarith

lemma closure_sub (h : ℂ → ℂ → ℂ) (H : motion h) {p : Plane} (hp : p ∈ closure (graph h))
    (h1 : p.1 ∈ disk) : ∃ w ∈ cap, h p.1 w = p.2 := by
  rcases mem_closure_iff_seq_limit.1 hp with ⟨x, hx, hlim⟩
  choose hxd w hw hwe using hx
  obtain ⟨w0, hw0, φ, hφ, hlimw⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun n => ball_subset_closedBall (hw n))
  refine ⟨w0, hw0, ?_⟩
  have hl1 : Tendsto (fun n => (x (φ n)).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp (hlim.comp hφ.tendsto_atTop)
  have hl2 : Tendsto (fun n => (x (φ n)).2) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp (hlim.comp hφ.tendsto_atTop)
  have hpair : Tendsto (fun n => ((x (φ n)).1, w (φ n))) atTop (𝓝[disk ×ˢ cap] (p.1, w0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hl1.prodMk_nhds hlimw, Eventually.of_forall fun n => ?_⟩
    exact ⟨hxd _, ball_subset_closedBall (hw _)⟩
  have hc := (H.2.2.2 (p.1, w0) ⟨h1, hw0⟩).tendsto.comp hpair
  have hc' : Tendsto (fun n => (x (φ n)).2) atTop (𝓝 (h p.1 w0)) := by
    refine hc.congr (fun n => ?_)
    simp [uncurry, hwe]
  exact tendsto_nhds_unique hc' hl2

lemma frontier_iff (h : ℂ → ℂ → ℂ) (H : motion h) (hO : IsOpen (graph h)) (p : Plane)
    (hp : p.1 ∈ disk) : p ∈ frontier (graph h) ↔ ∃! w, w ∈ rim ∧ leaf h w p.1 = p := by
  rw [hO.frontier_eq]
  constructor
  · rintro ⟨hc, hn⟩
    obtain ⟨w, hw, hwe⟩ := closure_sub h H hc hp
    have hwr : w ∈ rim := by
      by_contra hr
      have : w ∈ disk := by
        simp only [mem_ball, mem_sphere_iff_norm, mem_closedBall, sub_zero,
          dist_zero_right] at hw hr ⊢
        exact lt_of_le_of_ne hw hr
      exact hn ⟨hp, w, this, hwe⟩
    refine ⟨w, ⟨hwr, Prod.ext rfl hwe⟩, ?_⟩
    rintro u ⟨hu, hue⟩
    have := congrArg Prod.snd hue
    simp only [leaf] at this
    exact H.2.2.1 _ hp (sphere_subset_closedBall hu) hw (this.trans hwe.symm)
  · rintro ⟨w, ⟨hw, hwe⟩, -⟩
    rw [← hwe]
    exact ⟨cap_mem_closure h H hp (sphere_subset_closedBall hw), rim_not_mem h H hp hw⟩

/-- 2x2 determinant -/
noncomputable def dt (M : Plane →L[ℂ] Plane) : ℂ :=
  (M (1, 0)).1 * (M (0, 1)).2 - (M (0, 1)).1 * (M (1, 0)).2

lemma apply_eq (M : Plane →L[ℂ] Plane) (v : Plane) :
    M v = v.1 • M (1, 0) + v.2 • M (0, 1) := by
  rw [← M.map_smul, ← M.map_smul, ← M.map_add]
  congr 1
  ext <;> simp

lemma dt_zero_of_ker (M : Plane →L[ℂ] Plane) (v : Plane) (hv : v ≠ 0) (hM : M v = 0) :
    dt M = 0 := by
  rw [apply_eq] at hM
  have e1 := congrArg Prod.fst hM
  have e2 := congrArg Prod.snd hM
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at e1 e2
  unfold dt
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := by
      intro h2; exact hv (Prod.ext h1 h2)
    apply mul_left_cancel₀ h2
    linear_combination (M (1, 0)).1 * e2 - (M (1, 0)).2 * e1
  · apply mul_left_cancel₀ h1
    linear_combination (M (0, 1)).2 * e1 - (M (0, 1)).1 * e2

lemma ker_of_dt_zero (M : Plane →L[ℂ] Plane) (hM : dt M = 0) : ∃ v : Plane, v ≠ 0 ∧ M v = 0 := by
  unfold dt at hM
  by_cases hab : (M (1, 0)).1 = 0 ∧ (M (0, 1)).1 = 0
  · by_cases hcd : (M (1, 0)).2 = 0 ∧ (M (0, 1)).2 = 0
    · refine ⟨(1, 0), by simp, Prod.ext hab.1 hcd.1⟩
    · refine ⟨((M (0, 1)).2, -(M (1, 0)).2), ?_, ?_⟩
      · intro h0
        apply hcd
        have := congrArg Prod.fst h0
        have h' := congrArg Prod.snd h0
        simp at this h'
        exact ⟨h', this⟩
      · rw [apply_eq]
        ext <;> simp [hab.1, hab.2] <;> ring
  · refine ⟨((M (0, 1)).1, -(M (1, 0)).1), ?_, ?_⟩
    · intro h0
      apply hab
      have := congrArg Prod.fst h0
      have h' := congrArg Prod.snd h0
      simp at this h'
      exact ⟨h', this⟩
    · rw [apply_eq]
      ext
      · simp; ring
      · simp; linear_combination -hM

lemma part_d (h : ℂ → ℂ → ℂ) (H : motion h) (hO : IsOpen (graph h)) (V : Set Plane)
    (hV : IsOpen V) (F G : Plane → Plane) (hb : biholo (graph h) V F G)
    (hr : regularUpToSide h F) : ¬ simpleBoundary V := by
  intro hS
  obtain ⟨hFm, hGm, hGF, hFG, hFd, hGd⟩ := hb
  obtain ⟨hA, L, hLc, hL⟩ := hr
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have gsub : graph h ⊆ side h := fun p hp => ⟨hp.1, subset_closure hp⟩
  have leafside : ∀ w ∈ cap, ∀ s ∈ disk, leaf h w s ∈ side h :=
    fun w hw s hs => ⟨hs, cap_mem_closure h H hs hw⟩
  have Fcl : ∀ p ∈ side h, F p ∈ closure V := by
    intro p hp
    have hc : ContinuousWithinAt F (graph h) p := ((hL p hp).continuousWithinAt).mono gsub
    exact closure_mono hFm.image_subset (hc.mem_closure_image hp.2)
  have Fnot : ∀ p ∈ side h, p ∉ graph h → F p ∉ V := by
    intro p hp hpg hFp
    have hGc : ContinuousAt G (F p) := (hGd.differentiableAt (hV.mem_nhds hFp)).continuousAt
    have hc : ContinuousWithinAt (G ∘ F) (graph h) p :=
      hGc.comp_continuousWithinAt (((hL p hp).continuousWithinAt).mono gsub)
    have hne : (𝓝[graph h] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp.2
    have t1 : Tendsto (G ∘ F) (𝓝[graph h] p) (𝓝 p) := by
      have t0 : Tendsto (fun x : Plane => x) (𝓝[graph h] p) (𝓝 p) := nhdsWithin_le_nhds
      refine t0.congr' ?_
      exact eventually_nhdsWithin_of_forall (fun x hx => (hGF hx).symm)
    have := tendsto_nhds_unique hc.tendsto t1
    apply hpg
    rw [← this]
    exact hGm hFp
  have const : ∀ w ∈ rim, ∀ s ∈ disk, ∀ t ∈ disk, F (leaf h w s) = F (leaf h w t) := by
    intro w hw
    have hwc := sphere_subset_closedBall hw
    have hd : DifferentiableOn ℂ (fun s => F (leaf h w s)) disk := by
      intro s hs
      have hl : DifferentiableOn ℂ (leaf h w) disk :=
        differentiableOn_id.prodMk (H.2.1 w hwc)
      exact ((hL _ (leafside w hwc s hs)).differentiableWithinAt).comp s (hl s hs)
        (fun t ht => leafside w hwc t ht)
    rcases hS _ hd (fun s hs => Fcl _ (leafside w hwc s hs)) with hm | hc
    · exact absurd (hm h0) (Fnot _ (leafside w hwc 0 h0) (rim_not_mem h H h0 hw))
    · exact hc
  have dzero : ∀ w ∈ rim, dt (L (0, w)) = 0 := by
    intro w hw
    have hwc := sphere_subset_closedBall hw
    have hdiff : DifferentiableAt ℂ (fun t => h t w) 0 :=
      (H.2.1 w hwc 0 h0).differentiableAt (isOpen_ball.mem_nhds h0)
    have hl : HasDerivAt (leaf h w) ((1 : ℂ), deriv (fun t => h t w) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).prodMk hdiff.hasDerivAt
    have hq : leaf h w 0 = (0, w) := by simp [leaf, H.1 w hwc]
    have hF := hL _ (leafside w hwc 0 h0)
    have hcomp := hF.comp_hasDerivWithinAt (0 : ℂ) hl.hasDerivWithinAt
      (fun t ht => leafside w hwc t ht)
    have hcomp' := hcomp.hasDerivAt (isOpen_ball.mem_nhds h0)
    have hconst : HasDerivAt (F ∘ leaf h w) 0 0 := by
      refine (hasDerivAt_const (0 : ℂ) (F (leaf h w 0))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds h0] with s hs
      exact const w hw s hs 0 h0
    have := hcomp'.unique hconst
    rw [hq] at this
    refine dt_zero_of_ker _ _ ?_ this
    intro h1
    have := congrArg Prod.fst h1
    simp at this
  have Leq : ∀ p ∈ graph h, HasFDerivAt F (L p) p := fun p hp =>
    (hL p (gsub hp)).hasFDerivAt (mem_of_superset (hO.mem_nhds hp) gsub)
  have ing : ∀ z ∈ disk, ((0 : ℂ), z) ∈ graph h :=
    fun z hz => ⟨h0, z, hz, H.1 z (ball_subset_closedBall hz)⟩
  have hfd : DifferentiableOn ℂ (fun z => dt (L (0, z))) disk := by
    have hA' := hA.fderiv
    intro z hz
    have heq : ∀ y ∈ disk, dt (L (0, y)) = dt (fderiv ℂ F (0, y)) := fun y hy => by
      rw [(Leq _ (ing y hy)).fderiv]
    refine DifferentiableWithinAt.congr ?_ heq (heq z hz)
    have hD : DifferentiableAt ℂ (fderiv ℂ F) (0, z) := (hA' _ (ing z hz)).differentiableAt
    have hi : DifferentiableAt ℂ (fun y : ℂ => ((0 : ℂ), y)) z :=
      (differentiableAt_const _).prodMk differentiableAt_id
    have hD' : DifferentiableAt ℂ (fun y : ℂ => fderiv ℂ F (0, y)) z := hD.comp z hi
    unfold dt
    have e1 := hD'.clm_apply (differentiableAt_const ((1 : ℂ), (0 : ℂ)))
    have e2 := hD'.clm_apply (differentiableAt_const ((0 : ℂ), (1 : ℂ)))
    exact ((e1.fst.mul e2.snd).sub (e2.fst.mul e1.snd)).differentiableWithinAt
  have hfc : ContinuousOn (fun z => dt (L (0, z))) cap := by
    have hLc' : ContinuousOn (fun z : ℂ => L (0, z)) cap := by
      refine hLc.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ?_)
      refine ⟨h0, ?_⟩
      have := cap_mem_closure h H h0 hz
      rw [H.1 z hz] at this
      exact this
    unfold dt
    have e1 := hLc'.clm_apply (continuousOn_const (c := ((1 : ℂ), (0 : ℂ))))
    have e2 := hLc'.clm_apply (continuousOn_const (c := ((0 : ℂ), (1 : ℂ))))
    exact (e1.fst.mul e2.snd).sub (e2.fst.mul e1.snd)
  have hdc : DiffContOnCl ℂ (fun z => dt (L (0, z))) disk :=
    ⟨hfd, by rw [closure_ball _ one_ne_zero]; exact hfc⟩
  have heq := Complex.eqOn_closure_of_eqOn_frontier isBounded_ball hdc
    (diffContOnCl_const (c := (0 : ℂ)))
    (by rw [frontier_ball _ one_ne_zero]; intro w hw; exact dzero w hw)
  have hz : dt (L (0, 0)) = 0 := heq (subset_closure h0)
  obtain ⟨v, hv, hMv⟩ := ker_of_dt_zero _ hz
  have hg0 := ing 0 h0
  have hFD := Leq _ hg0
  have hGD : DifferentiableAt ℂ G (F (0, 0)) := hGd.differentiableAt (hV.mem_nhds (hFm hg0))
  have h1 := hGD.hasFDerivAt.comp ((0 : ℂ), (0 : ℂ)) hFD
  have h2 : HasFDerivAt (G ∘ F) (ContinuousLinearMap.id ℂ Plane) ((0 : ℂ), (0 : ℂ)) := by
    refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hg0] with x hx using hGF hx
  have := congrArg (fun T : Plane →L[ℂ] Plane => T v) (h1.unique h2)
  simp [hMv] at this
  exact hv this.symm
lemma circ_infinite : (sphere (0 : ℂ) 1).Infinite := by
  have hinj : InjOn (fun x : ℝ => (⟨x, Real.sqrt (1 - x ^ 2)⟩ : ℂ)) (Ioo (-1) 1) := by
    intro a _ b _ hab
    have := congrArg Complex.re hab
    simpa using this
  have himg : (fun x : ℝ => (⟨x, Real.sqrt (1 - x ^ 2)⟩ : ℂ)) '' (Ioo (-1) 1) ⊆ sphere 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    simp only [mem_sphere_iff_norm, sub_zero]
    rw [Complex.norm_def, Complex.normSq_mk]
    rw [← sq, ← sq, Real.sq_sqrt h1]
    simp
  exact Set.Infinite.mono himg ((Set.Ioo_infinite (by norm_num)).image hinj)

lemma rot_maps (V : Set ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    MapsTo (fun x : Plane => (c * x.1, x.2)) (disk ×ˢ V) (disk ×ˢ V) := by
  rintro ⟨z, v⟩ ⟨hz, hv⟩
  refine ⟨?_, hv⟩
  simp only [mem_ball, dist_zero_right, norm_mul, hc, one_mul] at hz ⊢
  exact hz

set_option maxHeartbeats 1000000 in
theorem part_two : ∀ U : Set Plane, finiteStabilizers U → ∀ V : Set ℂ, V.Nonempty →
      ¬ ∃ F G, biholo U (disk ×ˢ V) F G := by
  rintro U hU V ⟨v0, hv0⟩ ⟨F, G, hFm, hGm, hGF, hFG, hFd, hGd⟩
  have h0 : ((0 : ℂ), v0) ∈ disk ×ˢ V := ⟨by simp, hv0⟩
  have hh : ((1/2 : ℂ), v0) ∈ disk ×ˢ V := ⟨by simp ; norm_num, hv0⟩
  have key := hU _ (hGm h0) _ (hGm hh)
  apply circ_infinite
  have hsub : (fun c : ℂ => G (c * (1/2), v0)) '' sphere 0 1 ⊆
      {z | ∃ F' G' : Plane → Plane, biholo U U F' G' ∧ F' (G (0, v0)) = G (0, v0) ∧
        F' (G (1/2, v0)) = z} := by
    rintro _ ⟨c, hc, rfl⟩
    have hc1 : ‖c‖ = 1 := by simpa using hc
    have hc2 : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc1]; norm_num
    have hcne : c ≠ 0 := by intro h; rw [h] at hc1; simp at hc1
    refine ⟨fun x => G (c * (F x).1, (F x).2), fun x => G (c⁻¹ * (F x).1, (F x).2),
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx; exact hGm (rot_maps V c hc1 (hFm hx))
    · intro x hx; exact hGm (rot_maps V c⁻¹ hc2 (hFm hx))
    · intro x hx
      have h1 := rot_maps V c hc1 (hFm hx)
      simp only
      rw [hFG h1]
      simp only [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
      exact hGF hx
    · intro x hx
      have h1 := rot_maps V c⁻¹ hc2 (hFm hx)
      simp only
      rw [hFG h1]
      simp only [← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
      exact hGF hx
    · have hA : DifferentiableOn ℂ (fun x : Plane => (c * (F x).1, (F x).2)) U :=
        ((hFd.fst).const_mul c).prodMk hFd.snd
      exact hGd.comp hA (fun x hx => rot_maps V c hc1 (hFm hx))
    · have hA : DifferentiableOn ℂ (fun x : Plane => (c⁻¹ * (F x).1, (F x).2)) U :=
        ((hFd.fst).const_mul c⁻¹).prodMk hFd.snd
      exact hGd.comp hA (fun x hx => rot_maps V c⁻¹ hc2 (hFm hx))
    · simp only
      rw [hFG h0]; simp
    · simp only
      rw [hFG hh]
  refine Set.Finite.of_finite_image (key.subset hsub) ?_
  intro a ha b hb hab
  have ha' : (a * (1/2), v0) ∈ disk ×ˢ V := rot_maps V a (by simpa using ha) hh
  have hb' : (b * (1/2), v0) ∈ disk ×ˢ V := rot_maps V b (by simpa using hb) hh
  have := congrArg F hab
  simp only at this
  rw [hFG ha', hFG hb'] at this
  have h2 := congrArg Prod.fst this
  simp only at h2
  linear_combination 2 * h2

theorem part_one : ∀ h, motion h → IsOpen (graph h) →
      (∀ p : Plane, p.1 ∈ disk →
        (p ∈ frontier (graph h) ↔ ∃! w, w ∈ rim ∧ leaf h w p.1 = p)) ∧
      (∀ w ∈ rim, DifferentiableOn ℂ (leaf h w) disk ∧
        InjOn (leaf h w) disk ∧ MapsTo (leaf h w) disk (frontier (graph h))) ∧
      ¬ simpleBoundary (graph h) ∧
      ∀ V : Set Plane, IsOpen V → ∀ F G, biholo (graph h) V F G →
        regularUpToSide h F → ¬ simpleBoundary V := by
  intro h H hO
  refine ⟨frontier_iff h H hO, fun w hw => ⟨?_, ?_, ?_⟩, ?_, part_d h H hO⟩
  · exact differentiableOn_id.prodMk (H.2.1 w (sphere_subset_closedBall hw))
  · intro a _ b _ hab
    exact congrArg Prod.fst hab
  · intro s hs
    exact (frontier_iff h H hO _ hs).2 ⟨w, ⟨hw, rfl⟩, fun u hu => by
      have := congrArg Prod.snd hu.2
      simp only [leaf] at this
      exact H.2.2.1 s hs (sphere_subset_closedBall hu.1) (sphere_subset_closedBall hw) this⟩
  · refine part_d h H hO (graph h) hO id id ⟨mapsTo_id _, mapsTo_id _, fun _ _ => rfl,
      fun _ _ => rfl, differentiableOn_id, differentiableOn_id⟩ ⟨?_, fun _ => ContinuousLinearMap.id ℂ Plane,
      continuousOn_const, fun p _ => hasFDerivWithinAt_id p _⟩
    intro p _
    exact analyticAt_id

end OMA.S_mo_257565

theorem OMA.solution : type_of% @OMA.S_mo_257565.main :=
  ⟨OMA.S_mo_257565.part_one, OMA.S_mo_257565.part_two⟩
