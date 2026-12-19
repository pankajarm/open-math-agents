import OMAStatements.S_mo_488598
import Mathlib

/-!
Lift the disk to the universal cover `ℂ`.  If the lift is not constant, its image of the
open disk is open, and the part of it off the preimage `S` of the circle is a nonempty
bounded open set whose frontier lies in `S`.  Local flatness shows that the frontier is
relatively open in `S`, so it contains a whole translate of the periodic lifted curve, which
is unbounded: a contradiction.
-/

namespace OMA.S_mo_488598.Pf

open Filter Topology Set Metric

/-- Pushing a point off the real diameter of a chart. -/
theorem push (e : OpenPartialHomeomorph ℂ ℂ) (q : ℂ) (hq : q ∈ e.source) :
    Tendsto (fun δ : ℝ => e.symm (e q + (δ : ℂ) * Complex.I)) (𝓝 0) (𝓝 q) ∧
      ∀ᶠ δ : ℝ in 𝓝 (0:ℝ), e q + (δ : ℂ) * Complex.I ∈ e.target := by
  have hc : Tendsto (fun δ : ℝ => e q + (δ : ℂ) * Complex.I) (𝓝 0) (𝓝 (e q)) := by
    have : Continuous (fun δ : ℝ => e q + (δ : ℂ) * Complex.I) := by fun_prop
    simpa using this.tendsto 0
  refine ⟨?_, hc.eventually_mem (e.open_target.mem_nhds (e.map_source hq))⟩
  have := (e.continuousAt_symm (e.map_source hq)).tendsto.comp hc
  rwa [e.left_inv hq] at this

/-- A locally flat set has empty interior. -/
theorem no_open (S : Set ℂ) (hflat : OMA.S_mo_488598.LocallyFlat S) (U : Set ℂ) (hUo : IsOpen U)
    (hUS : U ⊆ S) : U = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨e, hpe, -, hiff⟩ := hflat p (hUS hp)
  have hpim : (e p).im = 0 := (hiff p hpe).mp (hUS hp)
  obtain ⟨ht1, ht2⟩ := push e p hpe
  have hev : ∀ᶠ δ : ℝ in 𝓝[≠] (0:ℝ),
      (e.symm (e p + (δ : ℂ) * Complex.I) ∈ U ∧ e p + (δ : ℂ) * Complex.I ∈ e.target) ∧ δ ≠ 0 :=
    ((ht1.eventually_mem (hUo.mem_nhds hp)).and ht2).filter_mono nhdsWithin_le_nhds
      |>.and self_mem_nhdsWithin
  obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := hev.exists
  have := (hiff _ (e.map_target h2)).mp (hUS h1)
  rw [e.right_inv h2] at this
  simp [hpim] at this
  exact h3 this

/-- The frontier of a set whose boundary lies in a locally flat set is relatively open. -/
theorem keyO (S : Set ℂ) (hflat : OMA.S_mo_488598.LocallyFlat S) (V : Set ℂ) (hVo : IsOpen V)
    (hVS : Disjoint V S) (hcl : closure V \ V ⊆ S) (p : ℂ) (hpV : p ∈ closure V)
    (hpS : p ∈ S) : ∃ O : Set ℂ, IsOpen O ∧ p ∈ O ∧ O ∩ S ⊆ closure V := by
  obtain ⟨e, hpe, htar, hiff⟩ := hflat p hpS
  refine ⟨e.source, e.open_source, hpe, ?_⟩
  obtain ⟨x, hxs, hxV⟩ : (e.source ∩ V).Nonempty :=
    mem_closure_iff_nhds.mp hpV _ (e.open_source.mem_nhds hpe)
  have hxS : x ∉ S := fun h => Set.disjoint_left.mp hVS hxV h
  have hxim : (e x).im ≠ 0 := fun h => hxS ((hiff x hxs).mpr h)
  obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * (e x).im := by
    rcases lt_or_gt_of_ne hxim with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  obtain ⟨H, hH⟩ : ∃ H : Set ℂ, H = Metric.ball (0:ℂ) 1 ∩ {w : ℂ | 0 < σ * w.im} := ⟨_, rfl⟩
  have hlin : IsLinearMap ℝ (fun w : ℂ => σ * w.im) := by
    constructor
    · intro a b; simp [mul_add]
    · intro c a; simp; ring
  have hHconv : Convex ℝ H := by
    rw [hH]; exact (convex_ball 0 1).inter (convex_halfSpace_gt hlin 0)
  have hHt : H ⊆ e.target := by
    intro w hw; rw [hH] at hw; rw [htar]; exact hw.1
  have hHpre : IsPreconnected (e.symm '' H) :=
    hHconv.isPreconnected.image _ (e.continuousOn_symm.mono hHt)
  have hPV : e.symm '' H ⊆ V := by
    apply hHpre.subset_of_closure_inter_subset hVo
    · refine ⟨x, ⟨e x, ?_, e.left_inv hxs⟩, hxV⟩
      rw [hH]
      refine ⟨?_, hσx⟩
      rw [← htar]; exact e.map_source hxs
    · rintro y ⟨hycl, w, hwH, rfl⟩
      by_contra hyV
      have hyS := hcl ⟨hycl, hyV⟩
      have hwt := hHt hwH
      have h0 : w.im = 0 := by
        have := (hiff _ (e.map_target hwt)).mp hyS
        rwa [e.right_inv hwt] at this
      rw [hH] at hwH
      have h1 : 0 < σ * w.im := hwH.2
      rw [h0, mul_zero] at h1
      exact lt_irrefl 0 h1
  rintro q ⟨hqs, hqS⟩
  have hqim : (e q).im = 0 := (hiff q hqs).mp hqS
  obtain ⟨ht1, ht2⟩ := push e q hqs
  have hσt : Tendsto (fun δ : ℝ => σ * δ) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => σ * δ) (𝓝 0) (𝓝 (σ * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto (ht1.comp hσt)
  filter_upwards [hσt.eventually ht2, self_mem_nhdsWithin] with δ hδt hδ
  apply hPV
  refine ⟨e q + ((σ * δ : ℝ) : ℂ) * Complex.I, ?_, rfl⟩
  rw [hH]
  refine ⟨by rw [← htar]; exact hδt, ?_⟩
  show 0 < σ * (e q + ((σ * δ : ℝ) : ℂ) * Complex.I).im
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, hqim]
  have : σ * (0 + (σ * δ * 1 + 0 * 0)) = (σ * σ) * δ := by ring
  rw [this, hσ, one_mul]
  exact hδ

/-- The lift is analytic on the open disk. -/
theorem lift_analytic (Γ : AddSubgroup ℂ) (hΓ : IsDiscrete (Γ : Set ℂ)) (u : ℂ → ℂ ⧸ Γ)
    (hhol : OMA.S_mo_488598.HolomorphicOnQuotient u (Metric.ball 0 1)) (v : ℂ → ℂ)
    (hvc : ContinuousOn v (Metric.closedBall 0 1))
    (hvlift : ∀ z ∈ Metric.closedBall (0:ℂ) 1, QuotientAddGroup.mk (s := Γ) (v z) = u z) :
    AnalyticOnNhd ℂ v (Metric.ball 0 1) := by
  intro z hz
  obtain ⟨V, g, hVo, hzV, hVsub, hg, hgu⟩ := hhol z hz
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo z hzV
  have hsub : ∀ y ∈ Metric.ball z ε, y ∈ Metric.closedBall (0:ℂ) 1 := fun y hy =>
    Metric.ball_subset_closedBall (hVsub (hεV hy))
  have hconst : ∀ w ∈ Metric.ball z ε, v w - g w = v z - g z := by
    intro w hw
    refine (convex_ball z ε).isPreconnected.constant_of_mapsTo hΓ
      (f := fun w => v w - g w) ?_ ?_ hw (Metric.mem_ball_self hε)
    · exact (hvc.mono hsub).sub (hg.continuousOn.mono hεV)
    · intro y hy
      have h1 := hvlift y (hsub y hy)
      rw [← hgu y (hεV hy)] at h1
      have h2 : -v y + g y ∈ Γ := QuotientAddGroup.eq.mp h1
      have e : v y - g y = -(-v y + g y) := by ring
      show v y - g y ∈ Γ
      rw [e]
      exact Γ.neg_mem h2
  have hev : (fun w => g w + (v z - g z)) =ᶠ[𝓝 z] v := by
    filter_upwards [Metric.ball_mem_nhds z hε] with w hw
    have := hconst w hw
    linear_combination -this
  exact ((hg z hzV).add analyticAt_const).congr hev

end OMA.S_mo_488598.Pf

theorem OMA.solution : type_of% @OMA.S_mo_488598.main := by
  intro Γ hΓ hperiod γ hγ hflat u hu hhol hboundary
  have hdisc : DiscreteTopology Γ := hΓ.to_subtype
  have hcov : IsCoveringMap (QuotientAddGroup.mk (s := Γ)) :=
    (AddSubgroup.isAddQuotientCoveringMap_of_comm Γ hΓ).isCoveringMap
  -- integer translates
  have hZ : ∀ n : ℤ, (n : ℂ) ∈ Γ := fun n => by simpa using Γ.zsmul_mem hperiod n
  have hδ : Function.Periodic (fun s : ℝ => γ s - (s : ℂ)) 1 := by
    intro s
    show γ (s + 1) - ((s + 1 : ℝ) : ℂ) = γ s - (s : ℂ)
    rw [hγ]; push_cast; ring
  have hγz : ∀ (s : ℝ) (n : ℤ), γ (s + n) = γ s + n := by
    intro s n
    have := (hδ.int_mul n) s
    simp only [mul_one] at this
    push_cast at this
    linear_combination this
  -- the lifted curve set is closed
  obtain ⟨St, hSt⟩ : ∃ St : Set ℂ,
      St = (QuotientAddGroup.mk (s := Γ)) ⁻¹' (QuotientAddGroup.mk '' Set.range γ) := ⟨_, rfl⟩
  have hC : (QuotientAddGroup.mk (s := Γ) '' Set.range γ) =
      (fun t => QuotientAddGroup.mk (s := Γ) (γ t)) '' Set.Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
      apply QuotientAddGroup.eq.mpr
      have : γ t = γ (Int.fract t) + ⌊t⌋ := by rw [← hγz, Int.fract_add_floor]
      rw [this, neg_add_cancel_left]
      exact hZ ⌊t⌋
    · rintro ⟨t, -, rfl⟩
      exact ⟨γ t, ⟨t, rfl⟩, rfl⟩
  have hStc : IsClosed St := by
    rw [hSt, hC]
    exact (isCompact_Icc.image (hcov.continuous.comp γ.continuous)).isClosed.preimage
      hcov.continuous
  have hflat' : OMA.S_mo_488598.LocallyFlat St := by rw [hSt]; exact hflat
  -- lift of the disk
  have hconv : Convex ℝ (Metric.closedBall (0:ℂ) 1) := convex_closedBall 0 1
  have h0mem : (0:ℂ) ∈ Metric.closedBall (0:ℂ) 1 := Metric.mem_closedBall_self zero_le_one
  have hcontr : ContractibleSpace (Metric.closedBall (0:ℂ) 1) :=
    hconv.contractibleSpace ⟨0, h0mem⟩
  have hlpc : LocallyPathConnectedSpace (Metric.closedBall (0:ℂ) 1) :=
    hconv.locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := QuotientAddGroup.mk_surjective (u 0)
  obtain ⟨F, ⟨-, hFlift⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨(Metric.closedBall (0:ℂ) 1).domRestrict u, continuousOn_iff_continuous_domRestrict.mp hu⟩
    ⟨0, h0mem⟩ e₀ he₀
  obtain ⟨v, hv⟩ : ∃ v : ℂ → ℂ, ∀ z (h : z ∈ Metric.closedBall (0:ℂ) 1), v z = F ⟨z, h⟩ := by
    classical
    exact ⟨fun z => if h : z ∈ Metric.closedBall (0:ℂ) 1 then F ⟨z, h⟩ else 0,
      fun z h => dif_pos h⟩
  have hvlift : ∀ z ∈ Metric.closedBall (0:ℂ) 1, QuotientAddGroup.mk (s := Γ) (v z) = u z := by
    intro z hz
    rw [hv z hz]
    exact congrFun hFlift ⟨z, hz⟩
  have hvc : ContinuousOn v (Metric.closedBall 0 1) := by
    have : (Metric.closedBall (0:ℂ) 1).domRestrict v = F := by
      funext ⟨z, hz⟩
      rw [Set.domRestrict_apply, hv z hz]
    rw [continuousOn_iff_continuous_domRestrict, this]
    exact F.continuous
  have hvan := OMA.S_mo_488598.Pf.lift_analytic Γ hΓ u hhol v hvc hvlift
  -- boundary values lie in the lifted curve set
  have hvS : ∀ z ∈ Metric.sphere (0:ℂ) 1, v z ∈ St := by
    intro z hz
    rw [hSt]
    show QuotientAddGroup.mk (s := Γ) (v z) ∈ QuotientAddGroup.mk '' Set.range γ
    rw [hvlift z (Metric.sphere_subset_closedBall hz)]
    exact hboundary hz
  rcases hvan.is_constant_or_isOpen (convex_ball (0:ℂ) 1).isPreconnected with ⟨w, hw⟩ | hopen
  · -- the lift is constant
    have heq : Set.EqOn v (fun _ => w) (Metric.closedBall 0 1) :=
      Set.EqOn.of_subset_closure hw hvc continuousOn_const Metric.ball_subset_closedBall
        (closure_ball (0:ℂ) one_ne_zero).symm.subset
    intro z hz
    rw [← hvlift z hz, ← hvlift 0 h0mem, heq hz, heq h0mem]
  · exfalso
    have hK : IsCompact (v '' Metric.closedBall 0 1) :=
      (isCompact_closedBall (0:ℂ) 1).image_of_continuousOn hvc
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨W, hW⟩ : ∃ W : Set ℂ, W = v '' Metric.ball 0 1 := ⟨_, rfl⟩
    have hWo : IsOpen W := by rw [hW]; exact hopen _ subset_rfl Metric.isOpen_ball
    obtain ⟨V, hV⟩ : ∃ V : Set ℂ, V = W \ St := ⟨_, rfl⟩
    have hVo : IsOpen V := by rw [hV]; exact hWo.sdiff hStc
    have hVK : V ⊆ v '' Metric.closedBall 0 1 := by
      rw [hV, hW]
      exact Set.sdiff_subset.trans (Set.image_mono Metric.ball_subset_closedBall)
    have hclK : closure V ⊆ v '' Metric.closedBall 0 1 := closure_minimal hVK hK.isClosed
    have hVS : Disjoint V St := by rw [hV]; exact Set.disjoint_sdiff_left
    have hcl : closure V \ V ⊆ St := by
      rintro y ⟨hycl, hyV⟩
      obtain ⟨z, hz, rfl⟩ := hclK hycl
      by_cases hz1 : z ∈ Metric.ball (0:ℂ) 1
      · by_contra hS
        apply hyV
        rw [hV, hW]
        exact ⟨⟨z, hz1, rfl⟩, hS⟩
      · apply hvS
        rw [Metric.mem_sphere]
        rw [Metric.mem_closedBall] at hz
        rw [Metric.mem_ball] at hz1
        linarith
    have hVne : V.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, hV, Set.sdiff_eq_empty] at hne
      have h1 := OMA.S_mo_488598.Pf.no_open St hflat' W hWo hne
      have h2 : v 0 ∈ W := by rw [hW]; exact ⟨0, Metric.mem_ball_self one_pos, rfl⟩
      rw [h1] at h2
      exact h2
    obtain ⟨p, hpcl, hpV⟩ : (closure V \ V).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      have hVc : IsClosed V := closure_subset_iff_isClosed.mp hne
      have hVu : V = Set.univ := (isClopen_iff.mp ⟨hVc, hVo⟩).resolve_left hVne.ne_empty
      have hm : (((R + 1 : ℝ)) : ℂ) ∈ closure V := subset_closure (by rw [hVu]; trivial)
      have := hR (hclK hm)
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at this
      linarith [le_abs_self (R + 1)]
    have hpS : p ∈ St := hcl ⟨hpcl, hpV⟩
    have hpS' := hpS
    rw [hSt] at hpS'
    obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hpS'
    have hmc : -γ t₀ + p ∈ Γ := QuotientAddGroup.eq.mp ht₀
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℂ, c₀ = -γ t₀ + p := ⟨_, rfl⟩
    rw [← hc₀] at hmc
    have hmemSt : ∀ t, γ t + c₀ ∈ St := by
      intro t
      rw [hSt]
      refine ⟨γ t, ⟨t, rfl⟩, ?_⟩
      apply QuotientAddGroup.eq.mpr
      rw [neg_add_cancel_left]
      exact hmc
    obtain ⟨T, hT⟩ : ∃ T : Set ℝ, T = {t : ℝ | γ t + c₀ ∈ closure V} := ⟨_, rfl⟩
    have hgc : Continuous (fun t : ℝ => γ t + c₀) := γ.continuous.add continuous_const
    have hTc : IsClosed T := by rw [hT]; exact isClosed_closure.preimage hgc
    have hTo : IsOpen T := by
      rw [isOpen_iff_forall_mem_open]
      intro t ht
      rw [hT] at ht
      obtain ⟨O, hOo, hqO, hOS⟩ := OMA.S_mo_488598.Pf.keyO St hflat' V hVo hVS hcl
        (γ t + c₀) ht (hmemSt t)
      refine ⟨{s | γ s + c₀ ∈ O}, ?_, hOo.preimage hgc, hqO⟩
      intro s hs
      rw [hT]
      exact hOS ⟨hs, hmemSt s⟩
    have hTne : T ≠ ∅ := by
      apply Set.nonempty_iff_ne_empty.mp
      refine ⟨t₀, ?_⟩
      rw [hT]
      show γ t₀ + c₀ ∈ closure V
      rw [hc₀, add_neg_cancel_left]
      exact hpcl
    have hTu : T = Set.univ := (isClopen_iff.mp ⟨hTc, hTo⟩).resolve_left hTne
    obtain ⟨n, hn⟩ := exists_nat_gt (R + ‖γ 0 + c₀‖)
    have hnT : ((n : ℤ) : ℝ) ∈ T := by rw [hTu]; trivial
    rw [hT] at hnT
    have hn2 := hR (hclK hnT)
    rw [Metric.mem_closedBall, dist_zero_right] at hn2
    have hγn := hγz 0 n
    rw [zero_add] at hγn
    rw [hγn] at hn2
    have h3 := norm_sub_le (γ 0 + ((n : ℤ) : ℂ) + c₀) (γ 0 + c₀)
    have e : γ 0 + ((n : ℤ) : ℂ) + c₀ - (γ 0 + c₀) = ((n : ℤ) : ℂ) := by ring
    rw [e] at h3
    have h4 : ‖((n : ℤ) : ℂ)‖ = n := by simp
    rw [h4] at h3
    linarith
