import OMAStatements.S_mo_34586
import Mathlib

open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_34586.main := by
  intro E M D F _ _ _ _ _ _ _ _ _ _ _ _ _ _ P hP hidem hrank
  constructor
  · rintro ⟨U, g, f, hU, hg, hf, hfr, hc⟩
    have key : ∀ j, ∃ V : Set M, IsOpen V ∧ j ∈ V ∧ V ⊆ U j ∧
        ∀ x ∈ V, ∀ u : D, u ≠ 0 → 0 < ⟪f j x u, P x (f j j u)⟫ := by
      intro j
      have hj := (hU j).2
      set A := f j j with hA
      obtain ⟨K, hK0, hK⟩ := (A : D →ₗ[ℝ] F).exists_antilipschitzWith
        (LinearMap.ker_eq_bot.2 (hfr j j hj).1)
      have hKr : (0:ℝ) < K := by exact_mod_cast hK0
      set ε : ℝ := 1 / (4 * K) with hε
      have hε0 : 0 < ε := by positivity
      have c1 : ContinuousAt (fun x => ‖f j x - A‖) j :=
        (((hf j).continuousOn.continuousAt ((hU j).1.mem_nhds hj)).sub continuousAt_const).norm
      have c2 : ContinuousAt (fun x => ‖(P x).comp A - A‖) j :=
        (((hP.continuous.clm_comp continuous_const).sub continuous_const).norm).continuousAt
      have z1 : ‖f j j - A‖ = 0 := by simp [hA]
      have z2 : ‖(P j).comp A - A‖ = 0 := by
        have : (P j).comp A = A := by
          ext u
          have hm : A u ∈ LinearMap.range (P j).toLinearMap := by
            rw [← (hfr j j hj).2]
            exact ⟨u, rfl⟩
          obtain ⟨w, hw⟩ := hm
          change P j (A u) = A u
          rw [← hw]
          exact hidem j w
        simp [this]
      have e1 : ∀ᶠ x in 𝓝 j, ‖f j x - A‖ < ε := c1.eventually_lt_const (show ‖f j j - A‖ < ε by rw [z1]; exact hε0)
      have e2 : ∀ᶠ x in 𝓝 j, ‖(P x).comp A - A‖ < ε :=
        c2.eventually_lt_const (show ‖(P j).comp A - A‖ < ε by rw [z2]; exact hε0)
      obtain ⟨V, hV, hVo, hjV⟩ := mem_nhds_iff.1
        ((e1.and e2).and ((hU j).1.mem_nhds hj))
      refine ⟨V, hVo, hjV, fun x hx => (hV hx).2, fun x hx u hu => ?_⟩
      obtain ⟨⟨h1, h2⟩, -⟩ := hV hx
      have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hb : ‖u‖ ≤ K * ‖A u‖ := by
        have := hK.le_mul_dist u 0
        simpa using this
      have ha : 0 < ‖A u‖ := by
        rcases (norm_nonneg (A u)).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at hb
          linarith
      have small : ∀ T : D →L[ℝ] F, ‖T‖ < ε → ‖T u‖ ≤ ‖A u‖ / 4 := by
        intro T hT
        calc ‖T u‖ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
          _ ≤ ε * (K * ‖A u‖) := mul_le_mul hT.le hb (norm_nonneg _) hε0.le
          _ = ‖A u‖ / 4 := by rw [hε]; field_simp
      have s1 := small _ h1
      have s2 := small _ h2
      set a := A u
      set p := (f j x - A) u with hp
      set q := ((P x).comp A - A) u with hq
      have r1 : f j x u = a + p := by simp [hp, a]
      have r2 : P x (A u) = a + q := by simp [hq, a]
      rw [r1, r2]
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
      have i1 := neg_le_of_abs_le (abs_real_inner_le_norm a q)
      have i2 := neg_le_of_abs_le (abs_real_inner_le_norm p a)
      have i3 := neg_le_of_abs_le (abs_real_inner_le_norm p q)
      have m1 := mul_le_mul_of_nonneg_left s2 ha.le
      have m2 := mul_le_mul_of_nonneg_right s1 ha.le
      have m3 := mul_le_mul s1 s2 (norm_nonneg q) (by positivity : (0:ℝ) ≤ ‖a‖/4)
      nlinarith [mul_pos ha ha]
    choose V hVo hjV hVU hpos using key
    refine ⟨V, g, fun j => f j j, fun i => ⟨hVo i, hjV i⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun i j x hi hj => hg.1 i j x (hVU i hi) (hVU j hj)
    · exact fun i x hi => hg.2.1 i x (hVU i hi)
    · exact fun i j k x hi hj hk => hg.2.2 i j k x (hVU i hi) (hVU j hj) (hVU k hk)
    · intro i x hx v hv
      refine ⟨f i x v, fun j hj => ?_⟩
      have h := hc i j x (hVU i hx) (hVU j hj) v
      have hne : g j i x v ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        exact hv ((hfr i x (hVU i hx)).1 (by rw [← h, map_zero]))
      rw [← h]
      exact hpos j x hj _ hne
  · rintro ⟨U, g, C, hU, hg, hpos⟩
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) (M := M) (s := univ)
      isClosed_univ U (fun i => (hU i).1) (fun x _ => mem_iUnion.2 ⟨x, (hU x).2⟩)
    let term : M → M → M → (D →L[ℝ] F) := fun i j x => ρ j x • (P x).comp ((C j).comp (g j i x))
    let f : M → M → (D →L[ℝ] F) := fun i x => ∑ᶠ j, term i j x
    have hfin : ∀ x, ∃ s : Finset M, ∀ i, f i x = ∑ j ∈ s, term i j x := by
      intro x
      refine ⟨(ρ.locallyFinite.point_finite x).toFinset, fun i => ?_⟩
      refine finsum_eq_sum_of_support_subset _ (fun j hj => ?_)
      rw [Set.Finite.coe_toFinset]
      intro h0
      exact hj (by simp [term, h0])
    have happ : ∀ i x v, ∃ s : Finset M, f i x v = ∑ j ∈ s, ρ j x • P x (C j (g j i x v)) ∧
        ∑ j ∈ s, ρ j x = 1 := by
      intro i x v
      have hfs := ρ.locallyFinite.point_finite x
      refine ⟨hfs.toFinset, ?_, ?_⟩
      · have : f i x = ∑ j ∈ hfs.toFinset, term i j x := by
          refine finsum_eq_sum_of_support_subset _ (fun j hj => ?_)
          rw [Set.Finite.coe_toFinset]
          intro h0
          exact hj (by simp [term, h0])
        rw [this, _root_.sum_apply]
        rfl
      · rw [← ρ.sum_eq_one (mem_univ x)]
        refine (finsum_eq_sum_of_support_subset _ ?_).symm
        rw [Set.Finite.coe_toFinset]
        exact fun j hj => hj
    have hsub : ∀ j x, ρ j x ≠ 0 → x ∈ U j := fun j x h => hρ j (subset_tsupport _ h)
    have inj : ∀ i x, x ∈ U i → Function.Injective (f i x) := by
      intro i x hx
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      obtain ⟨y, hy⟩ := hpos i x hx v hv0
      obtain ⟨s, hs, h1⟩ := happ i x v
      have : 0 < ⟪y, f i x v⟫ := by
        rw [hs, inner_sum]
        refine Finset.sum_pos' (fun j _ => ?_) ?_
        · rw [real_inner_smul_right]
          by_cases h : ρ j x = 0
          · simp [h]
          · exact mul_nonneg (ρ.nonneg j x) (hy j (hsub j x h)).le
        · obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
          refine ⟨j, hj, ?_⟩
          rw [real_inner_smul_right]
          exact mul_pos (lt_of_le_of_ne (ρ.nonneg j x) hne.symm) (hy j (hsub j x hne))
      rw [hv, inner_zero_right] at this
      exact lt_irrefl _ this
    refine ⟨U, g, f, hU, hg, ?_, ?_, ?_⟩
    · intro i x0 hx0
      apply ContMDiffAt.contMDiffWithinAt
      obtain ⟨t, ht, hfint⟩ := ρ.locallyFinite x0
      have heq : f i =ᶠ[𝓝 x0] fun x => ∑ j ∈ hfint.toFinset, term i j x := by
        filter_upwards [ht] with x hx
        refine finsum_eq_sum_of_support_subset _ (fun j hj => ?_)
        rw [Set.Finite.coe_toFinset]
        refine ⟨x, ?_, hx⟩
        intro h0
        exact hj (by simp [term, h0])
      refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
      refine ContMDiffAt.sum (fun j _ => ?_)
      by_cases h : x0 ∈ tsupport (ρ j)
      · have hc := hg.1 i j x0 hx0 (hρ j h)
        have : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] F) ∞
            (fun x => ρ j x • (P x).comp ((C j).comp (g j i x0))) x0 :=
          ((ρ j).contMDiff x0).smul ((hP x0).clm_comp contMDiffAt_const)
        refine this.congr_of_eventuallyEq ?_
        filter_upwards [hc] with x hx
        simp only [term, hx]
      · have : term i j =ᶠ[𝓝 x0] fun _ => 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with x hx
          simp [term, hx]
        exact contMDiffAt_const.congr_of_eventuallyEq this
    · intro i x hx
      refine ⟨inj i x hx, ?_⟩
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨v, rfl⟩
        obtain ⟨s, hs, -⟩ := happ i x v
        change f i x v ∈ _
        rw [hs]
        exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ⟨_, rfl⟩)
      · rw [LinearMap.finrank_range_of_inj (inj i x hx), hrank]
    · intro i j x hi hj v
      obtain ⟨s, hs⟩ := hfin x
      rw [hs i, hs j, _root_.sum_apply, _root_.sum_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases h : ρ k x = 0
      · simp [term, h]
      · change ρ k x • P x (C k (g k j x (g j i x v))) = ρ k x • P x (C k (g k i x v))
        rw [hg.2.2 i j k x hi hj (hsub k x h)]
