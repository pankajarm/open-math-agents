import OMAStatements.S_mo_443835
import Mathlib

namespace OMA.W237

open Filter Topology Set

/-- One-dimensional core: at a local maximum, a positive weight times the derivative
cannot have positive derivative. -/
theorem key1 (f fd W : ℝ → ℝ) (t0 G' : ℝ) (hmax : IsLocalMax f t0)
    (hf : ∀ᶠ t in 𝓝 t0, HasDerivAt f (fd t) t) (hW : ∀ᶠ t in 𝓝 t0, 0 < W t)
    (hG : HasDerivAt (fun t => W t * fd t) G' t0) : G' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have h0 : fd t0 = 0 := hmax.hasDerivAt_eq_zero hf.self_of_nhds
  have hG0 : W t0 * fd t0 = 0 := by rw [h0, mul_zero]
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hG).eventually (lt_mem_nhds hpos)
  have hsl' : ∀ᶠ t in 𝓝[>] t0, 0 < slope (fun t => W t * fd t) t0 t :=
    nhdsWithin_mono _ (fun t (ht : t0 < t) => ne_of_gt ht) hsl
  have h1 : ∀ᶠ t in 𝓝 t0, HasDerivAt f (fd t) t ∧ 0 < W t ∧ f t ≤ f t0 :=
    (hf.and hW).and hmax |>.mono fun t ht => ⟨ht.1.1, ht.1.2, ht.2⟩
  have h2 : ∀ᶠ t in 𝓝[>] t0, (HasDerivAt f (fd t) t ∧ 0 < W t ∧ f t ≤ f t0) ∧
      0 < slope (fun t => W t * fd t) t0 t ∧ t0 < t :=
    (h1.filter_mono nhdsWithin_le_nhds).and (hsl'.and self_mem_nhdsWithin)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  have hb0 : t0 < b := hb
  set t1 := (t0 + b) / 2 with ht1
  have ht01 : t0 < t1 := by rw [ht1]; linarith
  have ht1b : t1 < b := by rw [ht1]; linarith
  have hin : ∀ x ∈ Ioo t0 t1, x ∈ Ioo t0 b := fun x hx => ⟨hx.1, hx.2.trans ht1b⟩
  have hcont : ContinuousOn f (Icc t0 t1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h
      exact (h1.self_of_nhds).1.continuousAt.continuousWithinAt
    · have := hsub ⟨h, lt_of_le_of_lt hx.2 ht1b⟩
      exact this.1.1.continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f fd ht01 hcont
    (fun x hx => (hsub (hin x hx)).1.1)
  have hc' := hsub (hin c hc)
  have hfdc : 0 < fd c := by
    have hs := hc'.2.1
    rw [slope_def_field, hG0, sub_zero] at hs
    have hd : 0 < c - t0 := by linarith [hc.1]
    have hp : 0 < W c * fd c := by
      have := (div_pos_iff_of_pos_right hd).1 hs
      exact this
    exact pos_of_mul_pos_right hp hc'.1.2.1.le
  have ht1' := (hsub ⟨ht01, ht1b⟩).1.2.2
  rw [hcd] at hfdc
  have : 0 < f t1 - f t0 := by
    have hd : 0 < t1 - t0 := by linarith
    exact (div_pos_iff_of_pos_right hd).1 hfdc
  linarith

theorem weight_update {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    OMA.S_mo_443835.weight (Function.update y i t) =
      t ^ 2 + ∑ j ∈ Finset.univ.erase i, y j ^ 2 := by
  unfold OMA.S_mo_443835.weight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem weight_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ OMA.S_mo_443835.weight y :=
  Finset.sum_nonneg fun j _ => sq_nonneg _

theorem weight_zero {n : ℕ} : OMA.S_mo_443835.weight (0 : Fin n → ℝ) = 0 := by
  simp [OMA.S_mo_443835.weight]

theorem continuous_weight {n : ℕ} : Continuous (OMA.S_mo_443835.weight (n := n)) := by
  unfold OMA.S_mo_443835.weight
  fun_prop

/-- At an interior local maximum (away from the origin) of `u + ε log weight`, the
weighted operator is strictly negative. -/
theorem local_max_contra {n : ℕ} [NeZero n] (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ)
    (hΩ : IsOpen Ω)
    (hdiff : ∀ x ∈ Ω, x ≠ 0 → ∀ i, DifferentiableAt ℝ (OMA.S_mo_443835.coordLine u x i) (x i) ∧
      DifferentiableAt ℝ (OMA.S_mo_443835.coordLine (OMA.S_mo_443835.flux u i) x i) (x i))
    (hsub : ∀ x ∈ Ω, x ≠ 0 →
      -(∑ i, deriv (OMA.S_mo_443835.coordLine (OMA.S_mo_443835.flux u i) x i) (x i)) /
        OMA.S_mo_443835.weight x ≤ 0)
    (ε : ℝ) (hε : 0 < ε) (y : Fin n → ℝ) (hy : y ∈ Ω) (hwy : 0 < OMA.S_mo_443835.weight y)
    (hmax : IsLocalMax (fun z => u z + ε * Real.log (OMA.S_mo_443835.weight z)) y) : False := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [weight_zero] at hwy
    exact lt_irrefl _ hwy
  have hS : 0 ≤ ∑ i, deriv (OMA.S_mo_443835.coordLine (OMA.S_mo_443835.flux u i) y i) (y i) := by
    have := hsub y hy hy0
    by_contra hneg
    push Not at hneg
    have : 0 < -(∑ i, deriv (OMA.S_mo_443835.coordLine (OMA.S_mo_443835.flux u i) y i) (y i)) /
        OMA.S_mo_443835.weight y := div_pos (by linarith) hwy
    linarith
  have hterm : ∀ i, deriv (OMA.S_mo_443835.coordLine (OMA.S_mo_443835.flux u i) y i) (y i)
      + ε * 2 ≤ 0 := by
    intro i
    set c := ∑ j ∈ Finset.univ.erase i, y j ^ 2 with hc
    set a := OMA.S_mo_443835.coordLine u y i with ha
    have hcont : Continuous fun t : ℝ => Function.update y i t :=
      continuous_const.update i continuous_id
    have hupd : Function.update y i (y i) = y := Function.update_eq_self i y
    have hev : ∀ᶠ t in 𝓝 (y i), Function.update y i t ∈ Ω ∧ Function.update y i t ≠ 0 ∧
        0 < t ^ 2 + c := by
      have hcy : Tendsto (fun t : ℝ => Function.update y i t) (𝓝 (y i)) (𝓝 y) := by
        have := hcont.tendsto (y i)
        rwa [hupd] at this
      have hw : Tendsto (fun t : ℝ => t ^ 2 + c) (𝓝 (y i)) (𝓝 (OMA.S_mo_443835.weight y)) := by
        have := (continuous_weight.tendsto y).comp hcy
        refine this.congr fun t => ?_
        simp only [Function.comp_apply, weight_update, hc]
      exact ((hcy.eventually (hΩ.mem_nhds hy)).and
        (hcy.eventually (isOpen_ne.mem_nhds hy0))).and (hw.eventually (lt_mem_nhds hwy))
        |>.mono fun t ht => ⟨ht.1.1, ht.1.2, ht.2⟩
    have hline : ∀ t, OMA.S_mo_443835.coordLine u (Function.update y i t) i = a := by
      intro t
      funext s
      simp [OMA.S_mo_443835.coordLine, ha, Function.update_idem]
    have hflux : OMA.S_mo_443835.coordLine (OMA.S_mo_443835.flux u i) y i =
        fun t => (t ^ 2 + c) * deriv a t := by
      funext t
      show OMA.S_mo_443835.weight (Function.update y i t) *
        deriv (OMA.S_mo_443835.coordLine u (Function.update y i t) i) ((Function.update y i t) i) = _
      rw [weight_update, ← hc, hline t, Function.update_self]
    have hfluxd : HasDerivAt (fun t => (t ^ 2 + c) * deriv a t)
        (deriv (OMA.S_mo_443835.coordLine (OMA.S_mo_443835.flux u i) y i) (y i)) (y i) := by
      rw [← hflux]
      exact ((hdiff y hy hy0 i).2).hasDerivAt
    have hwd : ∀ t, HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * t) t := by
      intro t
      have := (hasDerivAt_pow 2 t).add_const c
      simpa using this
    have hmax1 : IsLocalMax (fun t => a t + ε * Real.log (t ^ 2 + c)) (y i) := by
      have hm := hmax
      rw [← hupd] at hm
      have := hm.comp_continuous (g := fun t : ℝ => Function.update y i t) (b := y i)
        hcont.continuousAt
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply, weight_update, hc, ha, OMA.S_mo_443835.coordLine]
    have key := key1 (fun t => a t + ε * Real.log (t ^ 2 + c))
      (fun t => deriv a t + ε * (2 * t / (t ^ 2 + c))) (fun t => t ^ 2 + c) (y i)
      (deriv (OMA.S_mo_443835.coordLine (OMA.S_mo_443835.flux u i) y i) (y i) + ε * 2) hmax1
      (hev.mono fun t ht => by
        have hda : DifferentiableAt ℝ a t := by
          have := (hdiff _ ht.1 ht.2.1 i).1
          rwa [hline t, Function.update_self] at this
        exact hda.hasDerivAt.add (((hwd t).log ht.2.2.ne').const_mul ε))
      (hev.mono fun t ht => ht.2.2) ?_
    · exact key
    · have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 + c) * deriv a t + ε * (2 * t))
          (deriv (OMA.S_mo_443835.coordLine (OMA.S_mo_443835.flux u i) y i) (y i) + ε * 2)
          (y i) := by
        refine hfluxd.add ?_
        have := ((hasDerivAt_id (y i)).const_mul 2).const_mul ε
        simpa using this
      refine h2.congr_of_eventuallyEq (hev.mono fun t ht => ?_)
      simp only
      field_simp [ht.2.2.ne']
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  nlinarith

end OMA.W237

open Filter Topology Set OMA.W237 in
theorem OMA.solution : type_of% @OMA.S_mo_443835.main := by
  intro n _ Ω u hΩ hbdd hcont hdiff hsub hbd
  have hK0 : IsCompact (closure Ω) := hbdd.isCompact_closure
  obtain ⟨M, hM⟩ := hK0.exists_bound_of_continuousOn hcont
  obtain ⟨L, hL⟩ : ∃ L, ∀ z ∈ closure Ω, OMA.S_mo_443835.weight z ≤ L := by
    obtain ⟨L, hL⟩ := (hK0.image continuous_weight).isBounded.bddAbove
    exact ⟨L, fun z hz => hL ⟨z, hz, rfl⟩⟩
  have main_ne : ∀ x ∈ Ω, x ≠ 0 → u x ≤ 0 := by
    intro x hx hx0
    by_contra hpos
    push Not at hpos
    set w := OMA.S_mo_443835.weight (n := n) with hw
    have hwx : 0 < w x := by
      rcases (weight_nonneg x).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx0
        funext j
        have h' : ∑ i, x i ^ 2 = 0 := h.symm
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 h' j
          (Finset.mem_univ j)
        simpa using this
    have hxc : x ∈ closure Ω := subset_closure hx
    have hLx : w x ≤ L := hL x hxc
    set Lg := Real.log L with hLg
    have hlogle : Real.log (w x) ≤ Lg := Real.log_le_log hwx hLx
    set D := Lg - Real.log (w x) with hD
    have hD0 : 0 ≤ D := by rw [hD]; linarith
    set ε := u x / (D + 1) with hε
    have hε0 : 0 < ε := div_pos hpos (by linarith)
    have hεD : ε * D < u x := by
      rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    set v := fun z => u z + ε * Real.log (w z) with hv
    have hvx : ε * Lg < v x := by
      simp only [hv]
      have : ε * D = ε * Lg - ε * Real.log (w x) := by rw [hD]; ring
      linarith
    set δ := min (w x) (Real.exp ((v x - M - 1) / ε)) with hδ
    have hδ0 : 0 < δ := lt_min hwx (Real.exp_pos _)
    have hδlog : ε * Real.log δ ≤ v x - M - 1 := by
      have : Real.log δ ≤ (v x - M - 1) / ε := by
        rw [← Real.log_exp ((v x - M - 1) / ε)]
        exact Real.log_le_log hδ0 (min_le_right _ _)
      calc ε * Real.log δ ≤ ε * ((v x - M - 1) / ε) := mul_le_mul_of_nonneg_left this hε0.le
        _ = v x - M - 1 := by field_simp
    set K := closure Ω ∩ {z | δ ≤ w z} with hK
    have hKc : IsCompact K := hK0.inter_right (isClosed_le continuous_const continuous_weight)
    have hxK : x ∈ K := ⟨hxc, by simp only [Set.mem_ofPred_eq, hδ]; exact min_le_left _ _⟩
    have hvc : ContinuousOn v K := by
      refine (hcont.mono inter_subset_left).add (continuousOn_const.mul ?_)
      refine ContinuousOn.log continuous_weight.continuousOn fun z hz => ?_
      exact (lt_of_lt_of_le hδ0 hz.2).ne'
    obtain ⟨y, hyK, hymax⟩ := hKc.exists_isMaxOn ⟨x, hxK⟩ hvc
    have hvy : v x ≤ v y := hymax hxK
    have hwy : 0 < w y := lt_of_lt_of_le hδ0 hyK.2
    by_cases hfr : y ∈ frontier Ω
    · have h1 : u y = 0 := hbd y hfr
      have h2 : Real.log (w y) ≤ Lg := Real.log_le_log hwy (hL y hyK.1)
      have : v y ≤ ε * Lg := by
        simp only [hv, h1, zero_add]
        exact mul_le_mul_of_nonneg_left h2 hε0.le
      linarith
    · have hyΩ : y ∈ Ω := by
        have : y ∈ interior Ω := by
          by_contra hni
          exact hfr ⟨hyK.1, hni⟩
        rwa [hΩ.interior_eq] at this
      rcases eq_or_lt_of_le (show δ ≤ w y from hyK.2) with heq | hlt
      · have : v y ≤ M + ε * Real.log δ := by
          simp only [hv, ← heq]
          have := hM y hyK.1
          have := le_abs_self (u y)
          rw [Real.norm_eq_abs] at *
          linarith
        linarith
      · have hnb : K ∈ 𝓝 y := by
          refine Filter.mem_of_superset ((hΩ.inter (isOpen_lt continuous_const
            continuous_weight)).mem_nhds ⟨hyΩ, hlt⟩) ?_
          exact fun z hz => ⟨subset_closure hz.1, show δ ≤ w z from (show δ < w z from hz.2).le⟩
        exact local_max_contra Ω u hΩ hdiff hsub ε hε0 y hyΩ hwy (hymax.isLocalMax hnb)
  intro x hx
  by_cases hx0 : x ≠ 0
  · exact main_ne x hx hx0
  · push Not at hx0
    subst hx0
    have hca : ContinuousAt u 0 := (hcont.mono subset_closure).continuousAt (hΩ.mem_nhds hx)
    have hev : ∀ᶠ z in 𝓝[≠] (0 : Fin n → ℝ), u z ≤ 0 := by
      have : ∀ᶠ z in 𝓝[≠] (0 : Fin n → ℝ), z ∈ Ω ∧ z ≠ 0 :=
        ((Filter.eventually_mem_set.2 (hΩ.mem_nhds hx)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
      exact this.mono fun z hz => main_ne z hz.1 hz.2
    have : Nontrivial (Fin n → ℝ) := by
      refine ⟨⟨0, fun _ => 1, fun h => ?_⟩⟩
      have := congrFun h ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      simp at this
    exact le_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds) hev
