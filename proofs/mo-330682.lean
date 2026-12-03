import OMAStatements.S_mo_330682
import Mathlib

theorem OMA.aux330682_lo {F G : ℝ → ℝ} {z : ℝ} (hG : HasDerivAt G 0 z)
    (hle : ∀ w, |F w - F z| ≤ |G w - G z|) : HasDerivAt F 0 z := by
  rw [hasDerivAt_iff_isLittleO] at hG ⊢
  simp only [smul_zero, sub_zero] at hG ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ hG
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun w => ?_)
  simp only [Real.norm_eq_abs, one_mul]
  exact hle w

theorem OMA.aux330682_abs (G : ℝ → ℝ) (hG : Differentiable ℝ G)
    (hG2 : Differentiable ℝ (deriv G)) (z : ℝ)
    (hcase : G z ≠ 0 ∨ (G z = 0 ∧ deriv G z = 0 ∧ deriv (deriv G) z = 0)) :
    DifferentiableAt ℝ (fun w => |G w|) z ∧
      DifferentiableAt ℝ (deriv fun w => |G w|) z := by
  have hpos : ∀ w, 0 < G w → (fun v => |G v|) =ᶠ[nhds w] G := by
    intro w hw
    have : ∀ᶠ v in nhds w, 0 < G v :=
      (hG w).continuousAt.eventually (lt_mem_nhds hw)
    filter_upwards [this] with v hv
    exact abs_of_pos hv
  have hneg : ∀ w, G w < 0 → (fun v => |G v|) =ᶠ[nhds w] (fun v => -G v) := by
    intro w hw
    have : ∀ᶠ v in nhds w, G v < 0 :=
      (hG w).continuousAt.eventually (gt_mem_nhds hw)
    filter_upwards [this] with v hv
    exact abs_of_neg hv
  rcases hcase with hne | ⟨h0, h1, h2⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e := hneg z hlt
      refine ⟨(hG z).neg.congr_of_eventuallyEq e, ?_⟩
      have e2 := e.deriv
      have e3 : deriv (fun v => -G v) = fun v => -deriv G v := by
        funext v; exact deriv.neg
      rw [e3] at e2
      exact (hG2 z).neg.congr_of_eventuallyEq e2
    · have e := hpos z hgt
      exact ⟨(hG z).congr_of_eventuallyEq e, (hG2 z).congr_of_eventuallyEq e.deriv⟩
  · have hmin : ∀ w, G w = 0 → deriv (fun v => |G v|) w = 0 := by
      intro w hw
      apply IsLocalMin.deriv_eq_zero
      refine Filter.Eventually.of_forall fun v => ?_
      simp only [hw, abs_zero]
      exact abs_nonneg _
    have hbd : ∀ w, |deriv (fun v => |G v|) w| ≤ |deriv G w| := by
      intro w
      rcases lt_trichotomy (G w) 0 with hlt | heq | hgt
      · rw [(hneg w hlt).deriv_eq, show deriv (fun v => -G v) w = -deriv G w from deriv.neg, abs_neg]
      · rw [hmin w heq, abs_zero]; exact abs_nonneg _
      · rw [(hpos w hgt).deriv_eq]
    refine ⟨?_, ?_⟩
    · have hd : HasDerivAt G 0 z := by
        have := (hG z).hasDerivAt; rwa [h1] at this
      refine (OMA.aux330682_lo hd fun w => ?_).differentiableAt
      rw [h0, abs_zero, sub_zero, sub_zero, abs_abs]
    · have hd : HasDerivAt (deriv G) 0 z := by
        have := (hG2 z).hasDerivAt; rwa [h2] at this
      refine (OMA.aux330682_lo hd fun w => ?_).differentiableAt
      rw [hmin z h0, h1, sub_zero, sub_zero]
      exact hbd w

theorem OMA.aux330682_count (F F' : ℝ → ℝ) (hF : ∀ z, HasDerivAt F (F' z) z) :
    {z | F z = 0 ∧ F' z ≠ 0}.Countable := by
  set S := {z | F z = 0 ∧ F' z ≠ 0} with hS
  refine (countable_setOfPred_isolated_right_within (s := S)).mono ?_
  intro x hx
  refine ⟨hx, ?_⟩
  rw [← Filter.empty_mem_iff_bot]
  have h1 : ∀ᶠ z in nhdsWithin x {x}ᶜ, F z ≠ F x := (hF x).eventually_ne hx.2
  have h2 : ∀ᶠ z in nhdsWithin x (S ∩ Set.Ioi x), F z ≠ F x :=
    nhdsWithin_mono _ (fun z hz => ne_of_gt hz.2) h1
  have h3 : ∀ᶠ z in nhdsWithin x (S ∩ Set.Ioi x), z ∈ S :=
    Filter.mem_of_superset self_mem_nhdsWithin fun z hz => hz.1
  filter_upwards [h2, h3] with z hz1 hz2
  exact hz1 (hz2.1.trans hx.1.symm)

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_330682.main := by
  intro n f hf hpos _ _ x a c _ h
  set u : ℝ → ℝ := fun z => Real.log (f (x + c * z)) - Real.log (f x) with hu_def
  set K : (Fin n → ℝ) → ℝ := fun y => ∑ i, (Real.log (f (y i)) - Real.log (f (a i))) with hK_def
  have hlogf : ContDiff ℝ 3 (fun t => Real.log (f t)) := hf.log fun t => (hpos t).ne'
  have hu : ContDiff ℝ 3 u := by
    have : ContDiff ℝ 3 (fun z : ℝ => x + c * z) := by fun_prop
    exact (hlogf.comp this).sub contDiff_const
  have hu1 : ContDiff ℝ 2 (deriv u) := hu.deriv'
  have hu2 : ContDiff ℝ 1 (deriv (deriv u)) := hu1.deriv'
  have hud : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu1d : Differentiable ℝ (deriv u) := hu1.differentiable (by norm_num)
  have hu2c : Continuous (deriv (deriv u)) := hu2.continuous
  have hKc : Continuous K := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hlogf.continuous.comp (continuous_apply i))).sub continuous_const
  set N : Set (ℝ × (Fin n → ℝ)) :=
    {p | u p.1 + K p.2 = 0 ∧ (deriv u p.1 ≠ 0 ∨ deriv (deriv u) p.1 ≠ 0)} with hN
  have hNm : MeasurableSet N := by
    have hA : IsClosed {p : ℝ × (Fin n → ℝ) | u p.1 + K p.2 = 0} :=
      isClosed_eq ((hud.continuous.comp continuous_fst).add (hKc.comp continuous_snd))
        continuous_const
    have hB : IsOpen {p : ℝ × (Fin n → ℝ) | deriv u p.1 ≠ 0 ∨ deriv (deriv u) p.1 ≠ 0} :=
      (isOpen_ne_fun (hu1d.continuous.comp continuous_fst) continuous_const).union
        (isOpen_ne_fun (hu2c.comp continuous_fst) continuous_const)
    exact hA.measurableSet.inter hB.measurableSet
  refine ⟨N, hNm, ?_, ?_⟩
  · rw [Measure.prod_apply_symm hNm]
    have : ∀ y : Fin n → ℝ, volume ((fun z : ℝ => (z, y)) ⁻¹' N) = 0 := by
      intro y
      apply Set.Countable.measure_zero
      have c1 := OMA.aux330682_count (fun z => u z + K y) (deriv u)
        (fun z => (hud z).hasDerivAt.add_const (K y))
      have c2 := OMA.aux330682_count (deriv u) (deriv (deriv u))
        (fun z => (hu1d z).hasDerivAt)
      refine (c1.union c2).mono ?_
      rintro z ⟨hz1, hz2⟩
      by_cases hd : deriv u z = 0
      · right
        exact ⟨hd, hz2.resolve_left (not_not.mpr hd)⟩
      · left
        exact ⟨hz1, hd⟩
    simp [this]
  · rintro ⟨z, y⟩ hp
    let G : ℝ → ℝ := fun w => Real.exp (u w + K y) - 1
    have hGd : ∀ w, HasDerivAt G (Real.exp (u w + K y) * deriv u w) w := by
      intro w
      exact (((hud w).hasDerivAt.add_const (K y)).exp).sub_const 1
    have hderivG : deriv G = fun w => Real.exp (u w + K y) * deriv u w := by
      funext w; exact (hGd w).deriv
    have hG : Differentiable ℝ G := fun w => (hGd w).differentiableAt
    have hE : ∀ w, HasDerivAt (fun w => Real.exp (u w + K y))
        (Real.exp (u w + K y) * deriv u w) w :=
      fun w => ((hud w).hasDerivAt.add_const (K y)).exp
    have hG2d : ∀ w, HasDerivAt (deriv G)
        (Real.exp (u w + K y) * deriv u w * deriv u w +
          Real.exp (u w + K y) * deriv (deriv u) w) w := by
      intro w
      rw [hderivG]
      exact (hE w).mul (hu1d w).hasDerivAt
    have hG2 : Differentiable ℝ (deriv G) := fun w => (hG2d w).differentiableAt
    have key := OMA.aux330682_abs G hG hG2 z ?_
    · exact key
    · by_cases h0 : u z + K y = 0
      · right
        have hnot : ¬ (deriv u z ≠ 0 ∨ deriv (deriv u) z ≠ 0) := fun hh => hp ⟨h0, hh⟩
        push Not at hnot
        refine ⟨?_, ?_, ?_⟩
        · show Real.exp (u z + K y) - 1 = 0
          rw [h0, Real.exp_zero, sub_self]
        · rw [hderivG]
          show Real.exp (u z + K y) * deriv u z = 0
          rw [hnot.1, mul_zero]
        · rw [(hG2d z).deriv, hnot.1, hnot.2]
          ring
      · left
        show Real.exp (u z + K y) - 1 ≠ 0
        intro hh
        apply h0
        rw [sub_eq_zero, Real.exp_eq_one_iff] at hh
        exact hh
