import OMAStatements.S_mo_290596_c2
import Mathlib

open Filter Topology Set Metric Bornology

namespace Mo290596

abbrev Om : Set ℂ := {w : ℂ | 1 < ‖w‖}

/-- polynomial growth bound -/
lemma poly_bound (P : Polynomial ℂ) (n : ℕ) (hn : P.natDegree ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → ‖P.eval z‖ ≤ C * ‖z‖ ^ n := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖,
    Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro z hz
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [norm_mul, norm_pow]
  have : ‖z‖ ^ i ≤ ‖z‖ ^ n :=
    pow_le_pow_right₀ hz (by have := Finset.mem_range.mp hi; omega)
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

/-- Liouville with polynomial growth. -/
lemma liouville_poly : ∀ (n : ℕ) (G : ℂ → ℂ), Differentiable ℂ G →
    (∃ C M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → ‖G z‖ ≤ C * ‖z‖ ^ n) →
    ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z, G z = P.eval z := by
  intro n
  induction n with
  | zero =>
    rintro G hG ⟨C, M, hb⟩
    have hbdd : IsBounded (range G) := by
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0:ℂ) (max M 0)).exists_bound_of_continuousOn
        hG.continuous.continuousOn
      rw [isBounded_iff_forall_norm_le]
      refine ⟨max B C, ?_⟩
      rintro _ ⟨z, rfl⟩
      by_cases hz : M ≤ ‖z‖
      · have := hb z hz
        simp only [pow_zero, mul_one] at this
        exact this.trans (le_max_right _ _)
      · have : z ∈ closedBall (0:ℂ) (max M 0) := by
          simp only [mem_closedBall, dist_zero_right]
          exact (le_of_not_ge hz).trans (le_max_left _ _)
        exact (hB z this).trans (le_max_left _ _)
    refine ⟨Polynomial.C (G 0), by simp, fun z => ?_⟩
    simpa using hG.apply_eq_apply_of_bounded hbdd z 0
  | succ n ih =>
    rintro G hG ⟨C, M, hb⟩
    have hg : Differentiable ℂ (dslope G 0) := by
      have := (Complex.differentiableOn_dslope (s := univ) (c := (0:ℂ)) (f := G) univ_mem).mpr
        hG.differentiableOn
      exact differentiableOn_univ.mp this
    have hbd : ∀ z : ℂ, max M 1 ≤ ‖z‖ → ‖dslope G 0 z‖ ≤ (|C| + ‖G 0‖) * ‖z‖ ^ n := by
      intro z hz
      have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
      have hzM : M ≤ ‖z‖ := (le_max_left _ _).trans hz
      have hzpos : 0 < ‖z‖ := by linarith
      have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
      rw [dslope_of_ne _ hz0, slope_def_field]
      simp only [sub_zero, norm_div]
      rw [div_le_iff₀ hzpos]
      have h1 := hb z hzM
      have h2 : ‖G z - G 0‖ ≤ ‖G z‖ + ‖G 0‖ := norm_sub_le _ _
      have h3 : ‖G z‖ ≤ |C| * ‖z‖ ^ (n+1) :=
        h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      have h4 : ‖G 0‖ ≤ ‖G 0‖ * ‖z‖ ^ (n+1) :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz1)
      calc ‖G z - G 0‖ ≤ |C| * ‖z‖ ^ (n+1) + ‖G 0‖ * ‖z‖ ^ (n+1) := by linarith
        _ = (|C| + ‖G 0‖) * ‖z‖ ^ n * ‖z‖ := by ring
    obtain ⟨P, hP, hPe⟩ := ih (dslope G 0) hg ⟨|C| + ‖G 0‖, max M 1, hbd⟩
    refine ⟨Polynomial.C (G 0) + Polynomial.X * P, ?_, fun z => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans ?_
      rw [max_le_iff]
      refine ⟨by simp, ?_⟩
      refine (Polynomial.natDegree_mul_le).trans ?_
      simp only [Polynomial.natDegree_X]; omega
    · have h := sub_smul_dslope G 0 z
      simp only [sub_zero, smul_eq_mul] at h
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        ← hPe z]
      rw [h]; ring

section conf
variable {Ψ : ℂ → ℂ} {E : Set ℂ}

lemma isOpen_Om : IsOpen Om := isOpen_lt continuous_const continuous_norm

lemma nhds_le_map (hinj : InjOn Ψ Om) (hd : DifferentiableOn ℂ Ψ Om) {w : ℂ} (hw : w ∈ Om) :
    𝓝 (Ψ w) ≤ map Ψ (𝓝 w) := by
  have ha : AnalyticAt ℂ Ψ w := (hd.analyticOnNhd isOpen_Om) w hw
  rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h3 : ∀ᶠ z in 𝓝[≠] w, Ψ z = Ψ w ∧ z ∈ Om :=
      (h.and (isOpen_Om.mem_nhds hw)).filter_mono nhdsWithin_le_nhds
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ :=
      (h3.and (eventually_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] w, z ∈ ({w}ᶜ : Set ℂ))).exists
    exact hz3 (hinj hz2 hw hz1)
  · exact h

lemma isOpen_image (hinj : InjOn Ψ Om) (hd : DifferentiableOn ℂ Ψ Om) {s : Set ℂ}
    (hs : IsOpen s) (hsΩ : s ⊆ Om) : IsOpen (Ψ '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  exact nhds_le_map hinj hd (hsΩ hw) (image_mem_map (hs.mem_nhds hw))

lemma continuousAt_inv (hinj : InjOn Ψ Om) (hd : DifferentiableOn ℂ Ψ Om) {w : ℂ}
    (hw : w ∈ Om) : ContinuousAt (Function.invFunOn Ψ Om) (Ψ w) := by
  have hl := hinj.leftInvOn_invFunOn
  rw [ContinuousAt, hl hw, tendsto_def]
  intro O hO
  have h1 : O ∩ Om ∈ 𝓝 w := inter_mem hO (isOpen_Om.mem_nhds hw)
  have h2 : Ψ '' (O ∩ Om) ∈ 𝓝 (Ψ w) := nhds_le_map hinj hd hw (image_mem_map h1)
  refine mem_of_superset h2 ?_
  rintro _ ⟨v, ⟨hv1, hv2⟩, rfl⟩
  simp only [mem_preimage]
  rw [hl hv2]; exact hv1

lemma diffAt_comp_inv (hinj : InjOn Ψ Om) (hd : DifferentiableOn ℂ Ψ Om) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H Om) {w₀ : ℂ} (hw₀ : w₀ ∈ Om) :
    DifferentiableAt ℂ (fun z => H (Function.invFunOn Ψ Om z)) (Ψ w₀) := by
  have hΩ : IsOpen Om := isOpen_Om
  have hl := hinj.leftInvOn_invFunOn
  -- step 1: differentiable at Ψ w when deriv Ψ w ≠ 0
  have key : ∀ w ∈ Om, deriv Ψ w ≠ 0 →
      DifferentiableAt ℂ (fun z => H (Function.invFunOn Ψ Om z)) (Ψ w) := by
    intro w hw hne
    have hΨ : HasDerivAt Ψ (deriv Ψ w) (Function.invFunOn Ψ Om (Ψ w)) := by
      rw [hl hw]; exact (hd.differentiableAt (hΩ.mem_nhds hw)).hasDerivAt
    have hev : ∀ᶠ y in 𝓝 (Ψ w), Ψ (Function.invFunOn Ψ Om y) = y := by
      have : Ψ '' Om ∈ 𝓝 (Ψ w) := nhds_le_map hinj hd hw (image_mem_map (hΩ.mem_nhds hw))
      filter_upwards [this] with y hy
      obtain ⟨v, hv, rfl⟩ := hy
      rw [hl hv]
    have hΦd : HasDerivAt (Function.invFunOn Ψ Om) (deriv Ψ w)⁻¹ (Ψ w) :=
      HasDerivAt.of_local_left_inverse (continuousAt_inv hinj hd hw) hΨ hne hev
    have hHd : DifferentiableAt ℂ H (Function.invFunOn Ψ Om (Ψ w)) := by
      rw [hl hw]; exact hH.differentiableAt (hΩ.mem_nhds hw)
    exact DifferentiableAt.comp (Ψ w) hHd hΦd.differentiableAt
  -- step 2: continuity
  have hcont : ContinuousAt (fun z => H (Function.invFunOn Ψ Om z)) (Ψ w₀) := by
    have hHc : ContinuousAt H (Function.invFunOn Ψ Om (Ψ w₀)) := by
      rw [hl hw₀]; exact (hH.differentiableAt (hΩ.mem_nhds hw₀)).continuousAt
    exact ContinuousAt.comp hHc (continuousAt_inv hinj hd hw₀)
  -- step 3: isolated zeros of deriv Ψ
  have hΨa : AnalyticAt ℂ Ψ w₀ := (hd.analyticOnNhd hΩ) w₀ hw₀
  have hda : AnalyticAt ℂ (deriv Ψ) w₀ := hΨa.deriv
  have hiso : ∀ᶠ w in 𝓝[≠] w₀, deriv Ψ w ≠ 0 := by
    rcases hda.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and (hΩ.mem_nhds hw₀))
      have hconst : ∀ y ∈ ball w₀ ε, Ψ y = Ψ w₀ := fun y hy =>
        isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w₀ ε).isPreconnected
          (hd.mono (fun y hy => (hball y hy).2)) (fun y hy => (hball y hy).1) hy
          (mem_ball_self hε)
      have hy : w₀ + ((ε/2 : ℝ) : ℂ) ∈ ball w₀ ε := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have h1 := hinj (hball _ hy).2 hw₀ (hconst _ hy)
      have h0 : ((ε/2 : ℝ) : ℂ) = 0 := by simpa using h1
      have h2 : ε / 2 = 0 := by exact_mod_cast h0
      linarith
    · exact h
  -- step 4: transfer
  have hpunct : ∀ᶠ z in 𝓝[≠] (Ψ w₀),
      DifferentiableAt ℂ (fun z => H (Function.invFunOn Ψ Om z)) z := by
    rw [eventually_nhdsWithin_iff] at hiso ⊢
    have hN : {w | (w ∈ ({w₀}ᶜ : Set ℂ) → deriv Ψ w ≠ 0)} ∩ Om ∈ 𝓝 w₀ :=
      inter_mem hiso (hΩ.mem_nhds hw₀)
    have h2 := nhds_le_map hinj hd hw₀ (image_mem_map hN)
    filter_upwards [h2] with z hz hzne
    obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hz
    have hwne : w ∈ ({w₀}ᶜ : Set ℂ) := by
      intro hww
      rw [mem_singleton_iff] at hww
      exact hzne (by rw [hww]; rfl)
    exact key w hw2 (hw1 hwne)
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hpunct
    hcont).differentiableAt

lemma growth {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun w => Ψ w / w) (cobounded ℂ) (𝓝 (c : ℂ))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ w : ℂ, M ≤ ‖w‖ → c / 2 * ‖w‖ ≤ ‖Ψ w‖ ∧ ‖Ψ w‖ ≤ 2 * c * ‖w‖ := by
  have h1 : ∀ᶠ w in cobounded ℂ, ‖Ψ w / w - c‖ < c / 2 := by
    have := (Metric.tendsto_nhds.mp hlim) (c/2) (by positivity)
    simpa [dist_eq_norm] using this
  obtain ⟨M, -, hM⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp h1
  refine ⟨max M 1, le_max_right _ _, fun w hw => ?_⟩
  have hw1 : 1 ≤ ‖w‖ := (le_max_right _ _).trans hw
  have hwpos : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
  have h2 : ‖Ψ w / w - c‖ < c / 2 := hM ((le_max_left _ _).trans hw)
  have h3 : ‖Ψ w - c * w‖ < c / 2 * ‖w‖ := by
    have : Ψ w - c * w = (Ψ w / w - c) * w := by field_simp
    rw [this, norm_mul]
    exact mul_lt_mul_of_pos_right h2 hwpos
  have h4 : ‖(c:ℂ) * w‖ = c * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have h5 := norm_sub_norm_le (↑c * w) (Ψ w)
  have h6 := norm_sub_norm_le (Ψ w) (↑c * w)
  rw [norm_sub_rev] at h5
  have h7 := mul_pos hc hwpos
  constructor <;> linarith

lemma nbhd_of_E {c : ℝ} (hc : 0 < c) (hbij : BijOn Ψ Om Eᶜ) (hd : DifferentiableOn ℂ Ψ Om)
    (hlim : Tendsto (fun w => Ψ w / w) (cobounded ℂ) (𝓝 (c : ℂ))) {r : ℝ} (hr : 1 < r)
    {z₀ : ℂ} (hz₀ : z₀ ∈ E) :
    ∀ᶠ z in 𝓝 z₀, z ∈ E ∨ ∃ w : ℂ, 1 < ‖w‖ ∧ ‖w‖ < r ∧ Ψ w = z := by
  obtain ⟨M, hM1, hM⟩ := growth hc hlim
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = max M (2 * (‖z₀‖ + 1) / c + 1) := ⟨_, rfl⟩
  have hA : IsCompact {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ M₀} := by
    have : {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ M₀} = {w : ℂ | r ≤ ‖w‖} ∩ closedBall 0 M₀ := by
      ext w; simp [mem_closedBall, dist_zero_right]
    rw [this]
    exact (isCompact_closedBall 0 M₀).inter_left (isClosed_le continuous_const continuous_norm)
  have hAΩ : {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ M₀} ⊆ Om := fun w hw => lt_of_lt_of_le hr hw.1
  have hC : IsClosed (Ψ '' {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ M₀}) :=
    (hA.image_of_continuousOn (hd.continuousOn.mono hAΩ)).isClosed
  have hz₀C : z₀ ∉ Ψ '' {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ M₀} := by
    rintro ⟨w, hw, hwz⟩
    exact hbij.mapsTo (hAΩ hw) (by rw [hwz]; exact hz₀)
  have h1 : (Ψ '' {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ M₀})ᶜ ∈ 𝓝 z₀ := hC.isOpen_compl.mem_nhds hz₀C
  have h2 : ball z₀ 1 ∈ 𝓝 z₀ := ball_mem_nhds z₀ one_pos
  filter_upwards [h1, h2] with z hz1 hz2
  by_cases hzE : z ∈ E
  · exact Or.inl hzE
  · right
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn hzE
    refine ⟨w, hw, ?_, rfl⟩
    by_contra hwr
    push_neg at hwr
    by_cases hwM : ‖w‖ ≤ M₀
    · exact hz1 ⟨w, ⟨hwr, hwM⟩, rfl⟩
    · push_neg at hwM
      rw [hM₀] at hwM
      have hMw : M ≤ ‖w‖ := (le_max_left _ _).trans hwM.le
      have h3 := (hM w hMw).1
      have h4 : 2 * (‖z₀‖ + 1) / c + 1 < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hwM
      have h5 : ‖z₀‖ + 1 < c / 2 * ‖w‖ := by
        have : 2 * (‖z₀‖ + 1) / c < ‖w‖ := by linarith
        rw [div_lt_iff₀ hc] at this
        linarith
      have h6 : ‖Ψ w‖ < ‖z₀‖ + 1 := by
        have h7 := mem_ball.mp hz2
        rw [dist_eq_norm] at h7
        have h8 := norm_sub_norm_le (Ψ w) z₀
        linarith
      linarith

lemma preconnected_ext (M' : ℝ) (hM' : 0 < M') : IsPreconnected {z : ℂ | M' < ‖z‖} := by
  have : {z : ℂ | M' < ‖z‖} = Complex.exp '' {s : ℂ | Real.log M' < s.re} := by
    ext z
    constructor
    · intro hz
      have hz' : M' < ‖z‖ := hz
      have hz0 : z ≠ 0 := by
        intro h; rw [h, norm_zero] at hz'; linarith
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      simp only [mem_setOf_eq, Complex.log_re]
      exact Real.log_lt_log hM' hz'
    · rintro ⟨s, hs, rfl⟩
      simp only [mem_setOf_eq, Complex.norm_exp] at hs ⊢
      calc M' = Real.exp (Real.log M') := (Real.exp_log hM').symm
        _ < _ := Real.exp_lt_exp.mpr hs
  rw [this]
  exact (convex_halfSpace_re_gt (Real.log M')).isPreconnected.image _
    Complex.continuous_exp.continuousOn

lemma proper_infty {c : ℝ} (hc : 0 < c) (hbij : BijOn Ψ Om Eᶜ) (hd : DifferentiableOn ℂ Ψ Om)
    (hlim : Tendsto (fun w => Ψ w / w) (cobounded ℂ) (𝓝 (c : ℂ))) (hEc : IsCompact E)
    (M : ℝ) (hM : 1 < M) :
    ∃ M' : ℝ, ∀ z : ℂ, M' < ‖z‖ → ∃ w : ℂ, M < ‖w‖ ∧ Ψ w = z := by
  obtain ⟨B₁, hB₁⟩ := hEc.isBounded.exists_norm_le
  have hsphΩ : sphere (0:ℂ) M ⊆ Om := fun w hw => by
    simp only [mem_sphere, dist_zero_right] at hw
    simp only [mem_setOf_eq]; rw [hw]; exact hM
  obtain ⟨B₂, hB₂⟩ := (isCompact_sphere (0:ℂ) M).exists_bound_of_continuousOn
    (hd.continuousOn.mono hsphΩ)
  obtain ⟨M₁, hM₁1, hM₁⟩ := growth hc hlim
  obtain ⟨M', hM'def⟩ : ∃ M' : ℝ, M' = max (max B₁ B₂) 1 := ⟨_, rfl⟩
  have hM'1 : 1 ≤ M' := by rw [hM'def]; exact le_max_right _ _
  have hM'B₁ : B₁ ≤ M' := by rw [hM'def]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hM'B₂ : B₂ ≤ M' := by rw [hM'def]; exact (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨M', ?_⟩
  have hpre : IsPreconnected {z : ℂ | M' < ‖z‖} := preconnected_ext M' (by linarith)
  have hu : IsOpen (Ψ '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < M}) :=
    isOpen_image hbij.injOn hd
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)) (fun w hw => hw.1)
  have hv : IsOpen (Ψ '' {w : ℂ | M < ‖w‖}) :=
    isOpen_image hbij.injOn hd (isOpen_lt continuous_const continuous_norm)
      (fun w hw => hM.trans hw)
  have huv : Disjoint (Ψ '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < M}) (Ψ '' {w : ℂ | M < ‖w‖}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
    have hww : w' = w := hbij.injOn (hM.trans hw') hw.1 h
    rw [hww] at hw'
    exact lt_asymm hw.2 hw'
  have hsub : {z : ℂ | M' < ‖z‖} ⊆
      (Ψ '' {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < M}) ∪ (Ψ '' {w : ℂ | M < ‖w‖}) := by
    intro z hz
    have hz' : M' < ‖z‖ := hz
    have hzE : z ∈ Eᶜ := fun h => by
      have := hB₁ z h
      linarith
    obtain ⟨w, hw, rfl⟩ := hbij.surjOn hzE
    rcases lt_trichotomy ‖w‖ M with h | h | h
    · exact Or.inl ⟨w, ⟨hw, h⟩, rfl⟩
    · exfalso
      have := hB₂ w (by simp [h])
      linarith
    · exact Or.inr ⟨w, h, rfl⟩
  rcases hpre.subset_or_subset hu hv huv hsub with h | h
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max (max M₁ (M + 1)) (2 * M' / c + 1) := ⟨_, rfl⟩
    have ht1 : M₁ ≤ t := by rw [ht]; exact (le_max_left _ _).trans (le_max_left _ _)
    have ht2 : M + 1 ≤ t := by rw [ht]; exact (le_max_right _ _).trans (le_max_left _ _)
    have ht3 : 2 * M' / c + 1 ≤ t := by rw [ht]; exact le_max_right _ _
    have htpos : 0 ≤ t := by linarith
    have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg htpos]
    have hg := (hM₁ (t : ℂ) (by rw [hnt]; exact ht1)).1
    rw [hnt] at hg
    have h5 : M' < c / 2 * t := by
      have : 2 * M' / c < t := by linarith
      rw [div_lt_iff₀ hc] at this
      linarith
    have hz : Ψ (t : ℂ) ∈ {z : ℂ | M' < ‖z‖} := by
      simp only [mem_setOf_eq]; linarith
    obtain ⟨w, hw, hwe⟩ := h hz
    have htΩ : (t : ℂ) ∈ Om := by
      simp only [mem_setOf_eq]; rw [hnt]; linarith
    have hwt : w = (t : ℂ) := hbij.injOn hw.1 htΩ hwe
    have := hw.2
    rw [hwt, hnt] at this
    linarith
  · intro z hz
    obtain ⟨w, hw, hwe⟩ := h hz
    exact ⟨w, hw, hwe⟩

lemma dslope_tendsto {c : ℝ}
    (hlim : Tendsto (fun w => Ψ w / w) (cobounded ℂ) (𝓝 (c : ℂ))) (a : ℂ) :
    Tendsto (fun w => dslope Ψ a w) (cobounded ℂ) (𝓝 (c : ℂ)) := by
  have hinv : Tendsto (fun w : ℂ => w⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have h1 : Tendsto (fun w : ℂ => (Ψ w / w - Ψ a * w⁻¹) / (1 - a * w⁻¹)) (cobounded ℂ)
      (𝓝 (((c:ℂ) - Ψ a * 0) / (1 - a * 0))) := by
    apply Tendsto.div
    · exact hlim.sub (hinv.const_mul _)
    · exact tendsto_const_nhds.sub (hinv.const_mul _)
    · simp
  have h2 : ((c:ℂ) - Ψ a * 0) / (1 - a * 0) = c := by simp
  rw [h2] at h1
  refine h1.congr' ?_
  have hev : ∀ᶠ w in cobounded ℂ, ‖a‖ + 1 ≤ ‖w‖ :=
    (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mpr ⟨‖a‖ + 1, trivial, fun w hw => hw⟩
  filter_upwards [hev] with w hw
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith [norm_nonneg a]
  have hwa : w ≠ a := by
    intro h; rw [h] at hw; linarith
  rw [dslope_of_ne _ hwa, slope_def_field]
  have hwa' : w - a ≠ 0 := sub_ne_zero.mpr hwa
  have e1 : 1 - a * w⁻¹ = (w - a) / w := by field_simp
  have e2 : Ψ w / w - Ψ a * w⁻¹ = (Ψ w - Ψ a) / w := by field_simp
  rw [e1, e2]
  field_simp

end conf

end Mo290596

open Mo290596 in
theorem OMA.solution : type_of% @OMA.S_mo_290596_c2.main := by
  intro m hm E U hEinf hEc hUo hEU Ψ F R S hext hF r hr hR hS hS0 hrel
  obtain ⟨hbij, hd, c, hc, hlim⟩ := hext
  obtain ⟨p, q, hq0, hdeg, hRe⟩ := hR
  have hΩ : IsOpen Om := isOpen_Om
  have hinj : InjOn Ψ Om := hbij.injOn
  have hl := hinj.leftInvOn_invFunOn
  have hpn : p.natDegree ≤ m - 1 := (le_max_left _ _).trans hdeg
  have hqn : q.natDegree ≤ m - 1 := (le_max_right _ _).trans hdeg
  -- roots of q lie in the domain of Ψ
  have hroots : ∀ a ∈ q.roots, a ∈ Om := by
    intro a ha
    have h0 : q.eval a = 0 := (Polynomial.mem_roots hq0).mp ha
    by_contra hcon
    have hcon' : ‖a‖ ≤ 1 := not_lt.mp hcon
    exact (hRe a (lt_of_le_of_lt hcon' hr)).1 h0
  have hlc0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hcard : Multiset.card q.roots = q.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits q)
  have hqfac : ∀ w : ℂ, q.eval w = q.leadingCoeff * (q.roots.map (fun a => w - a)).prod := by
    intro w
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    conv_lhs => rw [← h]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℂ,
      Q = (q.roots.map (fun a => Polynomial.X - Polynomial.C (Ψ a))).prod := ⟨_, rfl⟩
  have hQdeg : Q.natDegree = q.natDegree := by
    rw [hQ]
    have h := Polynomial.natDegree_multiset_prod_X_sub_C_eq_card (q.roots.map Ψ)
    rw [Multiset.map_map] at h
    simp only [Function.comp_def, Multiset.card_map] at h
    rw [h, hcard]
  have hQeval : ∀ z : ℂ, Q.eval z = (q.roots.map (fun a => z - Ψ a)).prod := by
    intro z
    simp [hQ, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def]
  obtain ⟨D, hD⟩ : ∃ D : ℂ → ℂ, D = fun w => (q.roots.map (fun a => dslope Ψ a w)).prod :=
    ⟨_, rfl⟩
  have hQD : ∀ w : ℂ, q.leadingCoeff * Q.eval (Ψ w) = q.eval w * D w := by
    intro w
    rw [hQeval, hqfac, hD]
    simp only
    rw [mul_assoc, ← Multiset.prod_map_mul]
    congr 2
    apply Multiset.map_congr rfl
    intro a _
    have := sub_smul_dslope Ψ a w
    rw [smul_eq_mul] at this
    exact this.symm
  have hDd : DifferentiableOn ℂ D Om := by
    have : ∀ s : Multiset ℂ, (∀ a ∈ s, a ∈ Om) →
        DifferentiableOn ℂ (fun w => (s.map (fun a => dslope Ψ a w)).prod) Om := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact ((Complex.differentiableOn_dslope
          (hΩ.mem_nhds (hs a (Multiset.mem_cons_self a s)))).mpr hd).mul
          (ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)))
    rw [hD]
    exact this q.roots hroots
  have hDlim : Tendsto D (cobounded ℂ) (𝓝 ((q.roots.map (fun _ => (c:ℂ))).prod)) := by
    rw [hD]
    apply tendsto_multiset_prod
    intro a _
    exact dslope_tendsto hlim a
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ,
      H = fun w => p.eval w * D w / q.leadingCoeff + Q.eval (Ψ w) * S w⁻¹ := ⟨_, rfl⟩
  have hHd : DifferentiableOn ℂ H Om := by
    have h1 : DifferentiableOn ℂ (fun w => p.eval w * D w / q.leadingCoeff) Om :=
      ((p.differentiable.differentiableOn).mul hDd).div_const _
    have h2 : DifferentiableOn ℂ (fun w => Q.eval (Ψ w)) Om :=
      fun w hw => (Q.differentiable (Ψ w)).comp_differentiableWithinAt w (hd w hw)
    have h3 : DifferentiableOn ℂ (fun w => S w⁻¹) Om := by
      intro w hw
      have hw' : 1 < ‖w‖ := hw
      have hw0 : w ≠ 0 := by
        intro h; rw [h, norm_zero] at hw'; linarith
      have hmem : w⁻¹ ∈ {t : ℂ | ‖t‖ < 1} := by
        show ‖w⁻¹‖ < 1
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hw'
      have hSo : IsOpen {t : ℂ | ‖t‖ < 1} := isOpen_lt continuous_norm continuous_const
      have hSd : DifferentiableAt ℂ S w⁻¹ := hS.differentiableAt (hSo.mem_nhds hmem)
      exact (hSd.comp w (hasDerivAt_inv hw0).differentiableAt).differentiableWithinAt
    rw [hH]
    exact h1.add (h2.mul h3)
  -- key identity on the collar
  have hcollar : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < r → H w = Q.eval (Ψ w) * F (Ψ w) := by
    intro w hw1 hw2
    have hq := (hRe w hw2).1
    have hRw := (hRe w hw2).2
    have hFw := (hrel w hw1 hw2).2
    have hQv : Q.eval (Ψ w) = q.eval w * D w / q.leadingCoeff := by
      rw [eq_div_iff hlc0, mul_comm]; exact hQD w
    rw [hFw, hRw, hH]
    simp only
    rw [mul_add]
    congr 1
    rw [hQv]
    field_simp
  classical
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ,
      G = fun z => if z ∈ E then Q.eval z * F z else H (Function.invFunOn Ψ Om z) := ⟨_, rfl⟩
  have hGcollar : ∀ z : ℂ, (z ∈ E ∨ ∃ w : ℂ, 1 < ‖w‖ ∧ ‖w‖ < r ∧ Ψ w = z) →
      G z = Q.eval z * F z := by
    intro z hz
    by_cases hzE : z ∈ E
    · rw [hG]; simp only [if_pos hzE]
    · rcases hz with hz | ⟨w, hw1, hw2, rfl⟩
      · exact absurd hz hzE
      · rw [hG]; simp only [if_neg hzE]
        rw [hl hw1]
        exact hcollar w hw1 hw2
  have hGE : ∀ z₀ ∈ E, DifferentiableAt ℂ G z₀ := by
    intro z₀ hz₀
    have hev := nbhd_of_E hc hbij hd hlim hr hz₀
    have hev2 : G =ᶠ[𝓝 z₀] fun z => Q.eval z * F z := by
      filter_upwards [hev] with z hz
      exact hGcollar z hz
    have hd2 : DifferentiableAt ℂ (fun z => Q.eval z * F z) z₀ :=
      (Q.differentiable z₀).mul (hF.differentiableAt (hUo.mem_nhds (hEU hz₀)))
    exact hev2.differentiableAt_iff.mpr hd2
  have hGEc : ∀ z₀, z₀ ∉ E → DifferentiableAt ℂ G z₀ := by
    intro z₀ hz₀
    obtain ⟨w₀, hw₀, rfl⟩ := hbij.surjOn hz₀
    have hev2 : G =ᶠ[𝓝 (Ψ w₀)] fun z => H (Function.invFunOn Ψ Om z) := by
      filter_upwards [hEc.isClosed.isOpen_compl.mem_nhds hz₀] with z hz
      have hz' : z ∉ E := hz
      rw [hG]; simp only [if_neg hz']
    exact hev2.differentiableAt_iff.mpr (diffAt_comp_inv hinj hd hHd hw₀)
  have hGdiff : Differentiable ℂ G := fun z => by
    by_cases hz : z ∈ E
    · exact hGE z hz
    · exact hGEc z hz
  have hGgrow : ∃ C M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → ‖G z‖ ≤ C * ‖z‖ ^ (m - 1) := by
    obtain ⟨M₁, hM₁1, hM₁⟩ := growth hc hlim
    obtain ⟨Cp, hCp0, hCp⟩ := poly_bound p (m - 1) hpn
    obtain ⟨CQ, hCQ0, hCQ⟩ := poly_bound Q (m - 1) (hQdeg ▸ hqn)
    obtain ⟨CD, MD, hCD⟩ : ∃ CD MD : ℝ, ∀ w : ℂ, MD ≤ ‖w‖ → ‖D w‖ ≤ CD := by
      have h1 : ∀ᶠ w in cobounded ℂ,
          ‖D w‖ < ‖(q.roots.map (fun _ => (c:ℂ))).prod‖ + 1 :=
        (hDlim.norm).eventually (gt_mem_nhds (lt_add_one _))
      obtain ⟨MD, -, hMD⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.mp h1
      exact ⟨_, MD, fun w hw => (hMD hw).le⟩
    obtain ⟨CS, hCS⟩ := (isCompact_closedBall (0:ℂ) (1/2)).exists_bound_of_continuousOn
      (hS.continuousOn.mono (fun t ht => by
        rw [mem_closedBall, dist_zero_right] at ht
        show ‖t‖ < 1
        linarith))
    obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max (max M₁ MD) 2 := ⟨_, rfl⟩
    have hMM₁ : M₁ ≤ M := by rw [hMdef]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hMMD : MD ≤ M := by rw [hMdef]; exact (le_max_right _ _).trans (le_max_left _ _)
    have hM2 : 2 ≤ M := by rw [hMdef]; exact le_max_right _ _
    obtain ⟨M', hM'⟩ := proper_infty hc hbij hd hlim hEc M (by linarith)
    refine ⟨Cp * (2 / c) ^ (m - 1) * |CD| / ‖q.leadingCoeff‖ + CQ * |CS|, max M' 0 + 1, ?_⟩
    intro z hz
    have hzM' : M' < ‖z‖ := by have := le_max_left M' 0; linarith
    obtain ⟨w, hw, rfl⟩ := hM' z hzM'
    have hw2 : 2 ≤ ‖w‖ := by linarith
    have hw1 : 1 ≤ ‖w‖ := by linarith
    have hwΩ : w ∈ Om := by show 1 < ‖w‖; linarith
    have hzE : Ψ w ∉ E := hbij.mapsTo hwΩ
    have hGz : G (Ψ w) = H w := by
      rw [hG]; simp only [if_neg hzE]
      rw [hl hwΩ]
    rw [hGz]
    obtain ⟨hlow, hup⟩ := hM₁ w (by linarith)
    have hz1 : 1 ≤ ‖Ψ w‖ := by have := le_max_right M' 0; linarith
    have e1 : ‖p.eval w‖ ≤ Cp * (2 / c) ^ (m - 1) * ‖Ψ w‖ ^ (m - 1) := by
      have h1 := hCp w hw1
      have h2 : ‖w‖ ≤ 2 / c * ‖Ψ w‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      have h3 : ‖w‖ ^ (m - 1) ≤ (2 / c * ‖Ψ w‖) ^ (m - 1) :=
        pow_le_pow_left₀ (norm_nonneg _) h2 _
      rw [mul_pow] at h3
      calc ‖p.eval w‖ ≤ Cp * ‖w‖ ^ (m - 1) := h1
        _ ≤ Cp * ((2 / c) ^ (m - 1) * ‖Ψ w‖ ^ (m - 1)) := mul_le_mul_of_nonneg_left h3 hCp0
        _ = _ := by ring
    have e2 : ‖D w‖ ≤ |CD| := (hCD w (by linarith)).trans (le_abs_self _)
    have e3 : ‖Q.eval (Ψ w)‖ ≤ CQ * ‖Ψ w‖ ^ (m - 1) := hCQ _ hz1
    have e4 : ‖S w⁻¹‖ ≤ |CS| := by
      refine (hCS w⁻¹ ?_).trans (le_abs_self _)
      rw [mem_closedBall, dist_zero_right, norm_inv]
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num
      exact hw2
    have hlcpos : 0 < ‖q.leadingCoeff‖ := norm_pos_iff.mpr hlc0
    have t1 : ‖p.eval w‖ * ‖D w‖ ≤ (Cp * (2 / c) ^ (m - 1) * ‖Ψ w‖ ^ (m - 1)) * |CD| :=
      mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
    have t2 : ‖Q.eval (Ψ w)‖ * ‖S w⁻¹‖ ≤ (CQ * ‖Ψ w‖ ^ (m - 1)) * |CS| :=
      mul_le_mul e3 e4 (norm_nonneg _) (by positivity)
    have t3 := div_le_div_of_nonneg_right t1 hlcpos.le
    rw [hH]
    simp only
    calc ‖p.eval w * D w / q.leadingCoeff + Q.eval (Ψ w) * S w⁻¹‖
        ≤ ‖p.eval w * D w / q.leadingCoeff‖ + ‖Q.eval (Ψ w) * S w⁻¹‖ := norm_add_le _ _
      _ = ‖p.eval w‖ * ‖D w‖ / ‖q.leadingCoeff‖ + ‖Q.eval (Ψ w)‖ * ‖S w⁻¹‖ := by
          rw [norm_div, norm_mul, norm_mul]
      _ ≤ (Cp * (2 / c) ^ (m - 1) * ‖Ψ w‖ ^ (m - 1)) * |CD| / ‖q.leadingCoeff‖
            + (CQ * ‖Ψ w‖ ^ (m - 1)) * |CS| := add_le_add t3 t2
      _ = _ := by ring
  obtain ⟨P, hPdeg, hPe⟩ := liouville_poly (m - 1) G hGdiff hGgrow
  have hQE : ∀ z ∈ E, Q.eval z ≠ 0 := by
    intro z hz
    rw [hQeval]
    intro h0
    rw [Multiset.prod_eq_zero_iff] at h0
    obtain ⟨a, ha, h⟩ := Multiset.mem_map.mp h0
    have hza : Ψ a = z := by rw [sub_eq_zero] at h; exact h.symm
    exact hbij.mapsTo (hroots a ha) (by rw [hza]; exact hz)
  refine ⟨U ∩ interior {z | z ∈ E ∨ ∃ w : ℂ, 1 < ‖w‖ ∧ ‖w‖ < r ∧ Ψ w = z} ∩
    {z | Q.eval z ≠ 0}, ?_, ?_, ?_, ?_⟩
  · exact (hUo.inter isOpen_interior).inter
      (isOpen_ne_fun Q.continuous continuous_const)
  · intro z hz
    refine ⟨⟨hEU hz, ?_⟩, hQE z hz⟩
    rw [mem_interior_iff_mem_nhds]
    exact nbhd_of_E hc hbij hd hlim hr hz
  · intro z hz; exact hz.1.1
  · refine ⟨P, Q, ?_, ?_, ?_⟩
    · intro h0
      obtain ⟨z, hz⟩ := hEinf.nonempty
      exact hQE z hz (by rw [h0]; simp)
    · rw [hQdeg]; exact max_le hPdeg hqn
    · intro z hz
      obtain ⟨⟨hzU, hzW⟩, hzQ⟩ := hz
      refine ⟨hzQ, ?_⟩
      have hzW' : z ∈ {z | z ∈ E ∨ ∃ w : ℂ, 1 < ‖w‖ ∧ ‖w‖ < r ∧ Ψ w = z} :=
        interior_subset hzW
      have hGz := hGcollar z hzW'
      rw [eq_div_iff hzQ, ← hPe z, hGz, mul_comm]
