import OMAStatements.S_mo_133715_c2
import Mathlib

namespace MO133715
open Set Filter Topology OMA.S_mo_133715_c2

section gen
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma peak_sub_strong (Ω : Set E) : peak Ω ⊆ strongBoundary Ω := by
  rintro x ⟨hx, f, hf, h1, h2⟩
  refine ⟨hx, fun U _ hxU => ⟨f, hf, h1, fun y hy => ?_, fun y hy hyU => h2 y hy ?_⟩⟩
  · by_cases h : y = x
    · rw [h, h1]; simp
    · exact (h2 y hy h).le
  · rintro rfl; exact hyU hxU

lemma peak_sub_shilov (Ω : Set E) : peak Ω ⊆ shilov Ω := by
  rintro x ⟨hx, f, hf, h1, h2⟩ F ⟨_, hF, h⟩
  obtain ⟨w, hw, hle⟩ := h f hf x hx
  by_cases hwx : w = x
  · exact hwx ▸ hw
  · have := h2 w (hF hw) hwx
    rw [h1, norm_one] at hle; linarith

lemma shilov_closed (Ω : Set E) : IsClosed (shilov Ω) := isClosed_sInter fun _ h => h.1

end gen

/-! the convex class -/
lemma frontier_sub_peak {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {Ω : Set E} (hne : Ω.Nonempty) (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) (hs : StrictConvex ℝ (closure Ω)) : frontier Ω ⊆ peak Ω := by
  intro p hp
  have hpc : p ∈ closure Ω := frontier_subset_closure hp
  have hpn : p ∉ Ω := fun h => by rw [ho.frontier_eq] at hp; exact hp.2 h
  obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) hc ho hpn
  have hle : ∀ q ∈ closure Ω, (l q).re ≤ (l p).re := by
    intro q hq
    have hcl : IsClosed {q | (l q).re ≤ (l p).re} :=
      isClosed_le (Complex.continuous_re.comp l.continuous) continuous_const
    exact closure_minimal (fun a ha => (hl a ha).le) hcl hq
  have hint : interior (closure Ω) = Ω := by
    rw [hc.interior_closure_eq_interior_of_nonempty_interior (by rwa [ho.interior_eq]), ho.interior_eq]
  have hlt : ∀ q ∈ closure Ω, q ≠ p → (l q).re < (l p).re := by
    intro q hq hqp
    refine lt_of_le_of_ne (hle q hq) fun heq => ?_
    have hm := hs hq hpc hqp (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    rw [hint] at hm
    have h3 := hl _ hm
    have e : ∀ (r : ℝ) (x : E), l (r • x) = (r : ℂ) * l x := by
      intro r x
      rw [← Complex.real_smul]; exact (l.restrictScalars ℝ).map_smul r x
    rw [map_add, e, e] at h3
    simp only [RCLike.re_to_complex, Complex.add_re, Complex.re_ofReal_mul] at h3
    linarith
  refine ⟨hpc, fun q => Complex.exp (l q - l p), ⟨?_, ?_⟩, by simp, ?_⟩
  · exact (Complex.continuous_exp.comp (l.continuous.sub continuous_const)).continuousOn
  · exact (Complex.differentiable_exp.comp (l.differentiable.sub_const _)).differentiableOn
  · intro q hq hqp
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.sub_re]
    linarith [hlt q hq hqp]

lemma strong_sub_frontier {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [Nontrivial E]
    {Ω : Set E} (ho : IsOpen Ω)
    (hc : Convex ℝ Ω) : strongBoundary Ω ⊆ frontier Ω := by
  rintro p ⟨hp, h⟩
  rw [ho.frontier_eq]
  refine ⟨hp, fun hpΩ => ?_⟩
  obtain ⟨q, hq, hqp⟩ : ∃ q ∈ Ω, q ≠ p := by
    have := (infinite_of_mem_nhds p (ho.mem_nhds hpΩ))
    obtain ⟨q, hq⟩ := (this.sdiff (finite_singleton p)).nonempty
    exact ⟨q, hq.1, hq.2⟩
  obtain ⟨f, hf, h1, h2, h3⟩ := h {q}ᶜ isOpen_compl_singleton (by simpa using hqp.symm)
  have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc.isPreconnected ho hf.2 hpΩ
    (fun y hy => by simpa [h1] using h2 y (subset_closure hy)) hq
  have h4 := h3 q (subset_closure hq) (by simp)
  rw [this] at h4
  simp [h1] at h4

lemma frontier_boundary {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    {Ω : Set E} (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) : IsBoundary Ω (frontier Ω) := by
  refine ⟨isClosed_frontier, frontier_subset_closure, fun f hf z hz => ?_⟩
  obtain ⟨w, hw, hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hne ⟨hf.2, hf.1⟩
  exact ⟨w, hw, hm hz⟩

/-! the Hartogs domain -/
lemma hartogs_open (R : ℝ) : IsOpen (hartogs R) := by
  have h1 : IsOpen {p : ℂ × ℂ | ‖p.2‖ ^ 2 + ‖(1 - p.2) * p.1‖ ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : ℂ × ℂ | ‖p.1‖ < R} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

lemma mem_of_scale {R : ℝ} {z w : ℂ} (h : (z, w) ∈ hartogs R) {t : ℂ} (ht : ‖t‖ ≤ 1) :
    (t * z, w) ∈ hartogs R := by
  obtain ⟨h1, h2⟩ := h
  simp only [norm_mul] at h1 h2
  have h0 := norm_nonneg z
  have a : ‖t‖ * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left h0 ht
  have b : ‖1 - w‖ * (‖t‖ * ‖z‖) ≤ ‖1 - w‖ * ‖z‖ := mul_le_mul_of_nonneg_left a (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · simp only [norm_mul]
    have := pow_le_pow_left₀ (by positivity) b 2
    linarith
  · simp only [norm_mul]; linarith

lemma hartogs_conn {R : ℝ} (hR : 0 < R) : IsConnected (hartogs R) := by
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ hartogs R := by simp [hartogs, hR]
  refine ⟨⟨_, h0⟩, isPreconnected_of_forall ((0 : ℂ), (0 : ℂ)) ?_⟩
  rintro ⟨z, w⟩ hp
  have hI : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
  refine ⟨(fun t : ℝ => ((t : ℂ) * z, w)) '' Icc 0 1 ∪ (fun t : ℝ => ((0 : ℂ), (t : ℂ) * w)) '' Icc 0 1,
    ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact mem_of_scale hp (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2)
    · have h1 : ‖w‖ ^ 2 < 1 := by have := hp.1; simp only at this; nlinarith [sq_nonneg ‖(1 - w) * z‖]
      refine ⟨?_, by simpa using hR⟩
      simp only [norm_mul, mul_zero, norm_zero, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have : (t * ‖w‖) ≤ ‖w‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      have := pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg w)) this 2
      simpa using lt_of_le_of_lt this h1
  · exact Or.inr ⟨0, by simp, by simp⟩
  · exact Or.inl ⟨1, by simp, by simp⟩
  · refine IsPreconnected.union ((0 : ℂ), w) ⟨0, by simp, by simp⟩ ⟨1, by simp, by simp⟩ ?_ ?_
    · exact hI.image _ (by fun_prop)
    · exact hI.image _ (by fun_prop)

lemma hartogs_bdd (R : ℝ) : Bornology.IsBounded (hartogs R) := by
  refine (Metric.isBounded_ball (x := ((0 : ℂ), (0 : ℂ))) (r := max R 1)).subset ?_
  rintro ⟨z, w⟩ ⟨h1, h2⟩
  simp only at h1 h2
  have h3 : ‖w‖ < 1 := by nlinarith [sq_nonneg ‖(1 - w) * z‖, norm_nonneg w]
  rw [show ((0 : ℂ), (0 : ℂ)) = 0 from rfl, mem_ball_zero_iff, Prod.norm_def]
  exact max_lt (lt_max_of_lt_left h2) (lt_max_of_lt_right h3)

lemma closure_le {R : ℝ} {q : ℂ × ℂ} (hq : q ∈ closure (hartogs R)) :
    ‖q.2‖ ^ 2 + ‖(1 - q.2) * q.1‖ ^ 2 ≤ 1 := by
  have hcl : IsClosed {q : ℂ × ℂ | ‖q.2‖ ^ 2 + ‖(1 - q.2) * q.1‖ ^ 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact closure_minimal (fun a ha => ha.1.le) hcl hq

lemma re_id (a b : ℂ) : 2 * (starRingEnd ℂ a * b).re = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖b - a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]; ring

/-- sphere points with `w ≠ 1`, `z ≠ 0` are peak points -/
lemma peak_pt {R : ℝ} {z w : ℂ} (hz : 0 < ‖z‖) (hzR : ‖z‖ < R) (hw : w ≠ 1)
    (h : ‖w‖ ^ 2 + ‖(1 - w) * z‖ ^ 2 = 1) : (z, w) ∈ peak (hartogs R) := by
  have hw' : (0 : ℝ) < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.symm)
  refine ⟨?_, fun q => Complex.exp (starRingEnd ℂ w * q.2 + starRingEnd ℂ ((1 - w) * z) * ((1 - q.2) * q.1) - 1),
    ⟨?_, ?_⟩, ?_, ?_⟩
  · have hmem : ∀ n : ℕ, ((1 - 1 / ((n : ℂ) + 1)) * z, w) ∈ hartogs R := by
      intro n
      have hn : ‖(1 - 1 / ((n : ℂ) + 1))‖ < 1 := by
        have : (1 - 1 / ((n : ℂ) + 1)) = ((1 - 1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
        have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      set t := (1 - 1 / ((n : ℂ) + 1))
      have a : ‖t‖ * ‖z‖ < ‖z‖ := mul_lt_of_lt_one_left hz hn
      have b : ‖1 - w‖ * (‖t‖ * ‖z‖) < ‖1 - w‖ * ‖z‖ := mul_lt_mul_of_pos_left a hw'
      refine ⟨?_, ?_⟩
      · simp only [norm_mul] at h ⊢
        have := pow_lt_pow_left₀ b (by positivity) two_ne_zero
        linarith
      · simp only [norm_mul]; linarith
    refine mem_closure_of_tendsto (f := fun n : ℕ => ((1 - 1 / ((n : ℂ) + 1)) * z, w)) (b := atTop) ?_
      (Eventually.of_forall hmem)
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℂ) + 1)) * z) atTop (𝓝 z) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_sub 1 |>.mul_const z
      simpa using this
    exact h1.prodMk_nhds tendsto_const_nhds
  · exact Continuous.continuousOn (by fun_prop)
  · exact Differentiable.differentiableOn (by fun_prop)
  · have : starRingEnd ℂ w * w + starRingEnd ℂ ((1 - w) * z) * ((1 - w) * z) = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      exact_mod_cast h
    simp only [this, sub_self, Complex.exp_zero]
  · rintro ⟨z', w'⟩ hq hne
    have hq1 := closure_le hq
    simp only at hq1 ⊢
    rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.sub_re, Complex.add_re, Complex.one_re]
    have e1 := re_id w w'
    have e2 := re_id ((1 - w) * z) ((1 - w') * z')
    by_contra hcon
    have s1 : ‖w' - w‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖w' - w‖, sq_nonneg ‖(1 - w') * z' - (1 - w) * z‖]
    have s2 : ‖(1 - w') * z' - (1 - w) * z‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖w' - w‖, sq_nonneg ‖(1 - w') * z' - (1 - w) * z‖]
    have t1 : w' = w := by simpa [sub_eq_zero] using s1
    subst t1
    have t2 : (1 - w') * z' = (1 - w') * z := by simpa [sub_eq_zero] using s2
    have t3 := mul_left_cancel₀ (sub_ne_zero.2 hw.symm) t2
    exact hne (by rw [t3])

lemma limit_pt {R : ℝ} {z : ℂ} (hz : 0 < ‖z‖) (hzR : ‖z‖ < R) : (z, (1 : ℂ)) ∈ shilov (hartogs R) := by
  let s : ℕ → ℂ := fun n => ⟨(1 + ‖z‖ ^ 2) / 2, n⟩
  have hs0 : ∀ n, s n ≠ 0 := fun n h => by
    have := congrArg Complex.re h
    simp only [s, Complex.zero_re] at this
    nlinarith [sq_nonneg ‖z‖]
  have hp : ∀ n, (z, 1 - (s n)⁻¹) ∈ peak (hartogs R) := by
    intro n
    refine peak_pt hz hzR ?_ ?_
    · intro h; exact inv_ne_zero (hs0 n) (by simpa using h)
    · have hn : Complex.normSq (s n) ≠ 0 := by simpa [Complex.normSq_eq_zero] using hs0 n
      have e : 2 * (s n).re = 1 + ‖z‖ ^ 2 := by simp only [s]; ring
      rw [sub_sub_cancel, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (1 - (s n)⁻¹), Complex.normSq_sub,
        ← Complex.normSq_eq_norm_sq ((s n)⁻¹)]
      simp only [Complex.normSq_inv, map_one, map_inv₀, one_mul]
      have e2 : ((starRingEnd ℂ (s n))⁻¹).re = (s n).re / Complex.normSq (s n) := by
        rw [Complex.inv_re, Complex.conj_re, Complex.normSq_conj]
      rw [e2]
      field_simp
      linarith
  refine (shilov_closed (hartogs R)).mem_of_tendsto (b := atTop) (f := fun n : ℕ => (z, 1 - (s n)⁻¹)) ?_
    (Eventually.of_forall fun n => peak_sub_shilov _ (hp n))
  have : Tendsto (fun n => (s n)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) (g := fun n : ℕ => ((n : ℝ))⁻¹) ?_
      tendsto_inv_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_inv]
    refine inv_anti₀ (by exact_mod_cast hn) ?_
    have := Complex.abs_im_le_norm (s n)
    simpa [s] using this
  simpa using (tendsto_const_nhds (x := z)).prodMk_nhds (this.const_sub 1)

lemma not_strong {R : ℝ} {z : ℂ} (hzR : ‖z‖ < R) : (z, (1 : ℂ)) ∉ strongBoundary (hartogs R) := by
  rintro ⟨hz, h⟩
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg z) hzR
  -- another point of the disc
  obtain ⟨z', hz', hne⟩ : ∃ z' ∈ Metric.ball (0 : ℂ) R, z' ≠ z := by
    have := infinite_of_mem_nhds z (Metric.isOpen_ball.mem_nhds (show z ∈ Metric.ball (0 : ℂ) R by simpa using hzR))
    obtain ⟨q, hq⟩ := (this.sdiff (finite_singleton z)).nonempty
    exact ⟨q, hq.1, hq.2⟩
  obtain ⟨f, hf, h1, h2, h3⟩ := h {(z', 1)}ᶜ isOpen_compl_singleton (by simpa using hne.symm)
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1 + R ^ 2)
  have hd0 : ∀ n, 0 < d n := fun n => by positivity
  have hd : Tendsto d atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine squeeze_zero (fun n => (hd0 n).le) (fun n => ?_) h
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg R])
  have hin : ∀ n, ∀ x ∈ Metric.ball (0 : ℂ) R, (x, (1 : ℂ) - d n) ∈ hartogs R := by
    intro n x hx
    have hx : ‖x‖ < R := by simpa using hx
    refine ⟨?_, hx⟩
    have e : (1 : ℂ) - d n = ((1 - d n : ℝ) : ℂ) := by push_cast; ring
    have hd1 : d n * (1 + R ^ 2) ≤ 1 := by
      simp only [d]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 n).le]
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx.le 2
    have := hd0 n
    have k1 : d n * (d n * (1 + ‖x‖ ^ 2)) ≤ d n * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith) this.le
    nlinarith
  have hcl : ∀ x ∈ Metric.ball (0 : ℂ) R, (x, (1 : ℂ)) ∈ closure (hartogs R) := by
    intro x hx
    refine mem_closure_of_tendsto (f := fun n : ℕ => (x, (1 : ℂ) - d n)) (b := atTop) ?_
      (Eventually.of_forall fun n => hin n x hx)
    have : Tendsto (fun n => (1 : ℂ) - (d n : ℂ)) atTop (𝓝 (1 - ((0 : ℝ) : ℂ))) :=
      ((Complex.continuous_ofReal.tendsto 0).comp hd).const_sub 1
    simpa using (tendsto_const_nhds (x := x)).prodMk_nhds this
  have huc : UniformContinuousOn f (closure (hartogs R)) :=
    ((hartogs_bdd R).isCompact_closure).uniformContinuousOn_of_continuous hf.1
  have hlim : TendstoUniformlyOn (fun (n : ℕ) (x : ℂ) => f (x, (1 : ℂ) - d n)) (fun x => f (x, 1)) atTop
      (Metric.ball (0 : ℂ) R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
    filter_upwards [hd.eventually (gt_mem_nhds hδ)] with n hn x hx
    refine H _ (hcl x hx) _ (subset_closure (hin n x hx)) ?_
    rw [Prod.dist_eq, dist_self, dist_eq_norm, sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg (hd0 n).le]
    exact max_lt hδ hn
  have hdiff : DifferentiableOn ℂ (fun x => f (x, 1)) (Metric.ball (0 : ℂ) R) := by
    refine hlim.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n => ?_) Metric.isOpen_ball
    exact hf.2.comp (Differentiable.differentiableOn (by fun_prop)) (fun x hx => hin n x hx)
  have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) R).isPreconnected Metric.isOpen_ball
    hdiff (show z ∈ Metric.ball (0 : ℂ) R by simpa using hzR)
    (fun y hy => by simpa [h1] using h2 _ (hcl y hy)) hz'
  have h4 := h3 _ (hcl z' hz') (by simp)
  simp only [Function.const_apply] at this
  rw [this, h1] at h4
  simp at h4

end MO133715

open OMA.S_mo_133715_c2 MO133715 in
theorem OMA.solution : type_of% @OMA.S_mo_133715_c2.main := by
  refine ⟨fun R hR => ⟨hartogs_open R, hartogs_conn hR, hartogs_bdd R, fun z h0 hz =>
    ⟨limit_pt h0 hz, not_strong hz, fun h => not_strong hz (peak_sub_strong _ h)⟩⟩, ?_⟩
  intro n hn Ω hne ho hb hc hs
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have a := frontier_sub_peak hne ho hc hs
  have b := strong_sub_frontier ho hc
  have c := peak_sub_strong Ω
  refine ⟨(c.trans b).antisymm a, b.antisymm (a.trans c), ?_⟩
  exact Set.Subset.antisymm (Set.sInter_subset_of_mem (frontier_boundary hne hb)) (a.trans (peak_sub_shilov Ω))
