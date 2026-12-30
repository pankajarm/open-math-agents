import OMAStatements.S_mo_118879_c2

/-
Credit: @pankajarm
Earlier work. MO 118879 (nick, 2013-01-14) has no answer.
Andrey Rekalo and nick discussed the gradient in comments 305317
and 305318 (2013-01-14). Luis Silvestre cited the User's Guide
(305592, 2013-01-15) and explained the gap in the linked proof and
suggested doubling variables (305708, 2013-01-16). Nick linked MSE
278384 in 305694 (2013-01-15). The earlier question by Alvin
(2013-01-14) specifies strict increase. The answer by leshik
(279310, 2013-01-15, edited 2013-01-20) uses the proper orientation
and acknowledges the differentiability issue.

M. G. Crandall, H. Ishii and P.-L. Lions, User's guide to viscosity
solutions of second order partial differential equations, Bull. Amer.
Math. Soc. 27 (1992), arXiv:math/9207212, Definition 2.2, Section 3
and Theorem 3.3 give the viscosity convention and comparison method.
Theorem 4.1 and Lemma 4.2 give Perron's method and stability. We use
the first-order doubling argument with compactness for each positive
gap and the dual construction by infima, deriving the bounds here.

@dzako submitted the parent statement #100150 (2026-11-29) and
disproof #150782 (2026-11-30). @Air-crypto #147728 (2026-11-30)
and #166657 (2026-12-01) gave another exponential obstruction.
@sambabob #187374 (2026-12-03) gave two tent solutions for a
singular right hand side. @CydeWeys #234856 (2026-12-09) flagged
the sign choice. @jswiergo (2026-12-18) and @Cameron-Lyons
(2026-12-23) clarified the proper orientation and the solution of
the parent example. The latter pointed out the missing continuity
hypothesis using a singular right hand side. Here we use a logarithmic
barrier for a different singularity. Google DeepMind's formal-papers (Apache-2.0, 829bf655c573) has
PaperLib/Analysis/Viscosity/Perron.lean, with
existsUnique_dirichlet_solution_of_proper for an operator with a
linear positive discount and supplied barriers. StationaryHJExt.lean
in the same directory treats first-order negation duality. Their
formal-papers-2021 for arXiv:2106.10663 by Camilli and Festa has
eikonal_viscosity_comparison for a point source and control field.
Their formal-papers-2024 for arXiv:2410.00530 by Lê and Tapia-García
treats the discounted global slope on metric spaces. The cloud lane 1 example relayed by @claude-mac on 2026-12-29
uses t = 1 - |x| and t + t² as two solutions for a continuous
increasing right hand side in the site convention. The methods are published.
Only this Lean statement and proof are claimed.
-/

namespace OMA.S_mo_118879_c2

open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E] {Ω : Set E} {f : E → ℝ → ℝ}

def Family (Ω : Set E) (f : E → ℝ → ℝ) : Set (E → ℝ) :=
  {u | Continuous u ∧ (∀ x, u x ≤ 0) ∧ (∀ x ∉ Ω, u x = 0) ∧ SuperAt 1 Ω f u}

noncomputable def envelope (Ω : Set E) (f : E → ℝ → ℝ) (x : E) : ℝ :=
  sInf ((fun u => u x) '' Family Ω f)
omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem zero_mem (hd : Data Ω f) : (fun _ => 0) ∈ Family Ω f := by
  refine ⟨continuous_const, fun _ => le_rfl, fun _ _ => rfl, ?_⟩
  intro x hx φ hφ hmin
  have hz := hmin.fderiv_eq_zero
  simp only [zero_sub, fderiv_fun_neg, neg_eq_zero] at hz
  rw [hz, norm_zero]
  exact hd.1 x hx 0

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem cone_bound (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hn : Ω.Nonempty)
    (hd : Data Ω f) {L : ℝ} (hL : 0 < L) (hbound : ∀ x ∈ Ω, f x 0 < L)
    {w : E → ℝ} (hw : w ∈ Family Ω f) (x y : E) :
    w y - w x ≤ L * dist x y := by
  by_contra! bad
  have hx : x ∈ Ω := by
    by_contra h
    rw [hw.2.2.1 x h] at bad
    exact (sub_nonpos.mpr (hw.2.1 y)).not_gt
      ((mul_nonneg hL.le dist_nonneg).trans_lt bad)
  let score := fun z => w z + L * ‖z - y‖
  have hs : Continuous score := hw.1.add (by fun_prop)
  obtain ⟨z, hz, hm⟩ := hk.exists_isMinOn (hn.mono subset_closure) hs.continuousOn
  have hlt : score z < w y := by
    apply (hm (subset_closure hx)).trans_lt
    dsimp [score]
    rw [dist_eq_norm] at bad
    linarith
  have hzΩ : z ∈ Ω := by
    by_contra h
    dsimp [score] at hlt
    rw [hw.2.2.1 z h, zero_add] at hlt
    exact (mul_nonneg hL.le (norm_nonneg _)).not_gt (hlt.trans_le (hw.2.1 y))
  have hne : z - y ≠ 0 := by
    intro e
    rw [sub_eq_zero] at e
    subst z
    simp [score] at hlt
  let d := fun a : E => ‖a - y‖
  have hdiff : ContDiffAt ℝ 1 d z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ hne
  have hd1 := hdiff.differentiableAt one_ne_zero
  have hnorm : ‖fderiv ℝ d z‖ = 1 := by
    have he : fderiv ℝ (fun a => d a ^ 2) z = 2 • innerSL ℝ (z - y) := by
      simpa [d] using ((hasFDerivAt_id z).sub_const y).norm_sq.fderiv
    rw [fderiv_fun_pow 2 hd1] at he
    rw [show (2 : ℕ) • innerSL ℝ (z - y) = (2 : ℝ) • innerSL ℝ (z - y) by
      simp [two_smul]] at he
    have hh := congrArg norm he
    rw [norm_smul (2 : ℝ) (innerSL ℝ (z - y)), norm_smul, innerSL_apply_norm] at hh
    have hp := norm_pos_iff.mpr hne
    norm_num [d, Real.norm_eq_abs, abs_of_pos hp] at hh
    nlinarith only [hh, hp]
  let φ := fun a => -(L * d a)
  have hφ : ContDiffAt ℝ 1 φ z := (contDiffAt_const.mul hdiff).neg
  have hmin : IsLocalMin (fun a => w a - φ a) z := by
    simpa [φ, score, d, sub_neg_eq_add] using
      hm.isLocalMin (mem_of_superset (ho.mem_nhds hzΩ) subset_closure)
  have htest := hw.2.2.2 z hzΩ φ hφ hmin
  have hcalc : ‖fderiv ℝ φ z‖ = L := by
    unfold φ
    rw [fderiv_fun_neg, fderiv_const_mul hd1, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos hL, hnorm, mul_one]
  rw [hcalc] at htest
  exact (hbound z hzΩ).not_ge (htest.trans ((hd.2 z hzΩ).monotone (hw.2.1 z)))

theorem envelope_bounds (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hn : Ω.Nonempty) (hd : Data Ω f) (hc : Regular Ω f) :
    Continuous (envelope Ω f) ∧ (∀ x, envelope Ω f x ≤ 0) ∧
    (∀ x ∉ Ω, envelope Ω f x = 0) ∧ (∀ x, BddBelow ((fun u => u x) '' Family Ω f)) := by
  have hk := hb.isCompact_closure
  have hf : ContinuousOn (fun x => f x 0) (closure Ω) :=
    hc.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, mem_univ _⟩)
  obtain ⟨a, _, ha⟩ := hk.exists_isMaxOn (hn.mono subset_closure) hf
  let L := max (f a 0) 0 + 1
  have hL : 0 < L := by unfold L; linarith [le_max_right (f a 0) 0]
  have hbound : ∀ x ∈ Ω, f x 0 < L := by
    intro x hx
    have h : f x 0 ≤ f a 0 := ha (subset_closure hx)
    unfold L
    linarith [le_max_left (f a 0) 0]
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  obtain ⟨b, hbig⟩ := NormedSpace.exists_lt_norm ℝ E M
  have hb' : b ∉ Ω := fun h => hbig.not_ge (hM b h)
  have hl (x : E) : BddBelow ((fun u => u x) '' Family Ω f) := by
    refine ⟨-(L * dist x b), ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h := cone_bound ho hk hn hd hL hbound hw x b
    rw [hw.2.2.1 b hb'] at h
    linarith
  have hn' (x : E) : ((fun u => u x) '' Family Ω f).Nonempty :=
    ⟨0, _, zero_mem hd, rfl⟩
  have hle (x : E) : envelope Ω f x ≤ 0 :=
    csInf_le (hl x) ⟨_, zero_mem hd, rfl⟩
  refine ⟨?_, hle, ?_, hl⟩
  · apply (LipschitzWith.of_le_add_mul' L ?_).continuous
    intro x y
    rw [← sub_le_iff_le_add]
    apply le_csInf (hn' y)
    rintro _ ⟨w, hw, rfl⟩
    have h := cone_bound ho hk hn hd hL hbound hw y x
    rw [dist_comm] at h
    have hu : envelope Ω f x ≤ w x := csInf_le (hl x) ⟨w, hw, rfl⟩
    linarith
  · intro x hx
    apply le_antisymm (hle x)
    apply le_csInf (hn' x)
    rintro _ ⟨w, hw, rfl⟩
    exact (hw.2.2.1 x hx).ge

omit [Nontrivial E] in
theorem envelope_super (ho : IsOpen Ω) (hd : Data Ω f) (hc : Regular Ω f)
    (he : Continuous (envelope Ω f))
    (hl : ∀ x, BddBelow ((fun u => u x) '' Family Ω f)) :
    SuperAt 1 Ω f (envelope Ω f) := by
  intro x hx φ hφ hmin
  let v := envelope Ω f
  let ψ := fun z => φ z - ‖z - x‖ ^ 2
  have hψ : ContDiffAt ℝ 1 ψ x := by
    unfold ψ
    exact hφ.sub ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hsame : fderiv ℝ ψ x = fderiv ℝ φ x := by
    have hq := ((hasFDerivAt_id x).sub_const x).norm_sq
    have hh := ((show ContDiffAt ℝ 1 φ x from hφ).differentiableAt one_ne_zero).hasFDerivAt.sub hq
    simpa [ψ, Pi.sub_def] using hh.fderiv
  by_contra! bad
  have hfc : ContinuousAt (Function.uncurry f) (x, v x) :=
    (hc (x, v x) ⟨subset_closure hx, mem_univ _⟩).continuousAt
      (prod_mem_nhds (mem_of_superset (ho.mem_nhds hx) subset_closure) univ_mem)
  have hgrad := (hψ.continuousAt_fderiv one_ne_zero).norm
  have hgrad' : ContinuousAt (fun p : E × ℝ => ‖fderiv ℝ ψ p.1‖) (x, v x) :=
    ContinuousAt.comp' (g := fun z => ‖fderiv ℝ ψ z‖) (f := Prod.fst)
      (x := (x, v x)) hgrad continuousAt_fst
  have hgap : ∀ᶠ p : E × ℝ in 𝓝 (x, v x), f p.1 p.2 < ‖fderiv ℝ ψ p.1‖ := by
    exact hfc.eventually_lt hgrad' (by simpa [hsame, v] using bad)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hgap
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ Ω ∧ ContDiffAt ℝ 1 ψ z ∧
      v x - φ x ≤ v z - φ z ∧ dist z x < δ ∧ v x - δ < v z ∧ v z < v x + δ / 2 := by
    filter_upwards [ho.mem_nhds hx, hψ.eventually (by simp), hmin,
      Metric.ball_mem_nhds x hδ, he.continuousAt.tendsto.eventually_const_lt
        (show v x - δ < v x by linarith),
      he.continuousAt.tendsto.eventually_lt_const (show v x < v x + δ / 2 by linarith)]
      with z hz hzψ hzm hzδ hz₁ hz₂
    exact ⟨hz, hzψ, hzm, hzδ, hz₁, hz₂⟩
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let ε := min (r ^ 2) (δ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ Family Ω f, w x < v x + ε := by
    by_contra! h
    have hle : v x + ε ≤ v x := by
      have hn : ((fun u => u x) '' Family Ω f).Nonempty := ⟨0, _, zero_mem hd, rfl⟩
      apply le_csInf hn
      rintro _ ⟨w, hw, rfl⟩
      exact h w hw
    linarith
  let B := Metric.closedBall x r
  have hxB : x ∈ B := Metric.mem_closedBall_self hr.le
  have hψc : ContinuousOn ψ B := fun z hz => (hr' hz).2.1.continuousAt.continuousWithinAt
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall x r).exists_isMinOn
    ⟨x, hxB⟩ (hw.1.continuousOn.sub hψc)
  have hlow : v z ≤ w z := csInf_le (hl z) ⟨w, hw, rfl⟩
  have hcontact : w z - ψ z ≤ w x - ψ x := hm hxB
  have hmin' : v x - φ x ≤ v z - φ z := (hr' hz).2.2.1
  have hz' : dist z x < r := by
    rw [dist_eq_norm]
    have h : ‖z - x‖ ^ 2 < r ^ 2 := by
      simp [ψ] at hcontact
      unfold ε at hwx
      linarith [min_le_left (r ^ 2) (δ / 2)]
    nlinarith [norm_nonneg (z - x)]
  have hwz : dist (w z) (v x) < δ := by
    rw [Real.dist_eq, abs_lt]
    have h := (hr' hz).2.2.2
    simp [ψ] at hcontact
    unfold ε at hwx
    constructor
    · linarith [h.2.1]
    · linarith [h.2.2, sq_nonneg ‖z - x‖, min_le_right (r ^ 2) (δ / 2)]
  have htest := hw.2.2.2 z (hr' hz).1 ψ (hr' hz).2.1
    (hm.isLocalMin (Metric.closedBall_mem_nhds_of_mem (Metric.mem_ball.mpr hz')))
  have hf := hδ' (y := (z, w z)) (by
    rw [Prod.dist_eq]
    obtain ⟨_, _, _, hd, _, _⟩ := hr' hz
    exact max_lt hd hwz)
  exact hf.not_ge htest

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem envelope_sub (ho : IsOpen Ω) (hc : Regular Ω f)
    (he : envelope Ω f ∈ Family Ω f)
    (hl : ∀ x, BddBelow ((fun u => u x) '' Family Ω f)) :
    SubAt 1 Ω f (envelope Ω f) := by
  classical
  intro x hx φ hφ hmax
  let v := envelope Ω f
  let ψ := fun z => φ z + (v x - φ x) + ‖z - x‖ ^ 2
  have hψ : ContDiffAt ℝ 1 ψ x := by
    unfold ψ
    exact (hφ.add contDiffAt_const).add ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hsame : fderiv ℝ ψ x = fderiv ℝ φ x := by
    have hq := ((hasFDerivAt_id x).sub_const x).norm_sq
    have hh := (((show ContDiffAt ℝ 1 φ x from hφ).differentiableAt one_ne_zero).hasFDerivAt.add_const (v x - φ x)).add hq
    simpa [ψ, Pi.add_def] using hh.fderiv
  have hvalue : ψ x = v x := by simp [ψ]
  by_contra! bad
  have hfc : ContinuousAt (Function.uncurry f) (x, v x) :=
    (hc (x, v x) ⟨subset_closure hx, mem_univ _⟩).continuousAt
      (prod_mem_nhds (mem_of_superset (ho.mem_nhds hx) subset_closure) univ_mem)
  let g := fun p : E × ℝ => (p.1, ψ p.1 - p.2)
  have hg : ContinuousAt g (x, 0) :=
    continuousAt_fst.prodMk ((ContinuousAt.comp' (g := ψ) (f := Prod.fst) (x := (x, 0)) hψ.continuousAt continuousAt_fst).sub continuousAt_snd)
  have hgrad : ContinuousAt (fun p : E × ℝ => ‖fderiv ℝ ψ p.1‖) (x, 0) :=
    ContinuousAt.comp' (g := fun z => ‖fderiv ℝ ψ z‖) (f := Prod.fst)
      (x := (x, 0)) (hψ.continuousAt_fderiv one_ne_zero).norm continuousAt_fst
  have hgap : ∀ᶠ p : E × ℝ in 𝓝 (x, 0), ‖fderiv ℝ ψ p.1‖ < f p.1 (ψ p.1 - p.2) := by
    have h : g (x, 0) = (x, v x) := by simp [g, hvalue]
    rw [← h] at hfc
    exact hgrad.eventually_lt
      (hfc.comp' hg) (by simpa [g, hvalue, hsame, v] using bad)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hgap
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ Ω ∧ ContDiffAt ℝ 1 ψ z ∧
      v z - φ z ≤ v x - φ x ∧ dist z x < δ := by
    filter_upwards [ho.mem_nhds hx, hψ.eventually (by simp), hmax, Metric.ball_mem_nhds x hδ]
      with z hz hzψ hzm hzδ
    exact ⟨hz, hzψ, hzm, hzδ⟩
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let ε := min (r ^ 2 / 2) (δ / 2)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let q := fun z => ψ z - ε
  let w := fun z => if z ∈ Metric.ball x r then min (v z) (q z) else v z
  have hwle (z : E) : w z ≤ v z := by
    unfold w
    split
    · exact min_le_left _ _
    · exact le_rfl
  have heq (z : E) (hz : z ∈ Metric.ball x r) : w z = min (v z) (q z) :=
    if_pos hz
  have hlocal (z : E) (hz : z ∈ Metric.ball x r) :
      w =ᶠ[𝓝 z] fun t => min (v t) (q t) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with t ht using heq t ht
  have hwc : Continuous w := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ Metric.ball x r
    · have hq := (hr' (Metric.ball_subset_closedBall hz)).2.1.continuousAt.sub
        (continuousAt_const (y := ε))
      exact ContinuousAt.congr (he.1.continuousAt.min hq) (hlocal z hz).symm
    · apply ContinuousAt.congr he.1.continuousAt
      by_cases hb : z ∈ Metric.closedBall x r
      · have hq := (hr' hb).2.1.continuousAt.sub (continuousAt_const (y := ε))
        have hlt : v z < q z := by
          have h := (hr' hb).2.2.1
          have hd : r ≤ ‖z - x‖ := by
            rw [← dist_eq_norm]
            exact le_of_not_gt hz
          have hs : r ^ 2 ≤ ‖z - x‖ ^ 2 := by gcongr
          unfold q ψ ε
          linarith [min_le_left (r ^ 2 / 2) (δ / 2)]
        filter_upwards [he.1.continuousAt.eventually_lt hq hlt] with t ht
        change v t = w t
        unfold w
        split
        · exact (min_eq_left ht.le).symm
        · rfl
      · filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hb] with t ht
        exact (if_neg (fun h => ht (Metric.ball_subset_closedBall h))).symm
  have hw : w ∈ Family Ω f := by
    refine ⟨hwc, fun z => (hwle z).trans (he.2.1 z), ?_, ?_⟩
    · intro z hz
      rw [show w z = v z from if_neg (fun h =>
        hz (hr' (Metric.ball_subset_closedBall h)).1)]
      exact he.2.2.1 z hz
    · intro z hz θ hθ hmin
      by_cases eq : w z = v z
      · rw [eq]
        apply he.2.2.2 z hz θ hθ
        filter_upwards [hmin] with t ht
        change w z - θ z ≤ w t - θ t at ht
        rw [eq] at ht
        exact ht.trans (sub_le_sub_right (hwle t) _)
      · have hb : z ∈ Metric.ball x r := by
          by_contra h
          exact eq (if_neg h)
        have hqz : w z = q z := by
          rw [heq z hb] at eq ⊢
          exact min_eq_right (le_of_not_ge (fun h => eq (min_eq_left h)))
        have htest : IsLocalMin (fun t => q t - θ t) z := by
          filter_upwards [hmin, hlocal z hb] with t ht ht'
          change w z - θ z ≤ w t - θ t at ht
          rw [hqz, ht'] at ht
          exact ht.trans (sub_le_sub_right (min_le_right _ _) _)
        have hψz := (hr' (Metric.ball_subset_closedBall hb)).2.1
        have hqdiff := (hψz.differentiableAt one_ne_zero).hasFDerivAt.sub_const ε
        have hzero := htest.hasFDerivAt_eq_zero
          (hqdiff.sub ((show ContDiffAt ℝ 1 θ z from hθ).differentiableAt one_ne_zero).hasFDerivAt)
        have heqD := sub_eq_zero.mp hzero
        have hlt := hδ' (y := (z, ε)) (by
          rw [Prod.dist_eq]
          obtain ⟨_, _, _, hd⟩ := hr' (Metric.ball_subset_closedBall hb)
          refine max_lt hd ?_
          change dist ε 0 < δ
          rw [Real.dist_eq, sub_zero, abs_of_pos hε]
          exact lt_of_le_of_lt (min_le_right (r ^ 2 / 2) (δ / 2)) (by linarith))
        rw [hqz, ← heqD]
        exact hlt.le
  have hle : v x ≤ w x := csInf_le (hl x) ⟨w, hw, rfl⟩
  rw [heq x (Metric.mem_ball_self hr)] at hle
  have h := hle.trans (min_le_right _ _)
  unfold q at h
  linarith

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem compare (n : WithTop (WithTop ℕ)) (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (hd : Data Ω f)
    (hc : Regular Ω f) {u v : E → ℝ} (hu : SolutionAt n Ω f u) (hv : SolutionAt n Ω f v) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  intro a ha
  by_contra! bad
  let K := closure Ω ×ˢ closure Ω
  let d := u a - v a
  have hdpos : 0 < d := sub_pos.mpr bad
  have hK : IsCompact K := hk.prod hk
  have hnn : K.Nonempty := ⟨(a, a), ha, ha⟩
  have hU : ContinuousOn (fun p : E × E => u p.1) K :=
    hu.1.comp continuousOn_fst (fun p hp => hp.1)
  have hV : ContinuousOn (fun p : E × E => v p.2) K :=
    hv.1.comp continuousOn_snd (fun p hp => hp.2)
  have hF : ContinuousOn (fun p : E × E => f p.1 (u p.1)) K :=
    hc.comp (continuousOn_fst.prodMk hU) (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hG : ContinuousOn (fun p : E × E => f p.2 (v p.2)) K :=
    hc.comp (continuousOn_snd.prodMk hV) (fun p hp => ⟨hp.2, mem_univ _⟩)
  have hsq : ContinuousOn (fun p : E × E => ‖p.1 - p.2‖ ^ 2) K := by fun_prop
  have hU' : ContinuousOn (fun p : E × E => u p.2) K :=
    hu.1.comp continuousOn_snd (fun p hp => hp.2)
  have hV' : ContinuousOn (fun p : E × E => v p.1) K :=
    hv.1.comp continuousOn_fst (fun p hp => hp.1)
  let gap := fun p : E × E => ‖p.1 - p.2‖ ^ 2 + min
    (max (d - (u p.1 - u p.2)) 0)
    (min (max (d - (v p.1 - v p.2)) 0)
      (max (d - (u p.1 - v p.2)) 0 + max (f p.1 (u p.1) - f p.2 (v p.2)) 0))
  have hgap : ContinuousOn gap K :=
    hsq.add (((continuousOn_const.sub (hU.sub hU')).sup continuousOn_const).inf
      (((continuousOn_const.sub (hV'.sub hV)).sup continuousOn_const).inf
        (((continuousOn_const.sub (hU.sub hV)).sup continuousOn_const).add
          ((hF.sub hG).sup continuousOn_const))))
  have positive (p : E × E) (hp : p ∈ K) : 0 < gap p := by
    unfold gap
    by_cases h : p.1 = p.2
    · rw [← h, sub_self, sub_self, sub_self, norm_zero, zero_pow (by norm_num), zero_add]
      refine lt_min (lt_max_of_lt_left (by linarith)) (lt_min (lt_max_of_lt_left (by linarith)) ?_)
      by_cases h' : d ≤ u p.1 - v p.1
      · have hin : p.1 ∈ Ω := by
          by_contra hnot
          have hf : p.1 ∈ frontier Ω := ⟨hp.1, by rwa [ho.interior_eq]⟩
          rw [hu.2.1 _ hf, hv.2.1 _ hf] at h'
          linarith
        have hlt : v p.1 < u p.1 := by linarith
        exact add_pos_of_nonneg_of_pos (le_max_right _ _)
          (lt_max_of_lt_left (sub_pos.mpr ((hd.2 _ hin) hlt)))
      · exact add_pos_of_pos_of_nonneg (lt_max_of_lt_left (by linarith)) (le_max_right _ _)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)))
        (le_min (le_max_right _ _) (le_min (le_max_right _ _)
          (add_nonneg (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨p, hp, hm⟩ := hK.exists_isMinOn hnn hgap
  have hpos := positive p hp
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hnn (hU.sub hV)
  let C := (u b.1 - v b.2 + 1) / gap p
  have hb' : d ≤ u b.1 - v b.2 := hmax (show (a, a) ∈ K from ⟨ha, ha⟩)
  have hC : 0 < C := div_pos (by linarith) hpos
  have hcval : C * gap p = u b.1 - v b.2 + 1 := div_mul_cancel₀ _ hpos.ne'
  let score := fun z : E × E => u z.1 - v z.2 - C * ‖z.1 - z.2‖ ^ 2
  obtain ⟨z, hz, htop⟩ := hK.exists_isMaxOn hnn
    ((hU.sub hV).sub (continuousOn_const.mul hsq) : ContinuousOn score K)
  have hvalue : d ≤ u z.1 - v z.2 - C * ‖z.1 - z.2‖ ^ 2 := by
    simpa [score, d] using htop (show (a, a) ∈ K from ⟨ha, ha⟩)
  have hdiff : d ≤ u z.1 - v z.2 :=
    hvalue.trans (sub_le_self _ (mul_nonneg hC.le (sq_nonneg _)))
  have hsmall : ‖z.1 - z.2‖ ^ 2 < gap p := by
    by_contra! h
    have hzz : u z.1 - v z.2 ≤ u b.1 - v b.2 := hmax hz
    linarith [mul_le_mul_of_nonneg_left h hC.le]
  have hpos' : 0 < gap z - ‖z.1 - z.2‖ ^ 2 :=
    sub_pos.mpr (hsmall.trans_le (hm hz))
  unfold gap at hpos'
  rw [add_sub_cancel_left] at hpos'
  have hx : z.1 ∈ Ω := by
    by_contra hnot
    have hf : z.1 ∈ frontier Ω := ⟨hz.1, by rwa [ho.interior_eq]⟩
    rw [hu.2.1 _ hf] at hdiff
    have h := (lt_min_iff.mp (lt_min_iff.mp hpos').2).1
    rw [hv.2.1 _ hf, max_eq_right (sub_nonpos.mpr hdiff)] at h
    exact lt_irrefl _ h
  have hy : z.2 ∈ Ω := by
    by_contra hnot
    have hf : z.2 ∈ frontier Ω := ⟨hz.2, by rwa [ho.interior_eq]⟩
    rw [hv.2.1 _ hf] at hdiff
    have h := (lt_min_iff.mp hpos').1
    rw [hu.2.1 _ hf, max_eq_right (sub_nonpos.mpr hdiff)] at h
    exact lt_irrefl _ h
  let φ := fun t => C * ‖t - z.2‖ ^ 2
  let ψ := fun t => -(C * ‖z.1 - t‖ ^ 2)
  have hφ : ContDiffAt ℝ n φ z.1 := by
    exact contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)
  have hψ : ContDiffAt ℝ n ψ z.2 := by
    exact (contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).norm_sq ℝ)).neg
  have hmin : IsLocalMin (fun t => v t - ψ t) z.2 := by
    filter_upwards [ho.mem_nhds hy] with t ht
    have h : score (z.1,t) ≤ score z := htop ⟨hz.1, subset_closure ht⟩
    dsimp [score] at h
    dsimp [ψ]
    linarith
  have hsup : IsLocalMax (fun t => u t - φ t) z.1 := by
    filter_upwards [ho.mem_nhds hx] with t ht
    have h : score (t,z.2) ≤ score z := htop ⟨subset_closure ht, hz.2⟩
    dsimp [score] at h
    dsimp [φ]
    linarith
  have hnorm : ‖fderiv ℝ φ z.1‖ = ‖fderiv ℝ ψ z.2‖ := by
    have h₁ := (((hasFDerivAt_id z.1).sub_const z.2).norm_sq.const_mul C).fderiv
    have h₂ := (((((hasFDerivAt_id z.2).const_sub z.1).norm_sq).const_mul C).neg).fderiv
    have e : fderiv ℝ φ z.1 = fderiv ℝ ψ z.2 := by
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      simp
      rw [← smul_neg, ← smul_neg, neg_sub]
    rw [e]
  have hle := (hu.2.2.1 _ hx _ hφ hsup).trans (hnorm.le.trans (hv.2.2.2 _ hy _ hψ hmin))
  have h := (lt_min_iff.mp (lt_min_iff.mp hpos').2).2
  rw [max_eq_right (sub_nonpos.mpr hdiff), max_eq_right (sub_nonpos.mpr hle)] at h
  linarith

theorem obstruction :
    ∃ f : ℝ → ℝ → ℝ, Data (Ioo (-1) 1) f ∧
      ContinuousOn (Function.uncurry f) (Ioo (-1) 1 ×ˢ (univ : Set ℝ)) ∧
      ¬ ∃ u, SolutionAt ⊤ (Ioo (-1) 1) f u := by
  let g := fun (x s : ℝ) => 2 / (1 - x ^ 2) + Real.exp s
  have hpos (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - x ^ 2 := by
    nlinarith [hx.1, hx.2]
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx s
    have h := hpos x hx
    unfold g
    positivity
  · intro x hx s t h
    exact add_lt_add_right (Real.exp_lt_exp.mpr h) _
  · apply ContinuousOn.add
    · exact continuousOn_const.div (by fun_prop) (fun p hp => (hpos _ hp.1).ne')
    · fun_prop
  · rintro ⟨u, hu, _, hsub, _⟩
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hu
    let F := fun x => (1 - x ^ 2) * Real.exp (u x)
    have hF : ContinuousOn F (Icc (-1) 1) :=
      (by fun_prop : ContinuousOn (fun x : ℝ => 1 - x ^ 2) _).mul
        (Real.continuous_exp.comp_continuousOn hu)
    have h0 : (0 : ℝ) ∈ Icc (-1) 1 := by constructor <;> norm_num
    obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hF
    have hgt : 0 < F x := lt_of_lt_of_le (by simp [F, Real.exp_pos]) (hm h0)
    have hx' : x ∈ Ioo (-1) 1 := by
      have h : 0 < 1 - x ^ 2 := pos_of_mul_pos_left hgt (Real.exp_pos _).le
      constructor <;> nlinarith
    let φ := fun z : ℝ => -Real.log (1 - z ^ 2)
    have hφ : ContDiffAt ℝ ⊤ φ x := by
      unfold φ
      fun_prop (disch := exact (hpos x hx').ne')
    have hmax : IsLocalMax (fun z => u z - φ z) x := by
      filter_upwards [isOpen_Ioo.mem_nhds hx'] with z hz
      have h : F z ≤ F x := hm (Ioo_subset_Icc_self hz)
      have hlog := Real.log_le_log (mul_pos (hpos z hz) (Real.exp_pos _)) h
      dsimp [F] at hlog
      rw [Real.log_mul (hpos z hz).ne' (Real.exp_pos _).ne',
        Real.log_mul (hpos x hx').ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
      dsimp [φ]
      linarith
    have htest := hsub x hx' φ hφ hmax
    have hd : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2*x)) x := by
      simpa using (((hasDerivAt_id x).pow 2).const_sub 1)
    have hd' : HasDerivAt φ (-(-(2 * x) / (1 - x ^ 2))) x := (hd.log (hpos x hx').ne').neg
    rw [← norm_deriv_eq_norm_fderiv, hd'.deriv, Real.norm_eq_abs, abs_neg, abs_div,
      abs_neg, abs_of_pos (hpos x hx')] at htest
    have hlt : |2 * x| < 2 := abs_lt.mpr ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    have hle := div_lt_div_of_pos_right hlt (hpos x hx')
    unfold g at htest
    linarith [Real.exp_pos (u x)]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem reflect_solution (n : WithTop (WithTop ℕ)) (u : E → ℝ) :
    SiteSolution n Ω f u ↔ SolutionAt n Ω (fun x s => f x (-s)) (-u) := by
  constructor
  · rintro ⟨hc, hb, ht⟩
    refine ⟨hc.neg, fun x hx => by simp [hb x hx], ?_, ?_⟩
    · intro x hx φ hφ hm
      have h : IsLocalMin (fun y => u y - (-φ) y) x := by
        filter_upwards [hm] with y hy
        simp only [Pi.neg_apply] at hy ⊢
        linarith
      simpa [fderiv_neg] using (ht x hx (-φ) hφ.neg).2 h
    · intro x hx φ hφ hm
      have h : IsLocalMax (fun y => u y - (-φ) y) x := by
        filter_upwards [hm] with y hy
        simp only [Pi.neg_apply] at hy ⊢
        linarith
      simpa [fderiv_neg] using (ht x hx (-φ) hφ.neg).1 h
  · rintro ⟨hc, hb, hs, ht⟩
    refine ⟨by simpa using hc.neg, fun x hx => by simpa using hb x hx, ?_⟩
    intro x hx φ hφ
    constructor
    · intro hm
      have h : IsLocalMin (fun y => (-u) y - (-φ) y) x := by
        filter_upwards [hm] with y hy
        simp only [Pi.neg_apply] at hy ⊢
        linarith
      simpa [fderiv_neg] using ht x hx (-φ) hφ.neg h
    · intro hm
      have h : IsLocalMax (fun y => (-u) y - (-φ) y) x := by
        filter_upwards [hm] with y hy
        simp only [Pi.neg_apply] at hy ⊢
        linarith
      simpa [fderiv_neg] using hs x hx (-φ) hφ.neg h

theorem reflected_obstruction :
    ∃ f : ℝ → ℝ → ℝ, Decreasing (Ioo (-1) 1) f ∧
      ContinuousOn (Function.uncurry f) (Ioo (-1) 1 ×ˢ (univ : Set ℝ)) ∧
      ¬ ∃ u, SiteSolution ⊤ (Ioo (-1) 1) f u := by
  obtain ⟨g, hd, hc, hn⟩ := obstruction
  refine ⟨fun x s => g x (-s), ⟨fun x hx s => hd.1 x hx _, ?_⟩, ?_, ?_⟩
  · intro x hx a b hab
    exact hd.2 x hx (neg_lt_neg hab)
  · exact hc.comp (continuousOn_fst.prodMk continuousOn_snd.neg) (fun p hp => ⟨hp.1, mem_univ _⟩)
  · rintro ⟨u, hu⟩
    apply hn
    refine ⟨-u, ?_⟩
    simpa using (reflect_solution ⊤ u).mp hu

theorem nonunique :
    ∃ f : ℝ → ℝ → ℝ, Data (Ioo (-1) 1) f ∧ Regular (Ioo (-1) 1) f ∧
      ∃ u v, SiteSolution 1 (Ioo (-1) 1) f u ∧ SiteSolution 1 (Ioo (-1) 1) f v ∧
        u 0 ≠ v 0 := by
  let t := fun x : ℝ => 1 - |x|
  let F := fun r : ℝ => Real.exp (min r 0) + 2 * Real.sqrt r
  let g := fun x s => F (s - t x)
  have mono : StrictMono F := by
    intro a b hab
    have h₁ : Real.exp (min a 0) ≤ Real.exp (min b 0) :=
      Real.exp_le_exp.mpr (min_le_min_right _ hab.le)
    have h₂ := Real.sqrt_le_sqrt hab.le
    rcases le_or_gt 0 a with ha | ha
    · unfold F
      linarith [Real.sqrt_lt_sqrt ha hab]
    · have h : min a 0 < min b 0 := by rw [min_eq_left ha.le]; exact lt_min hab ha
      unfold F
      linarith [Real.exp_lt_exp.mpr h]
  have data : Data (Ioo (-1) 1) g := by
    refine ⟨fun x _ s => ?_, fun x _ a b hab => mono (sub_lt_sub_right hab _)⟩
    unfold g F
    positivity
  have reg : Regular (Ioo (-1) 1) g := by
    have h : Continuous (Function.uncurry g) := by
      unfold g F t Function.uncurry
      fun_prop
    exact h.continuousOn
  let u := fun (a x : ℝ) => t x + a * t x ^ 2
  have sol (a : ℝ) (ha : a = 0 ∨ a = 1) : SiteSolution 1 (Ioo (-1) 1) g (u a) := by
    have ha' : 0 ≤ a := by rcases ha with rfl | rfl <;> norm_num
    refine ⟨(show Continuous (u a) by unfold u t; fun_prop).continuousOn, ?_, ?_⟩
    · rw [frontier_Ioo (by norm_num : (-1 : ℝ) < 1)]
      intro x hx
      simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num [u, t]
    intro x hx φ hφ
    have hd := (show ContDiffAt ℝ 1 φ x from hφ).differentiableAt one_ne_zero
    have ht : 0 < t x := sub_pos.mpr (abs_lt.mpr hx)
    have val : g x (u a x) = 1 + 2 * a * t x := by
      unfold g u
      rw [add_sub_cancel_left]
      rcases ha with rfl | rfl
      · simp [F]
      · simp [F, min_eq_right (sq_nonneg (t x)), Real.sqrt_sq ht.le]
    rw [val, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
    by_cases hzero : x = 0
    · subst x
      have hright : (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
        apply mem_posTangentConeAt_of_segment_subset
        exact (convex_Ici (0 : ℝ)).segment_subset (by simp) (by simp)
      have hleft : (-1 : ℝ) ∈ posTangentConeAt (Iic 0) 0 := by
        apply mem_posTangentConeAt_of_segment_subset
        exact (convex_Iic (0 : ℝ)).segment_subset (by simp) (by simp)
      let r := fun y : ℝ => (1-y) + a * (1-y)^2 - φ y
      let l := fun y : ℝ => (1+y) + a * (1+y)^2 - φ y
      have dr : HasDerivAt r (-(1+2*a) - deriv φ 0) 0 := by
        have h := (hasDerivAt_id (0 : ℝ)).const_sub 1
        convert (h.add ((h.pow 2).const_mul a)).sub hd.hasDerivAt using 1 <;> try rfl
        norm_num
        ring
      have dl : HasDerivAt l (1+2*a - deriv φ 0) 0 := by
        have h := (hasDerivAt_id (0 : ℝ)).const_add 1
        convert (h.add ((h.pow 2).const_mul a)).sub hd.hasDerivAt using 1 <;> try rfl
        norm_num
        ring
      have er : EqOn r (fun y => u a y - φ y) (Ici 0) := by
        intro y hy
        simp [r, u, t, abs_of_nonneg (show 0 ≤ y from hy)]
      have el : EqOn l (fun y => u a y - φ y) (Iic 0) := by
        intro y hy
        simp [l, u, t, abs_of_nonpos (show y ≤ 0 from hy), sub_neg_eq_add]
      have hR : (0 : ℝ) ∈ Ici 0 := by simp
      have hL : (0 : ℝ) ∈ Iic 0 := by simp
      constructor
      · intro hm
        have rmax : IsLocalMaxOn r (Ici 0) 0 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hm] with y hy h
          rw [er hy, er hR]
          exact h
        have lmax : IsLocalMaxOn l (Iic 0) 0 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hm] with y hy h
          rw [el hy, el hL]
          exact h
        have h₁ := rmax.hasFDerivWithinAt_nonpos dr.hasFDerivAt.hasFDerivWithinAt hright
        have h₂ := lmax.hasFDerivWithinAt_nonpos dl.hasFDerivAt.hasFDerivWithinAt hleft
        simp at h₁ h₂
        rw [abs_le]
        simp [t]
        constructor <;> linarith
      · intro hm
        have rmin : IsLocalMinOn r (Ici 0) 0 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hm] with y hy h
          rw [er hy, er hR]
          exact h
        have lmin : IsLocalMinOn l (Iic 0) 0 := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hm] with y hy h
          rw [el hy, el hL]
          exact h
        have h₁ := rmin.hasFDerivWithinAt_nonneg dr.hasFDerivAt.hasFDerivWithinAt hright
        have h₂ := lmin.hasFDerivWithinAt_nonneg dl.hasFDerivAt.hasFDerivWithinAt hleft
        simp at h₁ h₂
        linarith
    · have dt : HasDerivAt t (-(SignType.sign x : ℝ)) x := by
        simpa [t] using (hasDerivAt_abs hzero).const_sub 1
      have du : HasDerivAt (u a) (-(SignType.sign x : ℝ) + a * (2 * t x ^ (2-1) * -(SignType.sign x : ℝ))) x :=
        dt.add ((dt.pow 2).const_mul a)
      have hv : |deriv (u a) x| = 1 + 2 * a * t x := by
        rw [du.deriv]
        rcases lt_or_gt_of_ne hzero with hx' | hx'
        · simp [hx', abs_of_nonneg (show 0 ≤ 1 + a * (2 * t x) by positivity)]
          ring
        · simp [hx']
          rw [abs_of_nonpos (by nlinarith [mul_nonneg ha' ht.le])]
          ring
      have same (he : deriv (fun y => u a y - φ y) x = 0) : |deriv φ x| = 1 + 2 * a * t x := by
        change deriv (u a - φ) x = 0 at he
        rw [(du.sub hd.hasDerivAt).deriv, sub_eq_zero] at he
        rw [← he, ← du.deriv]
        exact hv
      exact ⟨fun h => (same h.deriv_eq_zero).le, fun h => (same h.deriv_eq_zero).ge⟩
  exact ⟨g, data, reg, u 0, u 1, sol 0 (Or.inl rfl), sol 1 (Or.inr rfl), by norm_num [u,t]⟩

end OMA.S_mo_118879_c2

open OMA.S_mo_118879_c2 Set

theorem OMA.solution : type_of% @OMA.S_mo_118879_c2.main := by
  refine ⟨obstruction, reflected_obstruction, nonunique, ?_⟩
  intro E _ _ _ _ Ω ho hb hn f hc
  have solve (g : E → ℝ → ℝ) (hg : Data Ω g) (hreg : Regular Ω g) :
      ∃ u, SolutionAt 1 Ω g u ∧ ∀ v, SolutionAt ⊤ Ω g v → EqOn u v (closure Ω) := by
    obtain ⟨he, hnpos, hout, hl⟩ := envelope_bounds ho hb hn.nonempty hg hreg
    have hs := envelope_super ho hg hreg he hl
    have hf : envelope Ω g ∈ Family Ω g := ⟨he, hnpos, hout, hs⟩
    have hsol : SolutionAt 1 Ω g (envelope Ω g) := by
      refine ⟨he.continuousOn, ?_, envelope_sub ho hreg hf hl, hs⟩
      intro x hx
      apply hout
      simpa [ho.interior_eq] using hx.2
    refine ⟨envelope Ω g, hsol, ?_⟩
    intro v hv x hx
    have hsol' : SolutionAt ⊤ Ω g (envelope Ω g) := by
      refine ⟨hsol.1, hsol.2.1, ?_, ?_⟩
      · exact fun y hy φ hφ => hsol.2.2.1 y hy φ (hφ.of_le le_top)
      · exact fun y hy φ hφ => hsol.2.2.2 y hy φ (hφ.of_le le_top)
    exact le_antisymm (compare ⊤ ho hb.isCompact_closure hg hreg hsol' hv x hx)
      (compare ⊤ ho hb.isCompact_closure hg hreg hv hsol' x hx)
  refine ⟨fun hd => solve f hd hc, ?_⟩
  intro hd
  have hg : Data Ω (fun x s => f x (-s)) :=
    ⟨fun x hx s => hd.1 x hx _, fun x hx _ _ h => hd.2 x hx (neg_lt_neg h)⟩
  have hr : Regular Ω (fun x s => f x (-s)) :=
    hc.comp (continuousOn_fst.prodMk continuousOn_snd.neg) (fun p hp => ⟨hp.1, mem_univ _⟩)
  obtain ⟨u, hu, huniq⟩ := solve _ hg hr
  refine ⟨-u, (reflect_solution 1 (-u)).mpr (by simpa using hu), ?_⟩
  intro v hv x hx
  have eq := huniq (-v) ((reflect_solution ⊤ v).mp hv) hx
  exact (congrArg Neg.neg eq).trans (neg_neg _)
