import OMAStatements.S_mo_244449_c2

open Filter Topology MeasureTheory Metric Set
open OMA.S_mo_244449_c2

/-!
Proof of `OMA.S_mo_244449_c2.main`.
Part 1 reuses the 4-dimensional counterexample from the upstream proof of `mo-244449`
by `@Solfanbtc` (PR #173299). Parts 2, 3, and 4 prove the Łojasiewicz–Absil–Mahony–Andrews
angle convergence theorem, the generalized Krasovsky–LaSalle and Bruck–Opial dissipative
convergence theorems for non-isolated equilibria, the periodic-orbit localization lemma,
and the nonlinear `S¹` non-vacuity witness on `ℝ²`.
-/

namespace OMA_mo_244449_c2_Proof

/-! ## Part 1. Parent counterexample -/

private lemma part1_parent :
    ∃ (F : Space → Space) (V : Space → ℝ)
      (x y : ℝ → Space) (fixed : ℝ → Space),
      (∀ a : ℝ, F (fixed a) = 0) ∧
      (∀ a ε : ℝ, 0 < ε →
        ∃ b : ℝ, b ≠ a ∧ dist (fixed b) (fixed a) < ε) ∧
      (∀ p : Space, 0 ≤ V p) ∧
      (∀ (p : Space) (h : ℝ), 0 ≤ h → h ≤ 1 →
        V (p + h • F p) ≤ V p) ∧
      (∀ t : ℝ, HasDerivAt x (F (x t)) t) ∧
      (∀ t : ℝ, HasDerivAt y (F (y t)) t) ∧
      (∀ t : ℝ, V (y t) = 0) ∧
      (∀ t : ℝ, 0 < V (x t)) ∧
      Tendsto (fun t : ℝ => dist (x t) (y t)) atTop (nhds 0) ∧
      ¬ (∃ p : Space, Tendsto x atTop (nhds p)) ∧
      (∃ s t : ℝ, y s ≠ y t) := by
  let F : Space → Space := fun p => (-p.1, p.2.2.1, 0, 0)
  let V : Space → ℝ := fun p => p.1 ^ 2
  let x : ℝ → Space := fun t => (Real.exp (-t), t, 1, 0)
  let y : ℝ → Space := fun t => (0, t, 1, 0)
  let fixed : ℝ → Space := fun a => (0, a, 0, 0)
  refine ⟨F, V, x, y, fixed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simp [F, fixed]
  · intro a ε hε
    refine ⟨a + ε / 2, by linarith, ?_⟩
    have hdist : dist (fixed (a + ε / 2)) (fixed a) = ε / 2 := by
      simp [fixed, Prod.dist_eq, abs_of_pos hε, le_of_lt (half_pos hε)]
    linarith
  · intro p
    exact sq_nonneg p.1
  · intro p h hh0 hh1
    change (p.1 + h * (-p.1)) ^ 2 ≤ p.1 ^ 2
    have hsub : p.1 ^ 2 - (p.1 + h * (-p.1)) ^ 2 = h * (2 - h) * p.1 ^ 2 := by ring
    have hnn : 0 ≤ h * (2 - h) * p.1 ^ 2 :=
      mul_nonneg (mul_nonneg hh0 (by linarith)) (sq_nonneg p.1)
    linarith
  · intro t
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
    have h4 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  · intro t
    have h1 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
    have h4 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
    simpa [F, y] using h1.prodMk (h2.prodMk (h3.prodMk h4))
  · intro t
    simp [V, y]
  · intro t
    exact sq_pos_of_pos (Real.exp_pos (-t))
  · have hdist : (fun t : ℝ => dist (x t) (y t)) = fun t : ℝ => Real.exp (-t) := by
      funext t
      simp [x, y, Prod.dist_eq, abs_of_pos (Real.exp_pos (-t)),
        le_of_lt (Real.exp_pos (-t))]
    rw [hdist]
    exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  · rintro ⟨p, hp⟩
    have h2 : Tendsto (fun t : ℝ => t) atTop (nhds p.2.1) := by
      have hcont : Continuous (fun q : Space => q.2.1) :=
        continuous_fst.comp continuous_snd
      exact (hcont.tendsto p).comp hp
    rw [Metric.tendsto_atTop] at h2
    obtain ⟨N, hN⟩ := h2 1 zero_lt_one
    have hlt := hN (max N (p.2.1 + 2)) (le_max_left _ _)
    rw [Real.dist_eq] at hlt
    have hge : p.2.1 + 2 ≤ max N (p.2.1 + 2) := le_max_right _ _
    have habs : 2 ≤ |max N (p.2.1 + 2) - p.2.1| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    linarith
  · refine ⟨0, 1, ?_⟩
    intro h
    have h2 := congrArg (fun q : Space => q.2.1) h
    norm_num [y] at h2

/-! ## Core ODE and calculus helpers -/

private lemma continuousOn_Ici_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x x' : ℝ → E} (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (x' t) t) :
    ContinuousOn x (Ici 0) :=
  fun t ht => (hx t ht).continuousAt.continuousWithinAt

private lemma hasDerivAt_comp_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : E → ℝ} {g : E → E} {x : ℝ → E} {v : E} {t : ℝ}
    (hV : HasFDerivAt V (innerSL ℝ (g (x t))) (x t))
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => V (x s)) (@inner ℝ E _ (g (x t)) v) t :=
  hV.comp_hasDerivAt t hx

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {φ φ' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (φ' t) t)
    (hnonpos : ∀ t : ℝ, 0 ≤ t → φ' t ≤ 0) :
    AntitoneOn φ (Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · exact continuousOn_Ici_of_hasDerivAt hφ
  · intro t ht
    exact (hφ t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have h0 : 0 ≤ t := interior_subset ht
    rw [(hφ t h0).deriv]
    exact hnonpos t h0

private lemma antitone_ge_and_tendsto {φ : ℝ → ℝ} {L : ℝ}
    (hanti : AntitoneOn φ (Ici 0))
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ |φ t - L| < ε) :
    (∀ t : ℝ, 0 ≤ t → L ≤ φ t) ∧ Tendsto φ atTop (nhds L) := by
  have hge : ∀ t : ℝ, 0 ≤ t → L ≤ φ t := by
    intro t ht
    by_contra hlt
    push Not at hlt
    let ε := (L - φ t) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨s, hts, hs⟩ := hsub ε hε t
    have hs0 : 0 ≤ s := le_trans ht hts
    have hφs : φ s ≤ φ t := hanti ht hs0 hts
    rw [abs_lt] at hs
    dsimp only [ε] at hs
    linarith
  refine ⟨hge, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t₀, ht₀0, ht₀⟩ := hsub ε hε 0
  refine ⟨t₀, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans ht₀0 ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge t ht0))]
  have hle : φ t ≤ φ t₀ := hanti ht₀0 ht0 ht
  rw [abs_lt] at ht₀
  linarith

private lemma real_sub_le_of_deriv_le {φ φ' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hcont : ContinuousOn φ' (Icc a b))
    (hle : ∀ t ∈ Icc a b, φ' t ≤ C) :
    φ b - φ a ≤ C * (b - a) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hint : IntervalIntegrable φ' volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hφ t (hu ▸ ht)) hint
  rw [← hftc]
  have hmono := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const hle
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono

private lemma real_sub_ge_of_deriv_ge {φ φ' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hcont : ContinuousOn φ' (Icc a b))
    (hge : ∀ t ∈ Icc a b, C ≤ φ' t) :
    C * (b - a) ≤ φ b - φ a := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hint : IntervalIntegrable φ' volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hφ t (hu ▸ ht)) hint
  rw [← hftc]
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint hge
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono

private lemma norm_sub_le_of_deriv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x x' : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (x' t) t)
    (hcont : ContinuousOn x' (Icc a b))
    (hle : ∀ t ∈ Icc a b, ‖x' t‖ ≤ M) :
    ‖x b - x a‖ ≤ M * (b - a) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hint : IntervalIntegrable x' volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hx t (hu ▸ ht)) hint
  rw [← hftc]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
    (f := x') (fun t ht => hle t (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at ht)))
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using hbound

private lemma stay_in_closedBall_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {x : ℝ → E} {x₀ : E} {t₀ δ M : ℝ}
    (hf : Continuous f) (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (ht₀ : 0 ≤ t₀) (hδ : 0 < δ) (hM : 0 < M)
    (hinit : dist (x t₀) x₀ < δ / 2)
    (hfM : ∀ p ∈ closedBall x₀ δ, ‖f p‖ ≤ M) :
    ∀ t ∈ Icc t₀ (t₀ + δ / (2 * M)), x t ∈ closedBall x₀ δ := by
  let τ := δ / (2 * M)
  change ∀ t ∈ Icc t₀ (t₀ + τ), x t ∈ closedBall x₀ δ
  have hτ : 0 < τ := div_pos hδ (by positivity)
  by_contra hnot
  push Not at hnot
  obtain ⟨t₁, ht₁_mem, ht₁_out⟩ := hnot
  rw [mem_closedBall, not_le] at ht₁_out
  let A : Set ℝ := {t ∈ Icc t₀ (t₀ + τ) | δ ≤ dist (x t) x₀}
  have hA_ne : A.Nonempty := ⟨t₁, ht₁_mem, ht₁_out.le⟩
  have hA_bdd : BddBelow A := ⟨t₀, fun t ht => ht.1.1⟩
  let S := sInf A
  have hS_ge : t₀ ≤ S := le_csInf hA_ne (fun t ht => ht.1.1)
  have hS_le : S ≤ t₀ + τ := (csInf_le hA_bdd ⟨ht₁_mem, ht₁_out.le⟩).trans ht₁_mem.2
  have hS0 : 0 ≤ S := le_trans ht₀ hS_ge
  have hx_cont : ContinuousOn x (Ici 0) := continuousOn_Ici_of_hasDerivAt hx
  have hA_closed_in : ∀ t ∈ Icc t₀ (t₀ + τ), t < S → dist (x t) x₀ < δ := by
    intro t ht hlt
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (csInf_le hA_bdd ⟨ht, hge⟩) hlt
  have hS_dist_ge : δ ≤ dist (x S) x₀ := by
    by_contra hlt
    push Not at hlt
    have hcontAt : ContinuousAt (fun t => dist (x t) x₀) S :=
      (continuous_id.dist continuous_const).continuousAt.comp (hx S hS0).continuousAt
    have hnhds : ∀ᶠ t in nhds S, dist (x t) x₀ < δ :=
      hcontAt.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨r, hr, hr_ball⟩ := hnhds
    have hlt_S : S < S + r / 2 := by linarith
    obtain ⟨t, htA, ht_lt⟩ := exists_lt_of_csInf_lt hA_ne hlt_S
    have ht_ge : S ≤ t := csInf_le hA_bdd htA
    have hdist_t : dist t S < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]
      linarith
    exact not_lt_of_ge htA.2 (hr_ball hdist_t)
  have hS_gt : t₀ < S := by
    rcases eq_or_lt_of_le hS_ge with hEq | hlt
    · rw [← hEq] at hS_dist_ge; linarith
    · exact hlt
  have hball_on : ∀ t ∈ Icc t₀ S, x t ∈ closedBall x₀ δ := by
    intro t ht
    rw [mem_closedBall]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · by_contra hgt
      push Not at hgt
      have hcontAt : ContinuousAt (fun t => dist (x t) x₀) S :=
        (continuous_id.dist continuous_const).continuousAt.comp (hx S hS0).continuousAt
      have hnhds : ∀ᶠ u in nhds S, δ < dist (x u) x₀ :=
        hcontAt.eventually (Ioi_mem_nhds hgt)
      rw [Metric.eventually_nhds_iff] at hnhds
      obtain ⟨r, hr, hr_ball⟩ := hnhds
      let u := max t₀ (S - r / 2)
      have hu_lt : u < S := max_lt hS_gt (by linarith)
      have hu_mem : u ∈ Icc t₀ (t₀ + τ) := ⟨le_max_left _ _, le_trans hu_lt.le hS_le⟩
      have hu_dist : dist u S < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
        have : S - r / 2 ≤ u := le_max_right _ _
        linarith
      exact not_lt_of_ge (hA_closed_in u hu_mem hu_lt).le (hr_ball hu_dist)
    · exact (hA_closed_in t ⟨ht.1, le_trans ht.2 hS_le⟩ hlt).le
  have hfx_cont : ContinuousOn (fun t => f (x t)) (Icc t₀ S) :=
    hf.comp_continuousOn (hx_cont.mono (fun t ht => le_trans ht₀ ht.1))
  have hmove : ‖x S - x t₀‖ ≤ M * (S - t₀) :=
    norm_sub_le_of_deriv_norm_le hS_ge
      (fun t ht => hx t (le_trans ht₀ ht.1)) hfx_cont
      (fun t ht => hfM (x t) (hball_on t ht))
  have hMtau : M * (S - t₀) ≤ δ / 2 := by
    have h1 : M * (S - t₀) ≤ M * τ := mul_le_mul_of_nonneg_left (by linarith) hM.le
    have h2 : M * τ = δ / 2 := by
      dsimp only [τ]
      field_simp
    linarith
  have htri : dist (x S) x₀ ≤ dist (x S) (x t₀) + dist (x t₀) x₀ := dist_triangle _ _ _
  rw [← dist_eq_norm] at hmove
  linarith

private lemma eq_zero_of_tendsto_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {x : ℝ → E} {x₀ : E}
    (hf : Continuous f) (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (htend : Tendsto x atTop (nhds x₀)) :
    f x₀ = 0 := by
  by_contra hne
  have hpos : 0 < ‖f x₀‖ := norm_pos_iff.mpr hne
  have hfx : Tendsto (fun t => f (x t)) atTop (nhds (f x₀)) :=
    (hf.tendsto x₀).comp htend
  rw [Metric.tendsto_atTop] at hfx htend
  obtain ⟨T₁, hT₁⟩ := hfx (‖f x₀‖ / 4) (by linarith)
  obtain ⟨T₂, hT₂⟩ := htend (‖f x₀‖ / 4) (by linarith)
  let T := max (max T₁ T₂) 0
  have hT0 : 0 ≤ T := le_max_right _ _
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT2 : T₂ ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hx_cont : ContinuousOn x (Ici 0) := continuousOn_Ici_of_hasDerivAt hx
  have hftc : ∫ t in T..(T + 1), (f (x t) - f x₀) = (x (T + 1) - x T) - f x₀ := by
    have hint_fx : IntervalIntegrable (fun t => f (x t)) volume T (T + 1) :=
      (hf.comp_continuousOn (hx_cont.mono (fun t ht => le_trans hT0 ht.1))).intervalIntegrable_of_Icc (by linarith)
    have h1 : ∫ t in T..(T + 1), f (x t) = x (T + 1) - x T :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hx t (by rw [uIcc_of_le (by linarith)] at ht; linarith [ht.1])) hint_fx
    have h2 : ∫ _t in T..(T + 1), f x₀ = f x₀ := by
      simp [intervalIntegral.integral_const]
    have hsub := intervalIntegral.integral_sub (f := fun t => f (x t)) (g := fun _ => f x₀)
      hint_fx intervalIntegrable_const
    rw [hsub, h1, h2]
  have hint_bound : ‖(x (T + 1) - x T) - f x₀‖ ≤ ‖f x₀‖ / 4 := by
    rw [← hftc]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + 1)
      (C := ‖f x₀‖ / 4) (f := fun t => f (x t) - f x₀) (fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        have := hT₁ t (le_trans hT1 ht.1.le)
        rw [dist_eq_norm] at this
        exact this.le)
    simpa using hb
  have hdiff_bound : ‖x (T + 1) - x T‖ < ‖f x₀‖ / 2 := by
    have h1 := hT₂ (T + 1) (by linarith)
    have h2 := hT₂ T hT2
    have htri := dist_triangle (x (T + 1)) x₀ (x T)
    rw [dist_comm x₀ (x T), dist_eq_norm] at htri
    linarith
  have htri2 : ‖f x₀‖ ≤ ‖x (T + 1) - x T‖ + ‖(x (T + 1) - x T) - f x₀‖ := by
    have := norm_sub_le (x (T + 1) - x T) ((x (T + 1) - x T) - f x₀)
    simpa using this
  linarith

private lemma exists_omegaLimitPt_of_bounded {n : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ R) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), IsOmegaLimitPt x x₀ := by
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0)) :=
    isCompact_closedBall 0 (max R 0)
  have hmem : ∀ k : ℕ, x (k : ℝ) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0) := by
    intro k
    rw [mem_closedBall, dist_zero_right]
    exact le_trans (hbdd (k : ℝ) (Nat.cast_nonneg k)) (le_max_left R 0)
  obtain ⟨x₀, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem
  refine ⟨x₀, fun ε hε T => ?_⟩
  rw [Metric.tendsto_atTop] at hφ_tend
  obtain ⟨N, hN⟩ := hφ_tend ε hε
  set k := max N (Nat.ceil (max T 0))
  refine ⟨(φ k : ℝ), ?_, hN k (le_max_left _ _)⟩
  have h1 : k ≤ φ k := hφ_mono.id_le k
  have h2 : max T 0 ≤ (k : ℝ) :=
    le_trans (Nat.le_ceil (max T 0)) (by exact_mod_cast le_max_right N (Nat.ceil (max T 0)))
  have h3 : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast h1
  linarith [le_max_left T 0]

private lemma tendsto_of_bounded_unique_omega {n : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {p₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hbdd : ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ R)
    (huniq : ∀ x₀, IsOmegaLimitPt x x₀ → x₀ = p₀) :
    Tendsto x atTop (nhds p₀) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have hex : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ t ∧ ε ≤ dist (x t) p₀ :=
    fun k => hbad (k : ℝ)
  choose t ht_ge ht_dist using hex
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0)) :=
    isCompact_closedBall 0 (max R 0)
  have hmem : ∀ k : ℕ, x (t k) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0) := by
    intro k
    rw [mem_closedBall, dist_zero_right]
    exact le_trans (hbdd (t k) (le_trans (Nat.cast_nonneg k) (ht_ge k))) (le_max_left R 0)
  obtain ⟨x₀, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem
  have hom : IsOmegaLimitPt x x₀ := by
    intro δ hδ T
    rw [Metric.tendsto_atTop] at hφ_tend
    obtain ⟨N, hN⟩ := hφ_tend δ hδ
    set k := max N (Nat.ceil (max T 0))
    refine ⟨t (φ k), ?_, hN k (le_max_left _ _)⟩
    have h1 : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
    have h2 : max T 0 ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil (max T 0)) (by exact_mod_cast le_max_right N (Nat.ceil (max T 0)))
    linarith [le_max_left T 0, ht_ge (φ k)]
  have heq : x₀ = p₀ := huniq x₀ hom
  subst heq
  rw [Metric.tendsto_atTop] at hφ_tend
  obtain ⟨N, hN⟩ := hφ_tend ε hε
  exact not_lt_of_ge (ht_dist (φ N)) (hN N le_rfl)

/-! ## Part 3. Generalized Krasovsky-LaSalle and Bruck-Opial dissipative convergence -/

private lemma krasovsky_omega_limit {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hV : ∀ p, HasFDerivAt V (innerSL ℝ (g p)) p)
    (hF : ∀ p, HasFDerivAt F (innerSL ℝ (h p)) p)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t)
    (hVle : ∀ p, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) ≤ 0)
    (hbarrier : ∀ p, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) = 0 → f p ≠ 0 →
      F p = 0 ∧ @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h p) (f p) ≠ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hom : IsOmegaLimitPt x x₀) :
    f x₀ = 0 := by
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun p => (hV p).continuousAt
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun p => (hF p).continuousAt
  have hVx_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => V (x s)) (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g (x t)) (f (x t))) t :=
    fun t ht => hasDerivAt_comp_innerSL (hV (x t)) (hx t ht)
  have hVx_anti : AntitoneOn (fun s => V (x s)) (Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hVx_deriv (fun t _ => hVle (x t))
  have hVx_sub : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ |V (x t) - V x₀| < ε := by
    intro ε hε T
    have hcontAt : ContinuousAt V x₀ := hV_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcontAt
    obtain ⟨δ, hδ, hδV⟩ := hcontAt ε hε
    obtain ⟨t, htT, htδ⟩ := hom δ hδ T
    refine ⟨t, htT, ?_⟩
    simpa [Real.dist_eq] using hδV htδ
  obtain ⟨hVx_ge, hVx_tend⟩ := antitone_ge_and_tendsto hVx_anti hVx_sub
  have hx_cont : ContinuousOn x (Ici 0) := continuousOn_Ici_of_hasDerivAt hx
  have hgf_cont : Continuous (fun p => @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p)) :=
    hg.inner hf
  have hhf_cont : Continuous (fun p => @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h p) (f p)) :=
    hh.inner hf
  by_contra hfx₀
  rcases lt_or_eq_of_le (hVle x₀) with hneg | hzero
  · let η := -@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g x₀) (f x₀) / 2
    have hη : 0 < η := by dsimp only [η]; linarith
    let M := ‖f x₀‖ + 1
    have hM : 0 < M := by dsimp only [M]; positivity
    have hnhds1 : ∀ᶠ p in nhds x₀, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) < -η :=
      hgf_cont.continuousAt.eventually (Iio_mem_nhds (by dsimp only [η]; linarith))
    have hnhds2 : ∀ᶠ p in nhds x₀, ‖f p‖ < M :=
      (continuous_norm.comp hf).continuousAt.eventually (Iio_mem_nhds (by dsimp only [Function.comp_apply, M]; linarith))
    rw [Metric.eventually_nhds_iff] at hnhds1 hnhds2
    obtain ⟨δ₁, hδ₁, h1⟩ := hnhds1
    obtain ⟨δ₂, hδ₂, h2⟩ := hnhds2
    let δ := min δ₁ δ₂ / 2
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hball_gf : ∀ p ∈ closedBall x₀ δ, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) ≤ -η := by
      intro p hp
      rw [mem_closedBall] at hp
      exact (h1 (lt_of_le_of_lt hp (by dsimp only [δ]; linarith [min_le_left δ₁ δ₂]))).le
    have hball_f : ∀ p ∈ closedBall x₀ δ, ‖f p‖ ≤ M := by
      intro p hp
      rw [mem_closedBall] at hp
      exact (h2 (lt_of_le_of_lt hp (by dsimp only [δ]; linarith [min_le_right δ₁ δ₂]))).le
    let τ := δ / (2 * M)
    have hτ : 0 < τ := div_pos hδ (by positivity)
    rw [Metric.tendsto_atTop] at hVx_tend
    obtain ⟨T, hT⟩ := hVx_tend (η * τ / 2) (by positivity)
    obtain ⟨t₀, ht₀, hinit⟩ := hom (δ / 2) (half_pos hδ) (max T 0)
    have ht₀0 : 0 ≤ t₀ := le_trans (le_max_right T 0) ht₀
    have ht₀T : T ≤ t₀ := le_trans (le_max_left T 0) ht₀
    have hstay := stay_in_closedBall_of_bound hf hx ht₀0 hδ hM hinit hball_f
    have hdrop : V (x (t₀ + τ)) - V (x t₀) ≤ (-η) * ((t₀ + τ) - t₀) :=
      real_sub_le_of_deriv_le (by linarith)
        (fun t ht => hVx_deriv t (le_trans ht₀0 ht.1))
        (hgf_cont.comp_continuousOn (hx_cont.mono (fun t ht => le_trans ht₀0 ht.1)))
        (fun t ht => hball_gf (x t) (hstay t ht))
    have hge_end : V x₀ ≤ V (x (t₀ + τ)) := hVx_ge (t₀ + τ) (by linarith)
    have hclose := hT t₀ ht₀T
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hVx_ge t₀ ht₀0))] at hclose
    have hcalc : (-η) * ((t₀ + τ) - t₀) = -(η * τ) := by ring
    have hpos_ητ : 0 < η * τ := mul_pos hη hτ
    linarith
  · obtain ⟨hFx₀, hhf_ne⟩ := hbarrier x₀ hzero hfx₀
    let σ : ℝ := if 0 < @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h x₀) (f x₀) then 1 else -1
    have hσ_pos : 0 < σ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h x₀) (f x₀) := by
      dsimp only [σ]
      split_ifs with hpos
      · linarith
      · push Not at hpos
        have hlt : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h x₀) (f x₀) < 0 :=
          lt_of_le_of_ne hpos hhf_ne
        linarith
    let η := (σ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h x₀) (f x₀)) / 2
    have hη : 0 < η := half_pos hσ_pos
    let M := ‖f x₀‖ + 1
    have hM : 0 < M := by dsimp only [M]; positivity
    have hnhds1 : ∀ᶠ p in nhds x₀, η < σ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h p) (f p) :=
      (continuous_const.mul hhf_cont).continuousAt.eventually (Ioi_mem_nhds (by dsimp only [Pi.mul_apply, η]; linarith))
    have hnhds2 : ∀ᶠ p in nhds x₀, ‖f p‖ < M :=
      (continuous_norm.comp hf).continuousAt.eventually (Iio_mem_nhds (by dsimp only [Function.comp_apply, M]; linarith))
    have hnhds3 : ∀ᶠ p in nhds x₀, f p ≠ 0 :=
      hf.continuousAt.eventually (isOpen_ne.mem_nhds hfx₀)
    rw [Metric.eventually_nhds_iff] at hnhds1 hnhds2 hnhds3
    obtain ⟨δ₁, hδ₁, h1⟩ := hnhds1
    obtain ⟨δ₂, hδ₂, h2⟩ := hnhds2
    obtain ⟨δ₃, hδ₃, h3⟩ := hnhds3
    let δ := min (min δ₁ δ₂) δ₃ / 2
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hball_hf : ∀ p ∈ closedBall x₀ δ, η ≤ σ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h p) (f p) := by
      intro p hp
      rw [mem_closedBall] at hp
      exact (h1 (lt_of_le_of_lt hp (by dsimp only [δ]; linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_left δ₁ δ₂]))).le
    have hball_f : ∀ p ∈ closedBall x₀ δ, ‖f p‖ ≤ M := by
      intro p hp
      rw [mem_closedBall] at hp
      exact (h2 (lt_of_le_of_lt hp (by dsimp only [δ]; linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_right δ₁ δ₂]))).le
    have hball_ne : ∀ p ∈ closedBall x₀ δ, f p ≠ 0 := by
      intro p hp
      rw [mem_closedBall] at hp
      exact h3 (lt_of_le_of_lt hp (by dsimp only [δ]; linarith [min_le_right (min δ₁ δ₂) δ₃]))
    let τ := δ / (2 * M)
    have hτ : 0 < τ := div_pos hδ (by positivity)
    let C : Set (EuclideanSpace ℝ (Fin n)) := closedBall x₀ δ ∩ {p | η * τ / 8 ≤ σ * F p}
    have hC_comp : IsCompact C := by
      refine (isCompact_closedBall x₀ δ).inter_right ?_
      exact isClosed_le continuous_const (continuous_const.mul hF_cont)
    have hC_neg : ∀ p ∈ C, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) < 0 := by
      intro p hp
      refine lt_of_le_of_ne (hVle p) ?_
      intro hzer
      have hFp : F p = 0 := (hbarrier p hzer (hball_ne p hp.1)).1
      have hge : η * τ / 8 ≤ σ * F p := hp.2
      rw [hFp, mul_zero] at hge
      have : 0 < η * τ / 8 := by positivity
      linarith
    have hex_γ : ∃ γ : ℝ, 0 < γ ∧ ∀ p ∈ C, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) ≤ -γ := by
      by_cases hne : C.Nonempty
      · obtain ⟨pmax, hpmax_mem, hpmax⟩ := hC_comp.exists_isMaxOn hne hgf_cont.continuousOn
        refine ⟨-@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g pmax) (f pmax),
          neg_pos.mpr (hC_neg pmax hpmax_mem), fun p hp => ?_⟩
        have hle : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) ≤
            @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g pmax) (f pmax) := hpmax hp
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun p hp => by rw [hne] at hp; exact False.elim hp⟩
    obtain ⟨γ, hγ, hC_le⟩ := hex_γ
    have hF_nhds : ∀ᶠ p in nhds x₀, |σ * F p| < η * τ / 8 := by
      have h0 : |σ * F x₀| = 0 := by simp [hFx₀]
      have hcont : Continuous (fun p => |σ * F p|) := (continuous_const.mul hF_cont).abs
      exact hcont.continuousAt.eventually (Iio_mem_nhds (by dsimp only; rw [h0]; positivity))
    rw [Metric.eventually_nhds_iff] at hF_nhds
    obtain ⟨δF, hδF, hδF_spec⟩ := hF_nhds
    let δ₀ := min (δ / 2) δF
    have hδ₀ : 0 < δ₀ := lt_min (half_pos hδ) hδF
    rw [Metric.tendsto_atTop] at hVx_tend
    obtain ⟨T, hT⟩ := hVx_tend (γ * τ / 4) (by positivity)
    obtain ⟨t₀, ht₀, hinit⟩ := hom δ₀ hδ₀ (max T 0)
    have ht₀0 : 0 ≤ t₀ := le_trans (le_max_right T 0) ht₀
    have ht₀T : T ≤ t₀ := le_trans (le_max_left T 0) ht₀
    have hinit_half : dist (x t₀) x₀ < δ / 2 := lt_of_lt_of_le hinit (min_le_left _ _)
    have hinit_F : |σ * F (x t₀)| < η * τ / 8 := hδF_spec (lt_of_lt_of_le hinit (min_le_right _ _))
    have hstay := stay_in_closedBall_of_bound hf hx ht₀0 hδ hM hinit_half hball_f
    have hFx_deriv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s => σ * F (x s))
          (σ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h (x t)) (f (x t))) t :=
      fun t ht => (hasDerivAt_comp_innerSL (hF (x t)) (hx t ht)).const_mul σ
    have hmemC : ∀ t ∈ Icc (t₀ + τ / 2) (t₀ + τ), x t ∈ C := by
      intro t ht
      have ht_all : t ∈ Icc t₀ (t₀ + τ) := ⟨by linarith [ht.1], ht.2⟩
      refine ⟨hstay t ht_all, ?_⟩
      have hinc : η * (t - t₀) ≤ σ * F (x t) - σ * F (x t₀) :=
        real_sub_ge_of_deriv_ge ht_all.1
          (fun s hs => hFx_deriv s (le_trans ht₀0 hs.1))
          ((continuous_const.mul hhf_cont).comp_continuousOn
            (hx_cont.mono (fun s hs => le_trans ht₀0 hs.1)))
          (fun s hs => hball_hf (x s) (hstay s ⟨hs.1, le_trans hs.2 ht.2⟩))
      rw [abs_lt] at hinit_F
      have ht_lb : τ / 2 ≤ t - t₀ := by linarith [ht.1]
      have h1 : η * (τ / 2) ≤ η * (t - t₀) := mul_le_mul_of_nonneg_left ht_lb hη.le
      have h2 : η * (τ / 2) = η * τ / 2 := by ring
      have hpos_ητ : 0 < η * τ := mul_pos hη hτ
      change η * τ / 8 ≤ σ * F (x t)
      linarith
    have hdrop2 : V (x (t₀ + τ)) - V (x (t₀ + τ / 2)) ≤ (-γ) * ((t₀ + τ) - (t₀ + τ / 2)) :=
      real_sub_le_of_deriv_le (by linarith)
        (fun t ht => hVx_deriv t (by linarith [ht.1]))
        (hgf_cont.comp_continuousOn (hx_cont.mono (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))))
        (fun t ht => hC_le (x t) (hmemC t ht))
    have hdrop2' : V (x (t₀ + τ)) - V (x (t₀ + τ / 2)) ≤ -(γ * τ / 2) := by
      have hcalc : (-γ) * ((t₀ + τ) - (t₀ + τ / 2)) = -(γ * τ / 2) := by ring
      linarith
    have hanti_mid : V (x (t₀ + τ / 2)) ≤ V (x t₀) :=
      hVx_anti ht₀0 (Set.mem_Ici.mpr (by linarith)) (by linarith)
    have hge_end : V x₀ ≤ V (x (t₀ + τ)) := hVx_ge (t₀ + τ) (by linarith)
    have hclose := hT t₀ ht₀T
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hVx_ge t₀ ht₀0))] at hclose
    have hpos_γτ : 0 < γ * τ := mul_pos hγ hτ
    linarith

private lemma part3_krasovsky_dissipative :
    ∀ (n : ℕ)
      (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (V : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (F : EuclideanSpace ℝ (Fin n) → ℝ)
      (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (x : ℝ → EuclideanSpace ℝ (Fin n)),
      Continuous f → Continuous g → Continuous h →
      (∀ p, HasFDerivAt V (innerSL ℝ (g p)) p) →
      (∀ p, HasFDerivAt F (innerSL ℝ (h p)) p) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t) →
      (∀ p, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) ≤ 0) →
      (∀ p, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) = 0 → f p ≠ 0 →
        F p = 0 ∧ @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (h p) (f p) ≠ 0) →
      (∀ x₀, IsOmegaLimitPt x x₀ → f x₀ = 0) ∧
      (∀ (p₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ),
        (∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ R) →
        (∀ p, f p = 0 → p = p₀) →
        Tendsto x atTop (nhds p₀)) ∧
      ((∃ p₀, f p₀ = 0) →
        (∀ p, f p = 0 → ∀ y, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (f y) (y - p) ≤ 0) →
        ∃ x₀ : EuclideanSpace ℝ (Fin n),
          f x₀ = 0 ∧ Tendsto x atTop (nhds x₀)) := by
  intro n f V g F h x hf hg hh hV hF hx hVle hbarrier
  have hom_eq : ∀ x₀, IsOmegaLimitPt x x₀ → f x₀ = 0 :=
    fun x₀ hom => krasovsky_omega_limit f V g F h x hf hg hh hV hF hx hVle hbarrier x₀ hom
  refine ⟨hom_eq, ?_, ?_⟩
  · intro p₀ R hbdd huniq
    exact tendsto_of_bounded_unique_omega hbdd (fun x₀ hom => huniq x₀ (hom_eq x₀ hom))
  · rintro ⟨p₀, hp₀⟩ hdiss
    have hnorm_anti : ∀ p : EuclideanSpace ℝ (Fin n), f p = 0 →
        AntitoneOn (fun t => ‖x t - p‖ ^ 2) (Ici 0) := by
      intro p hp
      apply antitoneOn_Ici_of_hasDerivAt_nonpos
        (φ' := fun t => 2 * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (f (x t)) (x t - p))
      · intro t ht
        have hsub : HasDerivAt (fun s => x s - p) (f (x t)) t := (hx t ht).sub_const p
        have hsq : HasDerivAt (fun s => @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (x s - p) (x s - p))
            (@inner ℝ (EuclideanSpace ℝ (Fin n)) _ (x t - p) (f (x t)) +
             @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (f (x t)) (x t - p)) t :=
          hsub.inner ℝ hsub
        have heq_fun : (fun s => @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (x s - p) (x s - p)) =
            (fun s => ‖x s - p‖ ^ 2) := by
          funext s; exact real_inner_self_eq_norm_sq (x s - p)
        rw [heq_fun, real_inner_comm (x t - p) (f (x t)), ← two_mul] at hsq
        convert hsq using 1
        rw [real_inner_comm]
      · intro t _
        have := hdiss p hp (x t)
        linarith
    have hbdd : ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ ‖x 0 - p₀‖ + ‖p₀‖ := by
      intro t ht
      have hsq : ‖x t - p₀‖ ^ 2 ≤ ‖x 0 - p₀‖ ^ 2 := hnorm_anti p₀ hp₀ (Set.mem_Ici.mpr le_rfl) ht ht
      have hle : ‖x t - p₀‖ ≤ ‖x 0 - p₀‖ := by
        nlinarith [norm_nonneg (x t - p₀), norm_nonneg (x 0 - p₀)]
      have htri : ‖x t‖ ≤ ‖x t - p₀‖ + ‖p₀‖ := by
        have := norm_add_le (x t - p₀) p₀
        simpa using this
      linarith
    obtain ⟨x₀, hom⟩ := exists_omegaLimitPt_of_bounded hbdd
    have hfx₀ : f x₀ = 0 := hom_eq x₀ hom
    refine ⟨x₀, hfx₀, ?_⟩
    have hsub : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ |‖x t - x₀‖ ^ 2 - 0| < ε := by
      intro ε hε T
      obtain ⟨t, htT, htd⟩ := hom (Real.sqrt ε) (Real.sqrt_pos.mpr hε) T
      refine ⟨t, htT, ?_⟩
      rw [sub_zero, abs_of_nonneg (sq_nonneg _)]
      rw [dist_eq_norm] at htd
      have hsq : ‖x t - x₀‖ ^ 2 < (Real.sqrt ε) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (x t - x₀), Real.sqrt_pos.mpr hε]) htd
      rwa [Real.sq_sqrt hε.le] at hsq
    have htend_sq : Tendsto (fun t => ‖x t - x₀‖ ^ 2) atTop (nhds 0) :=
      (antitone_ge_and_tendsto (hnorm_anti x₀ hfx₀) hsub).2
    rw [Metric.tendsto_atTop] at htend_sq ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := htend_sq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨T, fun t ht => ?_⟩
    have h1 := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x t - x₀)]

/-! ## Part 2. Łojasiewicz-Absil-Mahony-Andrews angle convergence theorem -/

private lemma part2a_hilbert :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : E → E) (V : E → ℝ) (g : E → E) (x : ℝ → E) (x₀ : E) (α : ℝ),
      Continuous f → Continuous g →
      (∀ p : E, HasFDerivAt V (innerSL ℝ (g p)) p) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t) →
      0 < α →
      (∀ p : E, @inner ℝ E _ (g p) (f p) ≤ -α * ‖g p‖ * ‖f p‖) →
      (∀ p : E, g p = 0 → f p = 0) →
      IsOmegaLimitPt x x₀ →
      HasLojasiewiczAt V g x₀ →
      Tendsto x atTop (nhds x₀) ∧ f x₀ = 0 := by
  intro E _ _ _ f V g x x₀ α hf hg hV hx hα hangle hstat hom hloj
  obtain ⟨c, θ, ρ, hc, hθ0, hθ1, hρ, hloj_ineq⟩ := hloj
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun p => (hV p).continuousAt
  have hx_cont : ContinuousOn x (Ici 0) := continuousOn_Ici_of_hasDerivAt hx
  have hgf_cont : Continuous (fun p => @inner ℝ E _ (g p) (f p)) := hg.inner hf
  let h : ℝ → ℝ := fun t => V (x t) - V x₀
  have hh_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt h (@inner ℝ E _ (g (x t)) (f (x t))) t :=
    fun t ht => (hasDerivAt_comp_innerSL (hV (x t)) (hx t ht)).sub_const (V x₀)
  have hh_nonpos : ∀ t : ℝ, 0 ≤ t → @inner ℝ E _ (g (x t)) (f (x t)) ≤ 0 := by
    intro t _
    have h1 := hangle (x t)
    have h2 : 0 ≤ α * ‖g (x t)‖ * ‖f (x t)‖ := by positivity
    linarith
  have hh_anti : AntitoneOn h (Ici 0) :=
    antitoneOn_Ici_of_hasDerivAt_nonpos hh_deriv hh_nonpos
  have hh_sub : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ |h t - 0| < ε := by
    intro ε hε T
    have hcontAt : ContinuousAt V x₀ := hV_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcontAt
    obtain ⟨δ, hδ, hδV⟩ := hcontAt ε hε
    obtain ⟨t, htT, htδ⟩ := hom δ hδ T
    refine ⟨t, htT, ?_⟩
    simpa [h, Real.dist_eq] using hδV htδ
  obtain ⟨hh_ge, hh_tend⟩ := antitone_ge_and_tendsto hh_anti hh_sub
  by_cases hhit : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ h t₀ = 0
  · obtain ⟨t₀, ht₀0, ht₀z⟩ := hhit
    have hh_zero : ∀ t : ℝ, t₀ ≤ t → h t = 0 := by
      intro t ht
      have h1 : 0 ≤ h t := hh_ge t (le_trans ht₀0 ht)
      have h2 : h t ≤ h t₀ := hh_anti ht₀0 (le_trans ht₀0 ht) ht
      linarith
    have hfx_zero : ∀ t : ℝ, t₀ < t → f (x t) = 0 := by
      intro t ht
      have ht0 : 0 ≤ t := by linarith
      have hd0 : HasDerivAt h 0 t := by
        have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
        refine hconst.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact hh_zero s hs.le
      have hgf0 : @inner ℝ E _ (g (x t)) (f (x t)) = 0 := (hh_deriv t ht0).unique hd0
      have hmul : α * ‖g (x t)‖ * ‖f (x t)‖ ≤ 0 := by linarith [hangle (x t)]
      have hprod : ‖g (x t)‖ * ‖f (x t)‖ = 0 := by
        have hnn : 0 ≤ ‖g (x t)‖ * ‖f (x t)‖ := by positivity
        nlinarith
      rcases mul_eq_zero.mp hprod with hg0 | hf0
      · exact hstat (x t) (norm_eq_zero.mp hg0)
      · exact norm_eq_zero.mp hf0
    have hx_const : ∀ t : ℝ, t₀ + 1 ≤ t → x t = x (t₀ + 1) := by
      intro t ht
      have hftc : ∫ s in (t₀ + 1)..t, f (x s) = x t - x (t₀ + 1) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => hx s (by rw [uIcc_of_le ht] at hs; linarith [hs.1, ht₀0]))
          ((hf.comp_continuousOn (hx_cont.mono (fun s hs => Set.mem_Ici.mpr (by linarith [hs.1, ht₀0])))).intervalIntegrable_of_Icc ht)
      have hint0 : ∫ s in (t₀ + 1)..t, f (x s) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : E))]
        · simp
        · intro s hs
          rw [uIcc_of_le ht] at hs
          exact hfx_zero s (by linarith [hs.1])
      exact sub_eq_zero.mp (hftc.symm.trans hint0)
    have hx_eq : x (t₀ + 1) = x₀ := by
      by_contra hne
      have hd : 0 < dist (x (t₀ + 1)) x₀ := dist_pos.mpr hne
      obtain ⟨t, ht_ge, htd⟩ := hom (dist (x (t₀ + 1)) x₀) hd (t₀ + 1)
      rw [hx_const t ht_ge] at htd
      exact lt_irrefl _ htd
    have htend : Tendsto x atTop (nhds x₀) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop (t₀ + 1)] with t ht
      rw [hx_const t ht, hx_eq]
    exact ⟨htend, eq_zero_of_tendsto_hasDerivAt hf hx htend⟩
  · push Not at hhit
    have hh_pos : ∀ t : ℝ, 0 ≤ t → 0 < h t := fun t ht => lt_of_le_of_ne (hh_ge t ht) (Ne.symm (hhit t ht))
    let C := (α * c * (1 - θ))⁻¹
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have hC : 0 < C := inv_pos.mpr (by positivity)
    let ψ : ℝ → ℝ := fun t => C * (h t) ^ (1 - θ)
    let ψ' : ℝ → ℝ := fun t => (α * c)⁻¹ * (h t) ^ (-θ) * @inner ℝ E _ (g (x t)) (f (x t))
    have hψ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt ψ (ψ' t) t := by
      intro t ht
      have hrpow : HasDerivAt (fun u : ℝ => u ^ (1 - θ)) ((1 - θ) * (h t) ^ ((1 - θ) - 1)) (h t) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hh_pos t ht)))
      have hcomp := (hrpow.comp t (hh_deriv t ht)).const_mul C
      have hcoeff : C * ((1 - θ) * (h t) ^ ((1 - θ) - 1) * @inner ℝ E _ (g (x t)) (f (x t))) = ψ' t := by
        have hexp : (1 - θ) - 1 = -θ := by ring
        rw [hexp]
        dsimp only [ψ', C]
        have h1θ_ne : 1 - θ ≠ 0 := ne_of_gt h1θ
        have hα_ne : α ≠ 0 := ne_of_gt hα
        have hc_ne : c ≠ 0 := ne_of_gt hc
        field_simp
      rwa [hcoeff] at hcomp
    have hψ_pos : ∀ t : ℝ, 0 ≤ t → 0 < ψ t :=
      fun t ht => mul_pos hC (Real.rpow_pos_of_pos (hh_pos t ht) (1 - θ))
    have hψ_tend : Tendsto ψ atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => C * u ^ (1 - θ)) (nhds 0) (nhds (C * (0 : ℝ) ^ (1 - θ))) :=
        (continuous_const.mul (Real.continuous_rpow_const h1θ.le)).tendsto 0
      rw [Real.zero_rpow (ne_of_gt h1θ), mul_zero] at h1
      exact h1.comp hh_tend
    have hψ'_cont : ContinuousOn ψ' (Ici 0) := by
      have hh_cont : ContinuousOn h (Ici 0) :=
        (hV_cont.comp_continuousOn hx_cont).sub continuousOn_const
      have hrpow_cont : ContinuousOn (fun t => (h t) ^ (-θ)) (Ici 0) :=
        fun t ht => (Real.continuousAt_rpow_const (h t) (-θ) (Or.inl (ne_of_gt (hh_pos t ht)))).comp_continuousWithinAt (hh_cont t ht)
      exact (continuousOn_const.mul hrpow_cont).mul (hgf_cont.comp_continuousOn hx_cont)
    have hnorm_le_negψ' : ∀ t : ℝ, 0 ≤ t → dist (x t) x₀ < ρ → ‖f (x t)‖ ≤ -ψ' t := by
      intro t ht hdist
      have hlt : c * |V (x t) - V x₀| ^ θ ≤ ‖g (x t)‖ := hloj_ineq (x t) hdist
      have habs : |V (x t) - V x₀| = h t := abs_of_pos (hh_pos t ht)
      rw [habs] at hlt
      have h1 : α * c * (h t) ^ θ * ‖f (x t)‖ ≤ α * ‖g (x t)‖ * ‖f (x t)‖ := by
        have h2 : α * (c * (h t) ^ θ) ≤ α * ‖g (x t)‖ := mul_le_mul_of_nonneg_left hlt hα.le
        have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (f (x t)))
        linarith
      have h2 : α * c * (h t) ^ θ * ‖f (x t)‖ ≤ -@inner ℝ E _ (g (x t)) (f (x t)) := by
        linarith [hangle (x t)]
      have hpos_fac : 0 < α * c * (h t) ^ θ :=
        mul_pos (mul_pos hα hc) (Real.rpow_pos_of_pos (hh_pos t ht) θ)
      have h3 : ‖f (x t)‖ ≤ (α * c * (h t) ^ θ)⁻¹ * (-@inner ℝ E _ (g (x t)) (f (x t))) := by
        rw [inv_mul_eq_div, le_div_iff₀ hpos_fac]
        linarith
      have h4 : (α * c * (h t) ^ θ)⁻¹ * (-@inner ℝ E _ (g (x t)) (f (x t))) = -ψ' t := by
        dsimp only [ψ']
        rw [Real.rpow_neg (hh_pos t ht).le, mul_inv]
        ring
      rwa [h4] at h3
    have hlen_bound : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
        (∀ t ∈ Icc a b, dist (x t) x₀ ≤ ρ) →
        (∀ t ∈ Ico a b, dist (x t) x₀ < ρ) →
        ‖x b - x a‖ ≤ ψ a - ψ b := by
      intro a b ha hab _ hstrict
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · simp
      have hftc_x : ∫ t in a..b, f (x t) = x b - x a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hx t (by rw [uIcc_of_le hab] at ht; linarith [ht.1]))
          ((hf.comp_continuousOn (hx_cont.mono (fun t ht => le_trans ha ht.1))).intervalIntegrable_of_Icc hab)
      have hftc_ψ : ∫ t in a..b, (-ψ' t) = ψ a - ψ b := by
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => (hψ_deriv t (by rw [uIcc_of_le hab] at ht; linarith [ht.1])).neg)
          (hψ'_cont.neg.mono (fun t ht => le_trans ha ht.1) |>.intervalIntegrable_of_Icc hab)
        simp only [Pi.neg_apply] at h1
        linarith
      rw [← hftc_x, ← hftc_ψ]
      have hstep1 : ‖∫ t in a..b, f (x t)‖ ≤ ∫ t in a..b, ‖f (x t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      have hint_norm : IntervalIntegrable (fun t => ‖f (x t)‖) volume a b :=
        ((continuous_norm.comp hf).comp_continuousOn
          (hx_cont.mono (fun t ht => le_trans ha ht.1))).intervalIntegrable_of_Icc hab
      have hint_negψ' : IntervalIntegrable (fun t => -ψ' t) volume a b :=
        (hψ'_cont.neg.mono (fun t ht => le_trans ha ht.1)).intervalIntegrable_of_Icc hab
      have hle_pt : ∀ t ∈ Icc a b, ‖f (x t)‖ ≤ -ψ' t := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with htb | hlt
        · rw [htb]
          have hcont_l : ContinuousWithinAt (fun s => ‖f (x s)‖) (Iio b) b :=
            ((continuous_norm.comp hf).continuousAt.comp (hx b (le_trans ha hab)).continuousAt).continuousWithinAt
          have hcont_r : ContinuousWithinAt (fun s => -ψ' s) (Iio b) b := by
            have hpos_b : 0 < h b := hh_pos b (le_trans ha hab)
            have hhb : ContinuousAt h b :=
              ((hV_cont.continuousAt.comp (hx b (le_trans ha hab)).continuousAt).sub continuousAt_const)
            have hrb : ContinuousAt (fun s => (h s) ^ (-θ)) b :=
              (Real.continuousAt_rpow_const (h b) (-θ) (Or.inl (ne_of_gt hpos_b))).comp hhb
            have hgfb : ContinuousAt (fun s => @inner ℝ E _ (g (x s)) (f (x s))) b :=
              hgf_cont.continuousAt.comp (hx b (le_trans ha hab)).continuousAt
            exact ((continuousAt_const.mul hrb).mul hgfb).neg.continuousWithinAt
          have hge_ev : ∀ᶠ s in nhdsWithin b (Iio b), ‖f (x s)‖ ≤ -ψ' s := by
            filter_upwards [Ioo_mem_nhdsLT hab_lt] with s hs
            exact hnorm_le_negψ' s (le_trans ha hs.1.le) (hstrict s ⟨hs.1.le, hs.2⟩)
          exact le_of_tendsto_of_tendsto hcont_l hcont_r hge_ev
        · exact hnorm_le_negψ' t (le_trans ha ht.1) (hstrict t ⟨ht.1, hlt⟩)
      exact hstep1.trans (intervalIntegral.integral_mono_on hab hint_norm hint_negψ' hle_pt)
    rw [Metric.tendsto_atTop] at hψ_tend
    obtain ⟨T, hT⟩ := hψ_tend (ρ / 2) (half_pos hρ)
    obtain ⟨t₀, ht₀, hinit⟩ := hom (ρ / 2) (half_pos hρ) (max T 0)
    have ht₀0 : 0 ≤ t₀ := le_trans (le_max_right T 0) ht₀
    have ht₀T : T ≤ t₀ := le_trans (le_max_left T 0) ht₀
    have hψt₀ : ψ t₀ < ρ / 2 := by
      have h1 := hT t₀ ht₀T
      rw [Real.dist_eq, sub_zero, abs_of_pos (hψ_pos t₀ ht₀0)] at h1
      exact h1
    have hstay_all : ∀ t : ℝ, t₀ ≤ t → dist (x t) x₀ < ρ := by
      by_contra hnot
      push Not at hnot
      obtain ⟨t₁, ht₁_ge, ht₁_out⟩ := hnot
      let A : Set ℝ := {t : ℝ | t₀ ≤ t ∧ ρ ≤ dist (x t) x₀}
      have hA_ne : A.Nonempty := ⟨t₁, ht₁_ge, ht₁_out⟩
      have hA_bdd : BddBelow A := ⟨t₀, fun t ht => ht.1⟩
      let S := sInf A
      have hS_ge : t₀ ≤ S := le_csInf hA_ne (fun t ht => ht.1)
      have hS0 : 0 ≤ S := le_trans ht₀0 hS_ge
      have hS_ge_ρ : ρ ≤ dist (x S) x₀ := by
        by_contra hlt
        push Not at hlt
        have hca : ContinuousAt (fun t => dist (x t) x₀) S :=
          (continuous_id.dist continuous_const).continuousAt.comp (hx S hS0).continuousAt
        have hnhds : ∀ᶠ t in nhds S, dist (x t) x₀ < ρ := hca.eventually (Iio_mem_nhds hlt)
        rw [Metric.eventually_nhds_iff] at hnhds
        obtain ⟨r, hr, hr_ball⟩ := hnhds
        obtain ⟨t, htA, ht_lt⟩ := exists_lt_of_csInf_lt hA_ne (show S < S + r / 2 by linarith)
        have ht_ge : S ≤ t := csInf_le hA_bdd htA
        have hdist_t : dist t S < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith
        exact not_lt_of_ge htA.2 (hr_ball hdist_t)
      have hS_gt : t₀ < S := by
        rcases eq_or_lt_of_le hS_ge with hEq | hlt
        · rw [← hEq] at hS_ge_ρ; linarith
        · exact hlt
      have hstrict : ∀ t ∈ Ico t₀ S, dist (x t) x₀ < ρ := by
        intro t ht
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (csInf_le hA_bdd ⟨ht.1, hge⟩) ht.2
      have hle_on : ∀ t ∈ Icc t₀ S, dist (x t) x₀ ≤ ρ := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · by_contra hgt
          push Not at hgt
          have hca : ContinuousAt (fun t => dist (x t) x₀) S :=
            (continuous_id.dist continuous_const).continuousAt.comp (hx S hS0).continuousAt
          have hnhds : ∀ᶠ u in nhds S, ρ < dist (x u) x₀ := hca.eventually (Ioi_mem_nhds hgt)
          rw [Metric.eventually_nhds_iff] at hnhds
          obtain ⟨r, hr, hr_ball⟩ := hnhds
          let u := max t₀ (S - r / 2)
          have hu_lt : u < S := max_lt hS_gt (by linarith)
          have hu_dist : dist u S < r := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
            linarith [le_max_right t₀ (S - r / 2)]
          exact not_lt_of_ge (hstrict u ⟨le_max_left _ _, hu_lt⟩).le (hr_ball hu_dist)
        · exact (hstrict t ⟨ht.1, hlt⟩).le
      have hmove : ‖x S - x t₀‖ ≤ ψ t₀ - ψ S := hlen_bound ht₀0 hS_ge hle_on hstrict
      have htri : dist (x S) x₀ ≤ dist (x S) (x t₀) + dist (x t₀) x₀ := dist_triangle _ _ _
      rw [← dist_eq_norm] at hmove
      have hψS_pos : 0 < ψ S := hψ_pos S hS0
      linarith
    have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ s t : ℝ, M ≤ s → M ≤ t → dist (x s) (x t) < ε := by
      intro ε hε
      obtain ⟨T₁, hT₁⟩ := hψ_tend ε hε
      refine ⟨max t₀ T₁, fun s t hs ht => ?_⟩
      have hs0 : 0 ≤ s := le_trans ht₀0 (le_trans (le_max_left _ _) hs)
      have ht0 : 0 ≤ t := le_trans ht₀0 (le_trans (le_max_left _ _) ht)
      wlog hst : s ≤ t generalizing s t
      · rw [dist_comm]
        exact this t s ht hs ht0 hs0 (le_of_not_ge hst)
      have hmove : ‖x t - x s‖ ≤ ψ s - ψ t :=
        hlen_bound hs0 hst
          (fun u hu => (hstay_all u (le_trans (le_max_left _ _) (le_trans hs hu.1))).le)
          (fun u hu => hstay_all u (le_trans (le_max_left _ _) (le_trans hs hu.1)))
      have hψs : ψ s < ε := by
        have h1 := hT₁ s (le_trans (le_max_right _ _) hs)
        rw [Real.dist_eq, sub_zero, abs_of_pos (hψ_pos s hs0)] at h1
        exact h1
      have hψt : 0 < ψ t := hψ_pos t ht0
      rw [dist_comm, dist_eq_norm]
      linarith
    have htend : Tendsto x atTop (nhds x₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := hcauchy (ε / 2) (half_pos hε)
      obtain ⟨s, hs_ge, hs_dist⟩ := hom (ε / 2) (half_pos hε) M
      refine ⟨M, fun t ht => ?_⟩
      calc
        dist (x t) x₀ ≤ dist (x t) (x s) + dist (x s) x₀ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hM t s ht hs_ge) hs_dist
        _ = ε := add_halves ε
    exact ⟨htend, eq_zero_of_tendsto_hasDerivAt hf hx htend⟩

private lemma part2b_fin_dim :
    ∀ (n : ℕ)
      (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (V : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (x : ℝ → EuclideanSpace ℝ (Fin n)) (α R : ℝ),
      Continuous f → Continuous g →
      (∀ p, HasFDerivAt V (innerSL ℝ (g p)) p) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t) →
      (∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ R) →
      0 < α →
      (∀ p, @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (g p) (f p) ≤ -α * ‖g p‖ * ‖f p‖) →
      (∀ p, g p = 0 → f p = 0) →
      (∀ p, f p = 0 → HasLojasiewiczAt V g p) →
      ∃ x₀ : EuclideanSpace ℝ (Fin n),
        f x₀ = 0 ∧ Tendsto x atTop (nhds x₀) := by
  intro n f V g x α R hf hg hV hx hbdd hα hangle hstat hloj
  obtain ⟨x₀, hom⟩ := exists_omegaLimitPt_of_bounded hbdd
  have hfx₀ : f x₀ = 0 := by
    apply krasovsky_omega_limit f V g (fun _ => (0 : ℝ)) (fun _ => (0 : EuclideanSpace ℝ (Fin n))) x
      hf hg continuous_const hV (fun p => by
        simpa using hasFDerivAt_const (0 : ℝ) p) hx
    · intro p
      have h1 := hangle p
      have h2 : 0 ≤ α * ‖g p‖ * ‖f p‖ := by positivity
      linarith
    · intro p hgf0 hfp
      exfalso
      have hgp : g p ≠ 0 := fun hg0 => hfp (hstat p hg0)
      have hpos : 0 < α * ‖g p‖ * ‖f p‖ :=
        mul_pos (mul_pos hα (norm_pos_iff.mpr hgp)) (norm_pos_iff.mpr hfp)
      linarith [hangle p]
    · exact hom
  obtain ⟨htend, _⟩ := part2a_hilbert (EuclideanSpace ℝ (Fin n)) f V g x x₀ α
    hf hg hV hx hα hangle hstat hom (hloj x₀ hfx₀)
  exact ⟨x₀, hfx₀, htend⟩

/-! ## Part 4. Periodic-orbit localization and nonlinear circle-of-equilibria witness -/

private lemma part4a_periodic :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → E) (x : ℝ → E) (T : ℝ)
      (h : E → ℝ) (dh : E → (E →L[ℝ] ℝ)),
      (∀ t : ℝ, HasDerivAt x (f (x t)) t) →
      0 < T →
      (∀ t : ℝ, x (t + T) = x t) →
      (∃ s t : ℝ, x s ≠ x t) →
      (∀ p : E, HasFDerivAt h (dh p) p) →
      ∃ p₁ p₂ : E, p₁ ∈ Set.range x ∧ p₂ ∈ Set.range x ∧ p₁ ≠ p₂ ∧
        dh p₁ (f p₁) = 0 ∧ dh p₂ (f p₂) = 0 := by
  intro E _ _ f x T h dh hx hT hper hnonconst hh
  let φ : ℝ → ℝ := fun t => h (x t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (dh (x t) (f (x t))) t :=
    fun t => (hh (x t)).comp_hasDerivAt t (hx t)
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t => (hφ_deriv t).continuousAt
  have hφ_per_int : ∀ (k : ℤ) (t : ℝ), φ (t + (k : ℝ) * T) = φ t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp [φ]
    | succ n ih =>
      intro t
      have heq : t + ((n + 1 : ℤ) : ℝ) * T = (t + (n : ℝ) * T) + T := by push_cast; ring
      rw [heq]
      dsimp only [φ]
      rw [hper]
      exact ih t
    | pred n ih =>
      intro t
      have heq : t + ((-n - 1 : ℤ) : ℝ) * T + T = t + ((-n : ℤ) : ℝ) * T := by push_cast; ring
      have h1 : φ (t + ((-n - 1 : ℤ) : ℝ) * T) = φ (t + ((-n - 1 : ℤ) : ℝ) * T + T) := by
        dsimp only [φ]; rw [hper]
      rw [h1, heq]
      exact ih t
  by_cases hconst : ∀ s t : ℝ, φ s = φ t
  · obtain ⟨s, t, hst⟩ := hnonconst
    have hd0 : ∀ u : ℝ, dh (x u) (f (x u)) = 0 := by
      intro u
      have hfun : φ = fun _ => φ 0 := funext fun r => hconst r 0
      have hc : HasDerivAt φ 0 u := by rw [hfun]; exact hasDerivAt_const u (φ 0)
      exact (hφ_deriv u).unique hc
    exact ⟨x s, x t, ⟨s, rfl⟩, ⟨t, rfl⟩, hst, hd0 s, hd0 t⟩
  · push Not at hconst
    obtain ⟨u₁, u₂, hu_ne⟩ := hconst
    have hcomp : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
    have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT.le⟩
    obtain ⟨s₁, _, hs₁_max⟩ := hcomp.exists_isMaxOn hne hφ_cont.continuousOn
    obtain ⟨s₂, _, hs₂_min⟩ := hcomp.exists_isMinOn hne hφ_cont.continuousOn
    have hreduce : ∀ u : ℝ, ∃ v ∈ Icc (0 : ℝ) T, φ u = φ v := by
      intro u
      set k : ℤ := ⌊u / T⌋
      set v : ℝ := u - (k : ℝ) * T
      have hmem : v ∈ Icc (0 : ℝ) T := by
        have h1 : (k : ℝ) ≤ u / T := Int.floor_le (u / T)
        have h2 : u / T < (k : ℝ) + 1 := Int.lt_floor_add_one (u / T)
        rw [le_div_iff₀ hT] at h1
        rw [div_lt_iff₀ hT] at h2
        exact ⟨by linarith, by linarith⟩
      refine ⟨v, hmem, ?_⟩
      have heq : u = v + (k : ℝ) * T := by dsimp only [v]; ring
      rw [heq]
      exact hφ_per_int k v
    have hs₁_glob : IsLocalMax φ s₁ := by
      refine Filter.Eventually.of_forall fun u => ?_
      obtain ⟨v, hv, huv⟩ := hreduce u
      rw [huv]
      exact hs₁_max hv
    have hs₂_glob : IsLocalMin φ s₂ := by
      refine Filter.Eventually.of_forall fun u => ?_
      obtain ⟨v, hv, huv⟩ := hreduce u
      rw [huv]
      exact hs₂_min hv
    have hd₁ : dh (x s₁) (f (x s₁)) = 0 := hs₁_glob.hasDerivAt_eq_zero (hφ_deriv s₁)
    have hd₂ : dh (x s₂) (f (x s₂)) = 0 := hs₂_glob.hasDerivAt_eq_zero (hφ_deriv s₂)
    have hφ_ne : φ s₁ ≠ φ s₂ := by
      intro heq
      obtain ⟨v₁, hv₁, hfv₁⟩ := hreduce u₁
      obtain ⟨v₂, hv₂, hfv₂⟩ := hreduce u₂
      have h1 : φ s₂ ≤ φ v₁ := hs₂_min hv₁
      have h2 : φ v₁ ≤ φ s₁ := hs₁_max hv₁
      have h3 : φ s₂ ≤ φ v₂ := hs₂_min hv₂
      have h4 : φ v₂ ≤ φ s₁ := hs₁_max hv₂
      exact hu_ne (by linarith)
    have hx_ne : x s₁ ≠ x s₂ := fun hxe => hφ_ne (congrArg h hxe)
    exact ⟨x s₁, x s₂, ⟨s₁, rfl⟩, ⟨s₂, rfl⟩, hx_ne, hd₁, hd₂⟩

private lemma part4b_circle_witness :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
       (V : EuclideanSpace ℝ (Fin 2) → ℝ),
      Continuous f ∧ Continuous g ∧
      (∀ p, HasFDerivAt V (innerSL ℝ (g p)) p) ∧
      (∀ p, ‖p‖ = 1 → f p = 0 ∧
        ∀ ε : ℝ, 0 < ε → ∃ q, q ≠ p ∧ f q = 0 ∧ dist q p < ε) ∧
      (∀ p, @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (g p) (f p) ≤ -1 * ‖g p‖ * ‖f p‖) ∧
      (∀ p, g p = 0 → f p = 0) ∧
      (∀ p, f p = 0 → HasLojasiewiczAt V g p) ∧
      (∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t) →
        ∃ x₀ : EuclideanSpace ℝ (Fin 2),
          f x₀ = 0 ∧ Tendsto x atTop (nhds x₀)) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let g : E2 → E2 := fun p => (‖p‖ ^ 2 - 1) • p
  let f : E2 → E2 := fun p => -g p
  let V : E2 → ℝ := fun p => (‖p‖ ^ 2 - 1) ^ 2 / 4
  have hg_cont : Continuous g :=
    (((continuous_norm.pow 2).sub continuous_const).smul continuous_id)
  have hf_cont : Continuous f := hg_cont.neg
  have hV_deriv : ∀ p : E2, HasFDerivAt V (innerSL ℝ (g p)) p := by
    intro p
    have hsq_inner : (fun q : E2 => ‖q‖ ^ 2) = fun q : E2 => @inner ℝ E2 _ q q := by
      funext q; exact (real_inner_self_eq_norm_sq q).symm
    have hd_sq : HasFDerivAt (fun q : E2 => ‖q‖ ^ 2) ((2 : ℝ) • innerSL ℝ p) p := by
      rw [hsq_inner]
      have h1 := (hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)
      refine h1.congr_fderiv ?_
      ext v
      simp [fderivInnerCLM_apply, real_inner_comm, two_mul]
    have hd_sub : HasFDerivAt (fun q : E2 => ‖q‖ ^ 2 - 1) ((2 : ℝ) • innerSL ℝ p) p :=
      hd_sq.sub_const 1
    have hd_pow : HasFDerivAt (fun q : E2 => (‖q‖ ^ 2 - 1) ^ 2)
        ((2 * (‖p‖ ^ 2 - 1)) • ((2 : ℝ) • innerSL ℝ p)) p := by
      have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * (‖p‖ ^ 2 - 1)) (‖p‖ ^ 2 - 1) := by
        simpa using hasDerivAt_pow 2 (‖p‖ ^ 2 - 1)
      exact hsq.comp_hasFDerivAt p hd_sub
    have hd_V : HasFDerivAt V (((1 / 4 : ℝ) * (2 * (‖p‖ ^ 2 - 1))) • ((2 : ℝ) • innerSL ℝ p)) p := by
      have h1 := hd_pow.const_mul (1 / 4 : ℝ)
      have hfun : (fun q : E2 => (1 / 4 : ℝ) * (‖q‖ ^ 2 - 1) ^ 2) = V := by
        funext q; dsimp only [V]; ring
      rw [hfun] at h1
      refine h1.congr_fderiv ?_
      ext v; simp [mul_assoc]
    have hlin_eq : ((1 / 4 : ℝ) * (2 * (‖p‖ ^ 2 - 1))) • ((2 : ℝ) • innerSL ℝ p) = innerSL ℝ (g p) := by
      ext v
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
        g, inner_smul_left, RCLike.conj_to_real]
      ring
    rwa [hlin_eq] at hd_V
  have hcircle : ∀ p : E2, ‖p‖ = 1 → f p = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ q : E2, q ≠ p ∧ f q = 0 ∧ dist q p < ε := by
    intro p hp
    have hfp : f p = 0 := by simp [f, g, hp]
    refine ⟨hfp, fun ε hε => ?_⟩
    set φ := min (ε / 2) 1
    have hφ_pos : 0 < φ := lt_min (half_pos hε) zero_lt_one
    have hφ_le1 : φ ≤ 1 := min_le_right _ _
    let q : E2 := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm
      ![Real.cos φ * p 0 - Real.sin φ * p 1, Real.sin φ * p 0 + Real.cos φ * p 1]
    have hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq p
      rw [Fin.sum_univ_two] at h1
      simp only [Real.norm_eq_abs, sq_abs, hp, one_pow] at h1
      exact h1.symm
    have hq_norm_sq : ‖q‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, q, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hcs := Real.sin_sq_add_cos_sq φ
      nlinarith
    have hq_norm : ‖q‖ = 1 := by
      nlinarith [norm_nonneg q]
    have hfq : f q = 0 := by simp [f, g, hq_norm]
    have hdiff_sq : ‖q - p‖ ^ 2 = 2 * (1 - Real.cos φ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsub0 : (q - p).ofLp 0 = Real.cos φ * p.ofLp 0 - Real.sin φ * p.ofLp 1 - p.ofLp 0 := rfl
      have hsub1 : (q - p).ofLp 1 = Real.sin φ * p.ofLp 0 + Real.cos φ * p.ofLp 1 - p.ofLp 1 := rfl
      rw [hsub0, hsub1]
      have hcs := Real.sin_sq_add_cos_sq φ
      nlinarith
    have hcos_lt : Real.cos φ < 1 := by
      have h1 : Real.cos φ < Real.cos 0 := Real.strictAntiOn_cos
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ_pos.le, by linarith [Real.pi_gt_three]⟩ hφ_pos
      simpa using h1
    have hq_ne : q ≠ p := by
      intro hqp
      rw [hqp, sub_self, norm_zero, zero_pow two_ne_zero] at hdiff_sq
      linarith
    have hdiff_lt : dist q p < ε := by
      rw [dist_eq_norm]
      have hcos_lb : 1 - φ ^ 2 / 2 ≤ Real.cos φ := by
        have h1 : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
          have := Real.cos_two_mul (φ / 2)
          have h2 := Real.sin_sq_add_cos_sq (φ / 2)
          have h3 : 2 * (φ / 2) = φ := by ring
          rw [h3] at this
          linarith
        have hsin : |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
        have hsin_sq : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
          have := sq_le_sq.mpr hsin
          simpa using this
        linarith
      have hsq_le : ‖q - p‖ ^ 2 ≤ φ ^ 2 := by linarith
      have hnorm_le : ‖q - p‖ ≤ φ := by nlinarith [norm_nonneg (q - p)]
      have hφ_lt : φ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      linarith
    exact ⟨q, hq_ne, hfq, hdiff_lt⟩
  have hangle : ∀ p : E2, @inner ℝ E2 _ (g p) (f p) ≤ -1 * ‖g p‖ * ‖f p‖ := by
    intro p
    dsimp only [f]
    rw [inner_neg_right, real_inner_self_eq_norm_sq, norm_neg]
    ring_nf
    exact le_rfl
  have hstat : ∀ p : E2, g p = 0 → f p = 0 := by
    intro p hp; simp [f, hp]
  have hloj : ∀ p : E2, f p = 0 → HasLojasiewiczAt V g p := by
    intro p hfp
    have hgp : g p = 0 := by
      dsimp only [f] at hfp
      exact neg_eq_zero.mp hfp
    have hcases : ‖p‖ ^ 2 - 1 = 0 ∨ p = 0 := smul_eq_zero.mp hgp
    rcases hcases with hnorm1 | rfl
    · refine ⟨1, 1 / 2, 1 / 2, zero_lt_one, by norm_num, by norm_num, by norm_num, fun q hq => ?_⟩
      have hVp : V p = 0 := by simp [V, hnorm1]
      have hp1 : ‖p‖ = 1 := by nlinarith [norm_nonneg p]
      have hq_ge : 1 / 2 ≤ ‖q‖ := by
        rw [dist_eq_norm] at hq
        have htri : ‖p‖ ≤ ‖q‖ + ‖q - p‖ := by
          have := norm_add_le q (p - q)
          rw [add_sub_cancel, norm_sub_rev] at this
          exact this
        linarith
      rw [hVp, sub_zero, one_mul]
      have hVq_nn : 0 ≤ V q := by dsimp only [V]; positivity
      rw [abs_of_nonneg hVq_nn]
      have hsqrt : (V q) ^ (1 / 2 : ℝ) = |‖q‖ ^ 2 - 1| / 2 := by
        rw [← Real.sqrt_eq_rpow]
        dsimp only [V]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [hsqrt]
      have hng : ‖g q‖ = |‖q‖ ^ 2 - 1| * ‖q‖ := by
        dsimp only [g]
        rw [norm_smul, Real.norm_eq_abs]
      rw [hng]
      have : |‖q‖ ^ 2 - 1| * (1 / 2) ≤ |‖q‖ ^ 2 - 1| * ‖q‖ :=
        mul_le_mul_of_nonneg_left hq_ge (abs_nonneg _)
      linarith
    · refine ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, fun q hq => ?_⟩
      rw [dist_zero_right] at hq
      have hV0 : V 0 = 1 / 4 := by norm_num [V]
      have hsub : V q - V 0 = -(‖q‖ ^ 2 * (2 - ‖q‖ ^ 2) / 4) := by
        rw [hV0]; dsimp only [V]; ring
      have h2q : 0 ≤ 2 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
      have habs : |V q - V 0| = ‖q‖ ^ 2 * (2 - ‖q‖ ^ 2) / 4 := by
        rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
      have hle_sq : |V q - V 0| ≤ ‖q‖ ^ 2 := by
        rw [habs]
        nlinarith [sq_nonneg ‖q‖]
      have hpow_le : |V q - V 0| ^ (1 / 2 : ℝ) ≤ ‖q‖ := by
        rw [← Real.sqrt_eq_rpow]
        calc
          Real.sqrt |V q - V 0| ≤ Real.sqrt (‖q‖ ^ 2) := Real.sqrt_le_sqrt hle_sq
          _ = ‖q‖ := Real.sqrt_sq (norm_nonneg q)
      have hng : ‖g q‖ = (1 - ‖q‖ ^ 2) * ‖q‖ := by
        dsimp only [g]
        rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by nlinarith [norm_nonneg q])]
        ring
      have h12 : 1 / 2 ≤ 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
      rw [hng]
      nlinarith [norm_nonneg q]
  refine ⟨f, g, V, hf_cont, hg_cont, hV_deriv, hcircle, hangle, hstat, hloj, ?_⟩
  intro x hx
  have hVx_anti : AntitoneOn (fun t => V (x t)) (Ici 0) := by
    apply antitoneOn_Ici_of_hasDerivAt_nonpos (φ' := fun t => @inner ℝ E2 _ (g (x t)) (f (x t)))
    · exact fun t ht => hasDerivAt_comp_innerSL (hV_deriv (x t)) (hx t ht)
    · intro t _
      have h1 := hangle (x t)
      have h2 : 0 ≤ ‖g (x t)‖ * ‖f (x t)‖ := by positivity
      linarith
  let R := 1 + 2 * Real.sqrt (V (x 0)) + 1
  have hbdd : ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ R := by
    intro t ht
    have hle : V (x t) ≤ V (x 0) := hVx_anti (Set.mem_Ici.mpr le_rfl) ht ht
    have hV0_nn : 0 ≤ V (x 0) := by dsimp only [V]; positivity
    have hsq : (‖x t‖ ^ 2 - 1) ^ 2 ≤ (2 * Real.sqrt (V (x 0))) ^ 2 := by
      have h1 : (2 * Real.sqrt (V (x 0))) ^ 2 = 4 * V (x 0) := by
        rw [mul_pow, Real.sq_sqrt hV0_nn]; ring
      dsimp only [V] at hle h1
      linarith
    have h2 : ‖x t‖ ^ 2 - 1 ≤ 2 * Real.sqrt (V (x 0)) := by
      nlinarith [Real.sqrt_nonneg (V (x 0))]
    have h3 : ‖x t‖ ^ 2 ≤ R ^ 2 := by
      dsimp only [R]
      nlinarith [Real.sqrt_nonneg (V (x 0))]
    have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
    nlinarith [norm_nonneg (x t)]
  exact part2b_fin_dim 2 f V g x 1 R hf_cont hg_cont hV_deriv hx hbdd zero_lt_one hangle hstat hloj

end OMA_mo_244449_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_244449_c2.main := by
  exact ⟨OMA_mo_244449_c2_Proof.part1_parent,
    ⟨OMA_mo_244449_c2_Proof.part2a_hilbert, OMA_mo_244449_c2_Proof.part2b_fin_dim⟩,
    OMA_mo_244449_c2_Proof.part3_krasovsky_dissipative,
    ⟨OMA_mo_244449_c2_Proof.part4a_periodic, OMA_mo_244449_c2_Proof.part4b_circle_witness⟩⟩
