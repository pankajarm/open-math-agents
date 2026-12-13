import OMAStatements.S_mo_296200
import Mathlib
-- Credit: @pankajarm

open Filter Topology Set

theorem OMA.pospow296200 (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ (n + 2)) (((n : ℝ) + 2) * (max x 0) ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hev : (fun y : ℝ => (max y 0) ^ (n + 2)) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [max_eq_right (le_of_lt (show y < 0 from hy))]
    rw [max_eq_right hx.le, zero_pow (Nat.succ_ne_zero n), mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev
  · subst hx
    have h1 : HasDerivWithinAt (fun y : ℝ => (max y 0) ^ (n + 2)) 0 (Iic 0) 0 := by
      apply (hasDerivWithinAt_const (0:ℝ) _ (0:ℝ)).congr
      · intro y hy
        simp [max_eq_right (show y ≤ 0 from hy)]
      · simp
    have h2 : HasDerivWithinAt (fun y : ℝ => (max y 0) ^ (n + 2)) 0 (Ici 0) 0 := by
      have := (hasDerivAt_pow (n + 2) (0:ℝ)).hasDerivWithinAt (s := Ici 0)
      rw [show ((n + 2 : ℕ) : ℝ) * (0:ℝ) ^ (n + 2 - 1) = 0 by simp] at this
      apply this.congr
      · intro y hy
        simp [max_eq_left (show 0 ≤ y from hy)]
      · simp
    have := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    simpa using this
  · have hev : (fun y : ℝ => (max y 0) ^ (n + 2)) =ᶠ[𝓝 x] fun y => y ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [max_eq_left (le_of_lt (show 0 < y from hy))]
    rw [max_eq_left hx.le]
    refine ((hasDerivAt_pow (n + 2) x).congr_of_eventuallyEq hev).congr_deriv ?_
    push_cast
    ring_nf

noncomputable def OMA.psi296200 (t : ℝ) : ℝ :=
  (max (t + 1) 0) ^ 3 / 4 - (max (t + 1) 0) ^ 4 / 16 + (max (t + -1) 0) ^ 4 / 16 +
    (max (t + -1) 0) ^ 3 / 4

noncomputable def OMA.psi1296200 (t : ℝ) : ℝ :=
  3 * (max (t + 1) 0) ^ 2 / 4 - (max (t + 1) 0) ^ 3 / 4 + (max (t + -1) 0) ^ 3 / 4 +
    3 * (max (t + -1) 0) ^ 2 / 4

noncomputable def OMA.psi2296200 (t : ℝ) : ℝ :=
  3 * (max (t + 1) 0) / 2 - 3 * (max (t + 1) 0) ^ 2 / 4 + 3 * (max (t + -1) 0) ^ 2 / 4 +
    3 * (max (t + -1) 0) / 2

theorem OMA.psi_deriv296200 (t : ℝ) :
    HasDerivAt OMA.psi296200 (OMA.psi1296200 t) t := by
  have a3 := (OMA.pospow296200 1 (t + 1)).comp_add_const t 1
  have a4 := (OMA.pospow296200 2 (t + 1)).comp_add_const t 1
  have b3 := (OMA.pospow296200 1 (t + -1)).comp_add_const t (-1)
  have b4 := (OMA.pospow296200 2 (t + -1)).comp_add_const t (-1)
  have := (((a3.div_const 4).sub (a4.div_const 16)).add (b4.div_const 16)).add (b3.div_const 4)
  refine this.congr_deriv ?_
  simp only [OMA.psi1296200]
  push_cast
  ring

theorem OMA.psi1_deriv296200 (t : ℝ) :
    HasDerivAt OMA.psi1296200 (OMA.psi2296200 t) t := by
  have a2 := (OMA.pospow296200 0 (t + 1)).comp_add_const t 1
  have a3 := (OMA.pospow296200 1 (t + 1)).comp_add_const t 1
  have b2 := (OMA.pospow296200 0 (t + -1)).comp_add_const t (-1)
  have b3 := (OMA.pospow296200 1 (t + -1)).comp_add_const t (-1)
  have := ((((a2.const_mul 3).div_const 4).sub (a3.div_const 4)).add (b3.div_const 4)).add
    ((b2.const_mul 3).div_const 4)
  refine this.congr_deriv ?_
  simp only [OMA.psi2296200]
  push_cast
  ring

theorem OMA.psi2_cont296200 : Continuous OMA.psi2296200 := by
  unfold OMA.psi2296200
  fun_prop

theorem OMA.psi_low296200 (t : ℝ) (ht : t ≤ -1) :
    OMA.psi296200 t = 0 ∧ OMA.psi1296200 t = 0 := by
  have h1 : max (t + 1) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (t + -1) 0 = 0 := max_eq_right (by linarith)
  simp [OMA.psi296200, OMA.psi1296200, h1, h2]

theorem OMA.psi_high296200 (t : ℝ) (ht : 1 ≤ t) : OMA.psi296200 t = t := by
  have h1 : max (t + 1) 0 = t + 1 := max_eq_left (by linarith)
  have h2 : max (t + -1) 0 = t + -1 := max_eq_left (by linarith)
  simp only [OMA.psi296200, h1, h2]
  ring

theorem OMA.psi_nonneg296200 (t : ℝ) : 0 ≤ OMA.psi296200 t ∧ 0 ≤ OMA.psi2296200 t ∧
    0 ≤ OMA.psi2296200 t / 4 + t * OMA.psi1296200 t - OMA.psi296200 t := by
  rcases le_or_gt t (-1) with h | h
  · have h1 : max (t + 1) 0 = 0 := max_eq_right (by linarith)
    have h2 : max (t + -1) 0 = 0 := max_eq_right (by linarith)
    simp [OMA.psi296200, OMA.psi1296200, OMA.psi2296200, h1, h2]
  rcases le_or_gt t 1 with h' | h'
  · have h1 : max (t + 1) 0 = t + 1 := max_eq_left (by linarith)
    have h2 : max (t + -1) 0 = 0 := max_eq_right (by linarith)
    simp only [OMA.psi296200, OMA.psi1296200, OMA.psi2296200, h1, h2]
    have hp : 0 ≤ t + 1 := by linarith
    have hq : 0 ≤ 1 - t := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have : (t + 1) ^ 3 / 4 - (t + 1) ^ 4 / 16 = (t + 1) ^ 3 * (3 - t) / 16 := by ring
      nlinarith [pow_nonneg hp 3]
    · nlinarith
    · have : (3 * (t + 1) / 2 - 3 * (t + 1) ^ 2 / 4 + 3 * 0 ^ 2 / 4 + 3 * 0 / 2) / 4
          + t * (3 * (t + 1) ^ 2 / 4 - (t + 1) ^ 3 / 4 + 0 ^ 3 / 4 + 3 * 0 ^ 2 / 4)
          - ((t + 1) ^ 3 / 4 - (t + 1) ^ 4 / 16 + 0 ^ 4 / 16 + 0 ^ 3 / 4)
          = 3 * ((t + 1) * (1 - t)) * t ^ 2 / 16 := by ring
      rw [this]
      have := mul_nonneg hp hq
      positivity
  · have h1 : max (t + 1) 0 = t + 1 := max_eq_left (by linarith)
    have h2 : max (t + -1) 0 = t + -1 := max_eq_left (by linarith)
    simp only [OMA.psi296200, OMA.psi1296200, OMA.psi2296200, h1, h2]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
theorem OMA.p2_296200 (a ε : ℝ) (ha : 1 < a) (hε : 0 < ε) (f f' f'' : ℝ → ℝ)
    (hf : ∀ r : ℝ, HasDerivAt f (f' r) r) (hf' : ∀ r : ℝ, HasDerivAt f' (f'' r) r)
    (h0 : f 0 = 0) (h1 : f' 0 = 1) (hE : ∀ r : ℝ, ε ≤ r → f r = a * Real.sinh r)
    (hcon : ∀ r ∈ Set.Ioo 0 ε, f r ≤ f'' r) : False := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun r => f r - a * Real.sinh r := ⟨_, rfl⟩
  obtain ⟨g', hg'def⟩ : ∃ g' : ℝ → ℝ, g' = fun r => f' r - a * Real.cosh r := ⟨_, rfl⟩
  obtain ⟨g'', hg''def⟩ : ∃ g'' : ℝ → ℝ, g'' = fun r => f'' r - a * Real.sinh r := ⟨_, rfl⟩
  have hg : ∀ r, HasDerivAt g (g' r) r := fun r => by
    subst hgdef hg'def; exact (hf r).sub ((Real.hasDerivAt_sinh r).const_mul a)
  have hg' : ∀ r, HasDerivAt g' (g'' r) r := fun r => by
    subst hg''def hg'def; exact (hf' r).sub ((Real.hasDerivAt_cosh r).const_mul a)
  have hgE : ∀ r, ε ≤ r → g r = 0 := fun r hr => by simp [hgdef, hE r hr]
  -- g' ε = 0
  have hg'ε : g' ε = 0 := by
    have hA : HasDerivWithinAt g (g' ε) (Ici ε) ε := (hg ε).hasDerivWithinAt
    have hB : HasDerivWithinAt g 0 (Ici ε) ε :=
      (hasDerivWithinAt_const ε (Ici ε) (0:ℝ)).congr (fun y hy => hgE y hy) (hgE ε le_rfl)
    exact UniqueDiffWithinAt.eq_deriv _ ((uniqueDiffOn_Ici ε) ε (le_refl ε)) hA hB
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ → ℝ, V = fun r => g' r * Real.sinh r - g r * Real.cosh r := ⟨_, rfl⟩
  have hV : ∀ r, HasDerivAt V ((f'' r - f r) * Real.sinh r) r := by
    intro r
    rw [hVdef]
    refine (((hg' r).mul (Real.hasDerivAt_sinh r)).sub
      ((hg r).mul (Real.hasDerivAt_cosh r))).congr_deriv ?_
    rw [hgdef, hg'def, hg''def]
    ring
  have hVε : V ε = 0 := by simp [hVdef, hg'ε, hgE ε le_rfl]
  have hVmono : MonotoneOn V (Icc 0 ε) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ε)
      (fun x _ => (hV x).continuousAt.continuousWithinAt)
      (fun x _ => (hV x).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    exact mul_nonneg (by linarith [hcon x hx]) (Real.sinh_pos_iff.2 hx.1).le
  have hVle : ∀ t ∈ Icc 0 ε, V t ≤ 0 := fun t ht =>
    hVε ▸ hVmono ht ⟨hε.le, le_rfl⟩ ht.2
  have hgpos : ∀ t ∈ Ioo 0 ε, 0 ≤ g t := by
    intro t ht
    have hs : ∀ r, 0 < r → Real.sinh r ≠ 0 := fun r hr => (Real.sinh_pos_iff.2 hr).ne'
    have hq : ∀ r, 0 < r → HasDerivAt (fun y => g y / Real.sinh y)
        (V r / Real.sinh r ^ 2) r := by
      intro r hr
      have := (hg r).div (Real.hasDerivAt_sinh r) (hs r hr)
      rw [hVdef]
      exact this
    have hanti : AntitoneOn (fun y => g y / Real.sinh y) (Icc t ε) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t ε)
        (fun x hx => (hq x (lt_of_lt_of_le ht.1 hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => (hq x (by rw [interior_Icc] at hx; exact ht.1.trans hx.1)).hasDerivWithinAt)
      intro x hx
      rw [interior_Icc] at hx
      exact div_nonpos_of_nonpos_of_nonneg (hVle x ⟨(ht.1.trans hx.1).le, hx.2.le⟩)
        (sq_nonneg _)
    have := hanti ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2.le
    simp only [hgE ε le_rfl, zero_div] at this
    have hst := Real.sinh_pos_iff.2 ht.1
    by_contra hneg
    push Not at hneg
    have : g t / Real.sinh t < 0 := div_neg_of_neg_of_pos hneg hst
    linarith
  -- g is negative just to the right of 0
  have hg0 : g 0 = 0 := by simp [hgdef, h0]
  have hd0 : HasDerivAt g (1 - a) 0 := by
    have := hg 0
    simpa [hg'def, h1] using this
  have ht := hasDerivAt_iff_tendsto_slope.1 hd0
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), slope g 0 t < 0 :=
    (nhdsWithin_mono _ (fun y (hy : y ∈ Ioi (0:ℝ)) =>
      Set.mem_compl_singleton_iff.2 (ne_of_gt hy)))
      (ht.eventually (Iio_mem_nhds (by linarith)))
  have hev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < ε := nhdsWithin_le_nhds (Iio_mem_nhds hε)
  obtain ⟨t, ⟨hs1, hs2⟩, hs3⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  rw [slope_def_field, hg0, sub_zero, sub_zero] at hs1
  have h3 : (0:ℝ) < t := hs3
  have := hgpos t ⟨h3, hs2⟩
  have : 0 ≤ g t / t := div_nonneg this h3.le
  linarith

theorem OMA.p1_296200 (a ε : ℝ) (ha : 1 < a) (hε : 0 < ε) :
    ∃ (c : ℝ) (f f' f'' : ℝ → ℝ),
        0 < c ∧ c < ε ∧
        (∀ r : ℝ, HasDerivAt f (f' r) r) ∧
        (∀ r : ℝ, HasDerivAt f' (f'' r) r) ∧
        Continuous f'' ∧
        f 0 = 0 ∧ f' 0 = 1 ∧
        (∀ r : ℝ, ε ≤ r → f r = a * Real.sinh (r - c)) ∧
        (∀ r : ℝ, 0 < r → 0 < f r ∧ -f'' r / f r ≤ -1) := by
  have hev : ∀ᶠ c in 𝓝 (0:ℝ), c < ε ∧ 1 < a * Real.exp (-c) ∧
      Real.sinh ε < a * Real.sinh (ε - c) := by
    refine ((continuousAt_id.eventually_lt continuousAt_const (by simpa using hε)).and
      ((continuousAt_const.eventually_lt (by fun_prop) (by simpa using ha)).and
      (continuousAt_const.eventually_lt (by fun_prop) ?_)))
    have := Real.sinh_pos_iff.2 hε
    simp only [sub_zero]
    nlinarith
  obtain ⟨c, ⟨hcε, hB, hHε⟩, hc0⟩ :=
    ((show ∀ᶠ c in 𝓝[>] (0:ℝ), c < ε ∧ 1 < a * Real.exp (-c) ∧
      Real.sinh ε < a * Real.sinh (ε - c) from nhdsWithin_le_nhds hev).and
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
  have hc0' : (0:ℝ) < c := hc0
  set B := a * Real.exp (-c) - 1 with hBdef
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, H = fun r => a * Real.sinh (r - c) - Real.sinh r := ⟨_, rfl⟩
  obtain ⟨H', hH'def⟩ : ∃ H' : ℝ → ℝ, H' = fun r => a * Real.cosh (r - c) - Real.cosh r :=
    ⟨_, rfl⟩
  have hHd : ∀ r, HasDerivAt H (H' r) r := by
    intro r; subst hHdef hH'def
    refine ((((Real.hasDerivAt_sinh (r - c)).comp r ((hasDerivAt_id r).sub_const c)).const_mul
      a).sub (Real.hasDerivAt_sinh r)).congr_deriv ?_
    simp
  have hH'd : ∀ r, HasDerivAt H' (H r) r := by
    intro r; subst hHdef hH'def
    refine ((((Real.hasDerivAt_cosh (r - c)).comp r ((hasDerivAt_id r).sub_const c)).const_mul
      a).sub (Real.hasDerivAt_cosh r)).congr_deriv ?_
    simp
  have hHc : Continuous H := by subst hHdef; fun_prop
  have hH'c : Continuous H' := by subst hH'def; fun_prop
  -- exponential forms
  have hexpH : ∀ r, H r = ((a * Real.exp (-c) - 1) * Real.exp r
      - (a * Real.exp c - 1) * Real.exp (-r)) / 2 := by
    intro r; subst hHdef
    simp only [Real.sinh_eq, neg_sub]
    rw [show r - c = r + -c by ring, show c - r = c + -r by ring, Real.exp_add, Real.exp_add]
    ring
  have hexpH' : ∀ r, H' r = ((a * Real.exp (-c) - 1) * Real.exp r
      + (a * Real.exp c - 1) * Real.exp (-r)) / 2 := by
    intro r; subst hH'def
    simp only [Real.cosh_eq, neg_sub]
    rw [show r - c = r + -c by ring, show c - r = c + -r by ring, Real.exp_add, Real.exp_add]
    ring
  have hYc : 1 < a * Real.exp c := by
    have := Real.one_lt_exp_iff.2 hc0'
    nlinarith
  have hH'lb : ∀ r, 0 ≤ r → B / 2 ≤ H' r := by
    intro r hr
    rw [hexpH']
    have h1 : 1 ≤ Real.exp r := Real.one_le_exp hr
    have h2 : 0 < Real.exp (-r) := Real.exp_pos _
    have h3 : 0 ≤ (a * Real.exp c - 1) * Real.exp (-r) := mul_nonneg (by linarith) h2.le
    have h4 : B ≤ B * Real.exp r := by nlinarith
    rw [hBdef] at h4 ⊢
    linarith
  have hHmono : ∀ r, ε ≤ r → H ε ≤ H r := by
    intro r hr
    rw [hexpH, hexpH]
    have h1 : Real.exp ε ≤ Real.exp r := Real.exp_le_exp.2 hr
    have h2 : Real.exp (-r) ≤ Real.exp (-ε) := Real.exp_le_exp.2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a * Real.exp (-c) - 1 by linarith)
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a * Real.exp c - 1 by linarith)
    linarith
  have hH0 : H 0 = -(a * Real.sinh c) := by subst hHdef; simp
  have hHεpos : 0 < H ε := by subst hHdef; simp only; linarith
  have hsc : 0 < a * Real.sinh c := mul_pos (by linarith) (Real.sinh_pos_iff.2 hc0')
  have hBpos : 0 < B := by rw [hBdef]; linarith
  set δ := min (min (H ε) (a * Real.sinh c)) B with hδdef
  have hδ : 0 < δ := lt_min (lt_min hHεpos hsc) hBpos
  have hδ1 : δ ≤ H ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ a * Real.sinh c := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ B := min_le_right _ _
  refine ⟨c, fun r => Real.sinh r + δ * OMA.psi296200 (H r / δ),
    fun r => Real.cosh r + δ * (OMA.psi1296200 (H r / δ) * (H' r / δ)),
    fun r => Real.sinh r + δ * (OMA.psi2296200 (H r / δ) * (H' r / δ) * (H' r / δ)
      + OMA.psi1296200 (H r / δ) * (H r / δ)),
    hc0', hcε, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    have e2 : HasDerivAt (fun x => OMA.psi296200 (H x / δ))
        (OMA.psi1296200 (H r / δ) * (H' r / δ)) r := by
      have e1 := OMA.psi_deriv296200 (H r / δ)
      have e0 : HasDerivAt (fun x => H x / δ) (H' r / δ) r := (hHd r).div_const δ
      exact e1.comp r e0
    exact (Real.hasDerivAt_sinh r).add (e2.const_mul δ)
  · intro r
    have e2 : HasDerivAt (fun x => OMA.psi1296200 (H x / δ))
        (OMA.psi2296200 (H r / δ) * (H' r / δ)) r := by
      have e1 := OMA.psi1_deriv296200 (H r / δ)
      have e0 : HasDerivAt (fun x => H x / δ) (H' r / δ) r := (hHd r).div_const δ
      exact e1.comp r e0
    have e3 : HasDerivAt (fun x => H' x / δ) (H r / δ) r := (hH'd r).div_const δ
    exact (Real.hasDerivAt_cosh r).add ((e2.mul e3).const_mul δ)
  · have := OMA.psi2_cont296200
    have : Continuous OMA.psi1296200 :=
      continuous_iff_continuousAt.2 fun t => (OMA.psi1_deriv296200 t).continuousAt
    fun_prop
  · have : H 0 / δ ≤ -1 := by
      rw [hH0, div_le_iff₀ hδ]; linarith
    simp [(OMA.psi_low296200 _ this).1]
  · have : H 0 / δ ≤ -1 := by
      rw [hH0, div_le_iff₀ hδ]; linarith
    simp [(OMA.psi_low296200 _ this).2]
  · intro r hr
    have : 1 ≤ H r / δ := by
      rw [le_div_iff₀ hδ]; linarith [hHmono r hr]
    simp only [OMA.psi_high296200 _ this]
    rw [mul_div_cancel₀ _ hδ.ne', hHdef]
    ring
  · intro r hr
    have hs := Real.sinh_pos_iff.2 hr
    obtain ⟨p0, p2, pk⟩ := OMA.psi_nonneg296200 (H r / δ)
    have hfpos : 0 < Real.sinh r + δ * OMA.psi296200 (H r / δ) := by positivity
    refine ⟨hfpos, ?_⟩
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hfpos, one_mul]
    have hq : 1 / 2 ≤ H' r / δ := by
      rw [le_div_iff₀ hδ]; linarith [hH'lb r hr.le]
    have hq2 : 1 / 4 ≤ (H' r / δ) * (H' r / δ) := by nlinarith
    have e1 : OMA.psi2296200 (H r / δ) / 4 ≤
        OMA.psi2296200 (H r / δ) * (H' r / δ) * (H' r / δ) := by
      rw [mul_assoc]; nlinarith
    have e2 : H r / δ * OMA.psi1296200 (H r / δ) * δ = OMA.psi1296200 (H r / δ) * (H r / δ) * δ := by
      ring
    have : 0 ≤ δ * (OMA.psi2296200 (H r / δ) * (H' r / δ) * (H' r / δ)
      + OMA.psi1296200 (H r / δ) * (H r / δ)) - δ * OMA.psi296200 (H r / δ) := by
      rw [← mul_sub]
      apply mul_nonneg hδ.le
      nlinarith
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_296200.main :=
  ⟨fun a ε ha hε _ => OMA.p1_296200 a ε ha hε,
   fun a ε ha hε f f' f'' hf hf' h0 h1 hE hcon =>
    OMA.p2_296200 a ε ha hε f f' f'' hf hf' h0 h1 hE hcon⟩
