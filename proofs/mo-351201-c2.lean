import OMAStatements.S_mo_351201_c2

/-!
# Proof of `mo-351201-c2`: Weak second-order differentiability and Taylor's theorem with Peano remainder

Source: https://mathoverflow.net/questions/351201 (CC BY-SA 4.0)
Author: Alexander Kuleshov
Credit: @pankajarm, @dogaozden

Prior edition credits:
* Parent statement `statements/mo-351201.lean` (PR #76864, commit f7a50b427e, blob 3eb23793fa1e):
  @dogaozden.
* Parent first and sole proof `proofs/mo-351201.lean` (PR #76866, commit b6ed26785a,
  blob a99d594716): @dogaozden (adapted in `MO351201Parent` below for Conjunct 1).
* This corrected edition `mo-351201-c2` (Bullet 2: Taylor's theorem with Peano remainder,
  Young's symmetry, and Fréchet differentiability at `x₀` under `TwiceDiffDef1`): @pankajarm.

Review status on upstream main:
* `content/community_review.json` records `mo-351201` under `known` (issue 126726, reported by
  @jswiergo, confirmed by @PRabahy and @hermitokatt, 2026-12-04), noting that the parent
  formalized only Bullet 1 and omitted Bullet 2.
* `content/open_review.json` has no entry for `mo-351201`.
-/

namespace MO351201Parent

open Filter Topology Asymptotics OMA.S_mo_351201_c2

noncomputable def w (x : ℝ) : ℝ := Real.sin x⁻¹
noncomputable def K (u v : ℝ) : ℝ := u ^ 2 * v / (u ^ 2 + v ^ 2)
noncomputable def Ku (u v : ℝ) : ℝ := 2 * u * v ^ 3 / (u ^ 2 + v ^ 2) ^ 2
noncomputable def Kv (u v : ℝ) : ℝ := u ^ 2 * (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2

noncomputable def f (p : ℝ × ℝ) : ℝ := p.1 ^ 4 * K p.2 (w p.1)

lemma K_zero_left (v : ℝ) : K 0 v = 0 := by simp [K]
lemma K_zero_right (u : ℝ) : K u 0 = 0 := by simp [K]

lemma K_hasDerivAt_u (u v : ℝ) : HasDerivAt (fun u => K u v) (Ku u v) u := by
  by_cases hv : v = 0
  · subst hv
    have : (fun u => K u 0) = fun _ => (0 : ℝ) := funext K_zero_right
    rw [this]
    simpa [Ku] using hasDerivAt_const u (0 : ℝ)
  · have hv2 : 0 < v ^ 2 := lt_of_le_of_ne (sq_nonneg v) (Ne.symm (pow_ne_zero 2 hv))
    have hd : u ^ 2 + v ^ 2 ≠ 0 := by positivity
    have h := ((hasDerivAt_pow 2 u).mul_const v).div ((hasDerivAt_pow 2 u).add_const (v ^ 2)) hd
    show HasDerivAt (fun u => u ^ 2 * v / (u ^ 2 + v ^ 2)) (Ku u v) u
    refine h.congr_deriv ?_
    unfold Ku
    field_simp
    ring

lemma K_hasDerivAt_v (u v : ℝ) : HasDerivAt (fun v => K u v) (Kv u v) v := by
  by_cases hu : u = 0
  · subst hu
    have : (fun v => K 0 v) = fun _ => (0 : ℝ) := funext K_zero_left
    rw [this]
    simpa [Kv] using hasDerivAt_const v (0 : ℝ)
  · have hu2 : 0 < u ^ 2 := lt_of_le_of_ne (sq_nonneg u) (Ne.symm (pow_ne_zero 2 hu))
    have hd : u ^ 2 + v ^ 2 ≠ 0 := by positivity
    have h := ((hasDerivAt_id' v).const_mul (u ^ 2)).div
      ((hasDerivAt_pow 2 v).const_add (u ^ 2)) hd
    show HasDerivAt (fun v => u ^ 2 * v / (u ^ 2 + v ^ 2)) (Kv u v) v
    refine h.congr_deriv ?_
    unfold Kv
    field_simp
    ring

lemma abs_K_le (u v : ℝ) : |K u v| ≤ |u| := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with h | h
  · simp [K, ← h]
  · unfold K
    rw [abs_div, abs_of_pos h, div_le_iff₀ h, abs_mul, abs_pow]
    have ha := abs_nonneg u
    have hb := abs_nonneg v
    have e1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have e2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    rw [e1, e2]
    nlinarith [mul_nonneg ha (sq_nonneg (|u| - |v|)), mul_nonneg (mul_nonneg ha ha) hb]

lemma abs_Ku_le (u v : ℝ) : |Ku u v| ≤ 1 := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with h | h
  · simp [Ku, ← h]
  · unfold Ku
    have h2 : 0 < (u ^ 2 + v ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2, one_mul, abs_mul, abs_mul, abs_pow]
    have e1 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have e2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    rw [e1, e2, abs_two]
    nlinarith [sq_nonneg (|u| ^ 2), mul_nonneg (sq_nonneg |u|) (sq_nonneg |v|),
      mul_nonneg (sq_nonneg |v|) (sq_nonneg (|u| - |v|))]

lemma abs_Kv_le (u v : ℝ) : |Kv u v| ≤ 1 := by
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with h | h
  · simp [Kv, ← h]
  · unfold Kv
    have h2 : 0 < (u ^ 2 + v ^ 2) ^ 2 := by positivity
    rw [abs_div, abs_of_pos h2, div_le_iff₀ h2, one_mul, abs_mul, abs_of_nonneg (sq_nonneg u)]
    have h3 : |u ^ 2 - v ^ 2| ≤ u ^ 2 + v ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
    have h4 : u ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
    calc u ^ 2 * |u ^ 2 - v ^ 2| ≤ (u ^ 2 + v ^ 2) * (u ^ 2 + v ^ 2) :=
          mul_le_mul h4 h3 (abs_nonneg _) h.le
      _ = (u ^ 2 + v ^ 2) ^ 2 := by ring

noncomputable def fy (p : ℝ × ℝ) : ℝ := p.1 ^ 4 * Ku p.2 (w p.1)

open Classical in
noncomputable def fx (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then 0
  else 4 * p.1 ^ 3 * K p.2 (w p.1) + p.1 ^ 4 * (Kv p.2 (w p.1) * (Real.cos p.1⁻¹ * -(p.1 ^ 2)⁻¹))

lemma w_hasDerivAt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt w (Real.cos x⁻¹ * -(x ^ 2)⁻¹) x :=
  (Real.hasDerivAt_sin x⁻¹).comp x (hasDerivAt_inv hx)

lemma hasLineDeriv_y (p : ℝ × ℝ) : HasLineDerivAt ℝ f (fy p) p ((0 : ℝ), (1 : ℝ)) := by
  unfold HasLineDerivAt
  have e : (fun t : ℝ => f (p + t • ((0 : ℝ), (1 : ℝ)))) =
      fun t => p.1 ^ 4 * K (p.2 + t) (w p.1) := by
    funext t; simp [f]
  rw [e]
  have h1 : HasDerivAt (fun u => K u (w p.1)) (Ku p.2 (w p.1)) (p.2 + 0) := by
    rw [add_zero]; exact K_hasDerivAt_u _ _
  exact (h1.comp_const_add p.2 0).const_mul (p.1 ^ 4)

lemma slice_x_hasDerivAt (y x : ℝ) :
    HasDerivAt (fun x => x ^ 4 * K y (w x)) (fx (x, y)) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [fx]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun h : ℝ => (0 + h) ^ 4 * K y (w (0 + h)) - 0 ^ 4 * K y (w 0) - h • (0 : ℝ))
        =O[𝓝 0] fun h : ℝ => h ^ 4 := by
      refine IsBigO.of_bound |y| (Eventually.of_forall fun h => ?_)
      simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        sub_zero, smul_zero, norm_mul, Real.norm_eq_abs]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_K_le _ _) (abs_nonneg _)
    exact hb.trans_isLittleO (isLittleO_pow_id (by norm_num))
  · have hw := w_hasDerivAt hx
    have hK := (K_hasDerivAt_v y (w x)).comp x hw
    have h := (hasDerivAt_pow 4 x).mul hK
    refine h.congr_deriv ?_
    simp [fx, hx]

lemma hasLineDeriv_x (p : ℝ × ℝ) : HasLineDerivAt ℝ f (fx p) p ((1 : ℝ), (0 : ℝ)) := by
  unfold HasLineDerivAt
  have e : (fun t : ℝ => f (p + t • ((1 : ℝ), (0 : ℝ)))) =
      fun t => (p.1 + t) ^ 4 * K p.2 (w (p.1 + t)) := by
    funext t; simp [f]
  rw [e]
  have h1 := slice_x_hasDerivAt p.2 (p.1 + 0)
  have h2 := h1.comp_const_add p.1 0
  simpa using h2

lemma abs_fy_le (p : ℝ × ℝ) : |fy p| ≤ ‖p‖ ^ 4 := by
  unfold fy
  rw [abs_mul, abs_pow]
  calc |p.1| ^ 4 * |Ku p.2 (w p.1)| ≤ |p.1| ^ 4 * 1 :=
        mul_le_mul_of_nonneg_left (abs_Ku_le _ _) (by positivity)
    _ ≤ ‖p‖ ^ 4 := by
        rw [mul_one]
        exact pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le p) 4

lemma abs_fx_le (p : ℝ × ℝ) : |fx p| ≤ 4 * ‖p‖ ^ 4 + ‖p‖ ^ 2 := by
  have hx : |p.1| ≤ ‖p‖ := norm_fst_le p
  have hy : |p.2| ≤ ‖p‖ := norm_snd_le p
  unfold fx
  split_ifs with h0
  · rw [abs_zero]; positivity
  · have hxpos : 0 < |p.1| := abs_pos.mpr h0
    have t1 : |4 * p.1 ^ 3 * K p.2 (w p.1)| ≤ 4 * ‖p‖ ^ 4 := by
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have := abs_K_le p.2 (w p.1)
      calc 4 * |p.1| ^ 3 * |K p.2 (w p.1)| ≤ 4 * ‖p‖ ^ 3 * ‖p‖ := by
            gcongr
            exact this.trans hy
        _ = 4 * ‖p‖ ^ 4 := by ring
    have t2 : |p.1 ^ 4 * (Kv p.2 (w p.1) * (Real.cos p.1⁻¹ * -(p.1 ^ 2)⁻¹))| ≤ ‖p‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_pow, abs_inv, abs_pow]
      have hc := Real.abs_cos_le_one p.1⁻¹
      have hk := abs_Kv_le p.2 (w p.1)
      calc |p.1| ^ 4 * (|Kv p.2 (w p.1)| * (|Real.cos p.1⁻¹| * (|p.1| ^ 2)⁻¹))
          ≤ |p.1| ^ 4 * (1 * (1 * (|p.1| ^ 2)⁻¹)) := by gcongr
        _ = |p.1| ^ 2 := by field_simp
        _ ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    calc |4 * p.1 ^ 3 * K p.2 (w p.1) + p.1 ^ 4 * (Kv p.2 (w p.1) * (Real.cos p.1⁻¹ * -(p.1 ^ 2)⁻¹))|
        ≤ |4 * p.1 ^ 3 * K p.2 (w p.1)| +
            |p.1 ^ 4 * (Kv p.2 (w p.1) * (Real.cos p.1⁻¹ * -(p.1 ^ 2)⁻¹))| := abs_add_le _ _
      _ ≤ 4 * ‖p‖ ^ 4 + ‖p‖ ^ 2 := add_le_add t1 t2

lemma fx_zero : fx 0 = 0 := by simp [fx]
lemma fy_zero : fy 0 = 0 := by simp [fy]

lemma diff_of_bound (g : ℝ × ℝ → ℝ) (g0 : g 0 = 0) (n : ℕ) (hn : 1 < n) (m : ℕ) (hm : 1 < m)
    (C : ℝ) (hg : ∀ p, |g p| ≤ C * ‖p‖ ^ n + ‖p‖ ^ m) : DifferentiableAt ℝ g 0 := by
  refine ⟨0, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp [g0]
  have h1 : (fun p : ℝ × ℝ => g p) =O[𝓝 0] fun p => C * ‖p‖ ^ n + ‖p‖ ^ m := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hg p).trans (le_abs_self _)
  refine h1.trans_isLittleO ?_
  exact ((isLittleO_norm_pow_id hn).const_mul_left C).add (isLittleO_norm_pow_id hm)

lemma def1 : TwiceDiffDef1 f 0 := by
  intro v hv
  rcases hv with rfl | hv
  · refine ⟨Eventually.of_forall fun p => (hasLineDeriv_x p).lineDifferentiableAt, ?_⟩
    have e : (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) = fx :=
      funext fun p => (hasLineDeriv_x p).lineDeriv
    rw [e]
    exact diff_of_bound fx fx_zero 4 (by norm_num) 2 (by norm_num) 4 abs_fx_le
  · rw [Set.mem_singleton_iff] at hv
    subst hv
    refine ⟨Eventually.of_forall fun p => (hasLineDeriv_y p).lineDifferentiableAt, ?_⟩
    have e : (fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) = fy :=
      funext fun p => (hasLineDeriv_y p).lineDeriv
    rw [e]
    exact diff_of_bound fy fy_zero 4 (by norm_num) 4 (by norm_num) 0
      (fun p => by simpa using abs_fy_le p)

lemma not_diff (t : ℝ) (ht : t ≠ 0) (hs : Real.sin t⁻¹ = 0) (hc : Real.cos t⁻¹ ≠ 0) :
    ¬ DifferentiableAt ℝ f (t, 0) := by
  intro hd
  have hF := hd.hasFDerivAt
  set L := fderiv ℝ f (t, 0)
  have hx0 : HasLineDerivAt ℝ f 0 (t, 0) ((1 : ℝ), (0 : ℝ)) := by
    unfold HasLineDerivAt
    have e : (fun s : ℝ => f ((t, 0) + s • ((1 : ℝ), (0 : ℝ)))) = fun _ => (0 : ℝ) := by
      funext s; simp [f, K_zero_left]
    rw [e]; exact hasDerivAt_const _ _
  have hy0 : HasLineDerivAt ℝ f 0 (t, 0) ((0 : ℝ), (1 : ℝ)) := by
    unfold HasLineDerivAt
    have e : (fun s : ℝ => f ((t, 0) + s • ((0 : ℝ), (1 : ℝ)))) = fun _ => (0 : ℝ) := by
      funext s; simp [f, w, hs, K_zero_right]
    rw [e]; exact hasDerivAt_const _ _
  have L10 : L ((1 : ℝ), (0 : ℝ)) = 0 := (hF.hasLineDerivAt _).unique hx0
  have L01 : L ((0 : ℝ), (1 : ℝ)) = 0 := (hF.hasLineDerivAt _).unique hy0
  have L11 : L ((1 : ℝ), (1 : ℝ)) = 0 := by
    have : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, L10, L01, add_zero]
  have hd11 := hF.hasLineDerivAt ((1 : ℝ), (1 : ℝ))
  rw [L11] at hd11
  unfold HasLineDerivAt at hd11
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd11
  have hwt := w_hasDerivAt ht
  rw [hasDerivAt_iff_tendsto_slope_zero] at hwt
  set c := Real.cos t⁻¹ * -(t ^ 2)⁻¹ with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef]; exact mul_ne_zero hc (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 ht)))
  have wt : w t = 0 := hs
  set q : ℝ → ℝ := fun s => s⁻¹ • (w (t + s) - w t) with hq
  have hlim : Tendsto (fun s : ℝ => (t + s) ^ 4 * (q s / (1 + q s ^ 2))) (𝓝[≠] 0)
      (𝓝 (t ^ 4 * (c / (1 + c ^ 2)))) := by
    have ht' : Tendsto (fun s : ℝ => t + s) (𝓝[≠] 0) (𝓝 t) := by
      have : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 (t + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (ht'.pow 4).mul (hwt.div (tendsto_const_nhds.add (hwt.pow 2)) ?_)
    positivity
  have heq : (fun s : ℝ => s⁻¹ • (f ((t, 0) + (0 + s) • ((1 : ℝ), (1 : ℝ))) -
      f ((t, 0) + (0 : ℝ) • ((1 : ℝ), (1 : ℝ))))) =ᶠ[𝓝[≠] 0]
      fun s => (t + s) ^ 4 * (q s / (1 + q s ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs0
    have hs0' : s ≠ 0 := hs0
    simp only [hq, wt, sub_zero, smul_eq_mul, zero_add, zero_smul, add_zero]
    simp only [f, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, zero_add, K]
    have hW : w (t + s) = s * (s⁻¹ * w (t + s)) := by field_simp
    set W := s⁻¹ * w (t + s)
    rw [hW]
    have h1 : 0 < 1 + W ^ 2 := by positivity
    field_simp
    ring
  have h0 := (hd11.congr' heq)
  have heq0 := tendsto_nhds_unique h0 hlim
  have hpos : 0 < 1 + c ^ 2 := by positivity
  have hne : t ^ 4 * (c / (1 + c ^ 2)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 4 ht) (div_ne_zero hc0 hpos.ne')
  exact hne heq0.symm

lemma not_def2 : ¬ TwiceDiffDef2 f 0 := by
  rintro ⟨hdiff, -⟩
  have hseq : Tendsto (fun j : ℕ => ((((j : ℝ) * Real.pi)⁻¹, (0 : ℝ)) : ℝ × ℝ)) atTop
      (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
  have hev := (hseq.eventually hdiff).and (eventually_ge_atTop 1)
  obtain ⟨j, hj, hj1⟩ := hev.exists
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
  have ht : ((j : ℝ) * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_pos hjpos Real.pi_pos).ne'
  refine not_diff _ ht ?_ ?_ hj
  · rw [inv_inv]; exact Real.sin_nat_mul_pi j
  · rw [inv_inv, Real.cos_nat_mul_pi]
    exact pow_ne_zero _ (by norm_num)

lemma bullet1 : ∃ f : ℝ × ℝ → ℝ, TwiceDiffDef1 f 0 ∧ ¬ TwiceDiffDef2 f 0 :=
  ⟨f, def1, not_def2⟩

end MO351201Parent

namespace MO351201Taylor

open Filter Topology Asymptotics OMA.S_mo_351201_c2

/-- 1D MVT helper: if `φ` has derivative `φ'` on `(-δ, δ)` and `|t| < δ`, then there exists
`c` with `|c| ≤ |t|` such that `φ t - φ 0 = t * φ' c`. -/
lemma mvt_origin {φ φ' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ s : ℝ, |s| < δ → HasDerivAt φ (φ' s) s)
    (t : ℝ) (ht : |t| < δ) :
    ∃ c : ℝ, |c| ≤ |t| ∧ φ t - φ 0 = t * φ' c := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hcont : ContinuousOn φ (Set.Icc t 0) := fun s hs =>
      (hderiv s (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, (abs_lt.mp ht).1])).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo t 0, HasDerivAt φ (φ' s) s := fun s hs =>
      hderiv s (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, (abs_lt.mp ht).1])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hneg hcont hdiff
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_neg hneg, abs_of_neg hc.2]; linarith [hc.1]
    · have ht0 : (0 : ℝ) - t ≠ 0 := by linarith
      rw [eq_div_iff ht0] at hslope
      linarith
  · exact ⟨0, le_rfl, by simp⟩
  · have hcont : ContinuousOn φ (Set.Icc 0 t) := fun s hs =>
      (hderiv s (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, (abs_lt.mp ht).2])).continuousAt.continuousWithinAt
    have hdiff : ∀ s ∈ Set.Ioo 0 t, HasDerivAt φ (φ' s) s := fun s hs =>
      hderiv s (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, (abs_lt.mp ht).2])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hpos hcont hdiff
    refine ⟨c, ?_, ?_⟩
    · rw [abs_of_pos hpos, abs_of_pos hc.1]; linarith [hc.2]
    · have ht0 : t - (0 : ℝ) ≠ 0 := by linarith
      rw [eq_div_iff ht0] at hslope
      linarith

lemma clm_prod_apply (L : ℝ × ℝ →L[ℝ] ℝ) (h : ℝ × ℝ) :
    L h = L ((1 : ℝ), (0 : ℝ)) * h.1 + L ((0 : ℝ), (1 : ℝ)) * h.2 := by
  have heq : h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [heq]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma taylor_peano_order_xy (f : ℝ × ℝ → ℝ) (x₀ : ℝ × ℝ) (hdef : TwiceDiffDef1 f x₀) :
    (fun h : ℝ × ℝ =>
      f (x₀ + h) -
        (f x₀ +
          lineDeriv ℝ f x₀ ((1 : ℝ), (0 : ℝ)) * h.1 +
          lineDeriv ℝ f x₀ ((0 : ℝ), (1 : ℝ)) * h.2 +
          (1 / 2 : ℝ) *
            (fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((1 : ℝ), (0 : ℝ)) * h.1 ^ 2 +
             2 * fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ)) *
               h.1 * h.2 +
             fderiv ℝ (fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ)) * h.2 ^ 2)))
      =o[𝓝 0] (fun h : ℝ × ℝ => ‖h‖ ^ 2) := by
  have h1 := hdef ((1 : ℝ), (0 : ℝ)) (by simp)
  have h2 := hdef ((0 : ℝ), (1 : ℝ)) (by simp)
  set fx : ℝ × ℝ → ℝ := fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))
  set fy : ℝ × ℝ → ℝ := fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))
  set Lx := fderiv ℝ fx x₀
  set Ly := fderiv ℝ fy x₀
  set fxx := Lx ((1 : ℝ), (0 : ℝ))
  set fxy := Lx ((0 : ℝ), (1 : ℝ))
  set fyx := Ly ((1 : ℝ), (0 : ℝ))
  set fyy := Ly ((0 : ℝ), (1 : ℝ))
  set g : ℝ × ℝ → ℝ := fun h =>
    f (x₀ + h) -
      (f x₀ + fx x₀ * h.1 + fy x₀ * h.2 +
        (1 / 2 : ℝ) * (fxx * h.1 ^ 2 + 2 * fxy * h.1 * h.2 + fyy * h.2 ^ 2))
  obtain ⟨δ₀, hδ₀, hnbhd⟩ := Metric.eventually_nhds_iff.mp (h1.1.and h2.1)
  have hLx : (fun h : ℝ × ℝ => fx (x₀ + h) - fx x₀ - Lx h) =o[𝓝 0] (fun h => h) :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp h1.2.hasFDerivAt
  have hLy : (fun h : ℝ × ℝ => fy (x₀ + h) - fy x₀ - Ly h) =o[𝓝 0] (fun h => h) :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp h2.2.hasFDerivAt
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := by linarith
  have hbLx := hLx.bound hc2
  have hbLy := hLy.bound hc2
  obtain ⟨δ₁, hδ₁, hB1⟩ := Metric.eventually_nhds_iff.mp (hbLx.and hbLy)
  set δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun h hh => ?_⟩
  simp only [dist_zero_right] at hh
  have hh1 : |h.1| < δ := (norm_fst_le h).trans_lt hh
  have hh2 : |h.2| < δ := (norm_snd_le h).trans_lt hh
  have hderiv_x : ∀ s : ℝ, |s| < δ →
      HasDerivAt (fun t => g (t, h.2)) (fx (x₀ + (s, h.2)) - fx x₀ - fxx * s - fxy * h.2) s := by
    intro s hs
    have hdist : dist (x₀ + (s, h.2)) x₀ < δ₀ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (max_lt hs hh2).trans_le (min_le_left _ _)
    have hld := (hnbhd hdist).1.hasLineDerivAt
    unfold HasLineDerivAt at hld
    have hf_s : HasDerivAt (fun t => f (x₀ + (t, h.2))) (fx (x₀ + (s, h.2))) s := by
      have hld0 : HasDerivAt (fun t : ℝ => f (x₀ + (s, h.2) + t • ((1 : ℝ), (0 : ℝ))))
          (fx (x₀ + (s, h.2))) ((-s) + s) := by rwa [neg_add_cancel]
      have hcomp := hld0.comp s ((hasDerivAt_id' s).const_add (-s))
      simp only [mul_one] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      dsimp only [Function.comp_apply]; congr 1; ext <;> simp
    have hpoly : HasDerivAt
        (fun t : ℝ => f x₀ + fx x₀ * t + fy x₀ * h.2 +
          (1 / 2 : ℝ) * (fxx * t ^ 2 + 2 * fxy * t * h.2 + fyy * h.2 ^ 2))
        (fx x₀ + fxx * s + fxy * h.2) s := by
      have h1d := (hasDerivAt_const s (f x₀)).add ((hasDerivAt_id s).const_mul (fx x₀))
      have h2d := h1d.add (hasDerivAt_const s (fy x₀ * h.2))
      have h3d := ((hasDerivAt_pow 2 s).const_mul fxx).add
        (((hasDerivAt_id s).const_mul (2 * fxy)).mul_const h.2)
      have h4d := (h3d.add (hasDerivAt_const s (fyy * h.2 ^ 2))).const_mul (1 / 2 : ℝ)
      refine (h2d.add h4d).congr_deriv ?_
      ring
    refine (hf_s.sub hpoly).congr_deriv ?_
    ring
  obtain ⟨ξ, hξ_le, hmvt_x⟩ := mvt_origin hδ hderiv_x h.1 hh1
  have hderiv_y : ∀ s : ℝ, |s| < δ →
      HasDerivAt (fun t => g (0, t)) (fy (x₀ + (0, s)) - fy x₀ - fyy * s) s := by
    intro s hs
    have hdist : dist (x₀ + (0, s)) x₀ < δ₀ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      have h0 : |(0 : ℝ)| < δ := by simpa using hδ
      exact (max_lt h0 hs).trans_le (min_le_left _ _)
    have hld := (hnbhd hdist).2.hasLineDerivAt
    unfold HasLineDerivAt at hld
    have hf_s : HasDerivAt (fun t => f (x₀ + (0, t))) (fy (x₀ + (0, s))) s := by
      have hld0 : HasDerivAt (fun t : ℝ => f (x₀ + (0, s) + t • ((0 : ℝ), (1 : ℝ))))
          (fy (x₀ + (0, s))) ((-s) + s) := by rwa [neg_add_cancel]
      have hcomp := hld0.comp s ((hasDerivAt_id' s).const_add (-s))
      simp only [mul_one] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      dsimp only [Function.comp_apply]; congr 1; ext <;> simp
    have hpoly : HasDerivAt
        (fun t : ℝ => f x₀ + fx x₀ * 0 + fy x₀ * t +
          (1 / 2 : ℝ) * (fxx * 0 ^ 2 + 2 * fxy * 0 * t + fyy * t ^ 2))
        (fy x₀ + fyy * s) s := by
      have h1d := (hasDerivAt_const s (f x₀ + fx x₀ * 0)).add ((hasDerivAt_id s).const_mul (fy x₀))
      have h2d := ((hasDerivAt_pow 2 s).const_mul fyy).const_add (fxx * 0 ^ 2 + 2 * fxy * 0 * 0)
      have h3d : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (fxx * 0 ^ 2 + 2 * fxy * 0 * t + fyy * t ^ 2))
          ((1 / 2 : ℝ) * (fyy * (2 * s ^ 1))) s := by
        have : (fun t : ℝ => (1 / 2 : ℝ) * (fxx * 0 ^ 2 + 2 * fxy * 0 * t + fyy * t ^ 2)) =
            fun t : ℝ => (1 / 2 : ℝ) * (fxx * 0 ^ 2 + 2 * fxy * 0 * 0 + fyy * t ^ 2) := by
          funext t; ring
        rw [this]
        exact h2d.const_mul (1 / 2 : ℝ)
      refine (h1d.add h3d).congr_deriv ?_
      ring
    refine (hf_s.sub hpoly).congr_deriv ?_
    ring
  obtain ⟨η, hη_le, hmvt_y⟩ := mvt_origin hδ hderiv_y h.2 hh2
  have hg0 : g (0, 0) = 0 := by
    have h0 : x₀ + ((0 : ℝ), (0 : ℝ)) = x₀ := by ext <;> simp
    simp [g, h0]
  have hξ_norm : ‖(ξ, h.2)‖ ≤ ‖h‖ := by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max hξ_le le_rfl
  have hξ_lt : dist (ξ, h.2) 0 < δ₁ := by
    rw [dist_zero_right]
    exact hξ_norm.trans_lt (hh.trans_le (min_le_right _ _))
  have hη_norm : ‖((0 : ℝ), η)‖ ≤ ‖h‖ := by
    rw [Prod.norm_def, Prod.norm_def, norm_zero]
    exact max_le (le_max_of_le_left (norm_nonneg h.1)) (hη_le.trans (le_max_right _ _))
  have hη_lt : dist ((0 : ℝ), η) 0 < δ₁ := by
    rw [dist_zero_right]
    exact hη_norm.trans_lt (hh.trans_le (min_le_right _ _))
  have hgx_bound : |fx (x₀ + (ξ, h.2)) - fx x₀ - fxx * ξ - fxy * h.2| ≤ (c / 2) * ‖h‖ := by
    have hb := (hB1 hξ_lt).1
    rw [clm_prod_apply Lx (ξ, h.2)] at hb
    have heq : fx (x₀ + (ξ, h.2)) - fx x₀ - fxx * ξ - fxy * h.2 =
        fx (x₀ + (ξ, h.2)) - fx x₀ - (fxx * ξ + fxy * h.2) := by ring
    rw [heq]
    calc |fx (x₀ + (ξ, h.2)) - fx x₀ - (fxx * ξ + fxy * h.2)|
        ≤ (c / 2) * ‖(ξ, h.2)‖ := by simpa [Real.norm_eq_abs] using hb
      _ ≤ (c / 2) * ‖h‖ := mul_le_mul_of_nonneg_left hξ_norm (le_of_lt hc2)
  have hgy_bound : |fy (x₀ + (0, η)) - fy x₀ - fyy * η| ≤ (c / 2) * ‖h‖ := by
    have hb := (hB1 hη_lt).2
    rw [clm_prod_apply Ly (0, η)] at hb
    have heq : fy (x₀ + (0, η)) - fy x₀ - fyy * η =
        fy (x₀ + (0, η)) - fy x₀ - (fyx * 0 + fyy * η) := by ring
    rw [heq]
    calc |fy (x₀ + (0, η)) - fy x₀ - (fyx * 0 + fyy * η)|
        ≤ (c / 2) * ‖((0 : ℝ), η)‖ := by simpa [Real.norm_eq_abs] using hb
      _ ≤ (c / 2) * ‖h‖ := mul_le_mul_of_nonneg_left hη_norm (le_of_lt hc2)
  have hpart1 : |g h - g (0, h.2)| ≤ (c / 2) * ‖h‖ ^ 2 := by
    have : g h = g (h.1, h.2) := rfl
    rw [this, hmvt_x, abs_mul]
    calc |h.1| * |fx (x₀ + (ξ, h.2)) - fx x₀ - fxx * ξ - fxy * h.2|
        ≤ ‖h‖ * ((c / 2) * ‖h‖) :=
          mul_le_mul (norm_fst_le h) hgx_bound (abs_nonneg _) (norm_nonneg h)
      _ = (c / 2) * ‖h‖ ^ 2 := by ring
  have hpart2 : |g (0, h.2)| ≤ (c / 2) * ‖h‖ ^ 2 := by
    have : g (0, h.2) = g (0, h.2) - g (0, 0) := by rw [hg0, sub_zero]
    rw [this, hmvt_y, abs_mul]
    calc |h.2| * |fy (x₀ + (0, η)) - fy x₀ - fyy * η|
        ≤ ‖h‖ * ((c / 2) * ‖h‖) :=
          mul_le_mul (norm_snd_le h) hgy_bound (abs_nonneg _) (norm_nonneg h)
      _ = (c / 2) * ‖h‖ ^ 2 := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]
  calc |g h| = |(g h - g (0, h.2)) + g (0, h.2)| := by ring_nf
    _ ≤ |g h - g (0, h.2)| + |g (0, h.2)| := abs_add_le _ _
    _ ≤ (c / 2) * ‖h‖ ^ 2 + (c / 2) * ‖h‖ ^ 2 := add_le_add hpart1 hpart2
    _ = c * ‖h‖ ^ 2 := by ring

lemma swap_twiceDiffDef1 (f : ℝ × ℝ → ℝ) (x₀ : ℝ × ℝ) (hdef : TwiceDiffDef1 f x₀) :
    TwiceDiffDef1 (fun p => f (p.2, p.1)) (x₀.2, x₀.1) := by
  let sw : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hld_eq : ∀ (p v : ℝ × ℝ),
      HasLineDerivAt ℝ (fun q => f (q.2, q.1)) (lineDeriv ℝ f (p.2, p.1) (v.2, v.1)) p v ↔
      HasLineDerivAt ℝ f (lineDeriv ℝ f (p.2, p.1) (v.2, v.1)) (p.2, p.1) (v.2, v.1) := by
    intro p v
    unfold HasLineDerivAt
    have heq : (fun t : ℝ => f ((p + t • v).2, (p + t • v).1)) =
        fun t : ℝ => f ((p.2, p.1) + t • (v.2, v.1)) := by
      funext t; congr 1
    rw [heq]
  intro v hv
  rcases hv with rfl | hv
  · have h2 := hdef ((0 : ℝ), (1 : ℝ)) (by simp)
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt sw (x₀.2, x₀.1) := sw.continuous.continuousAt
      filter_upwards [hcont.eventually h2.1] with p hp
      exact ((hld_eq p (1, 0)).mpr hp.hasLineDerivAt).lineDifferentiableAt
    · have heq : (fun p : ℝ × ℝ => lineDeriv ℝ (fun q => f (q.2, q.1)) p ((1 : ℝ), (0 : ℝ))) =ᶠ[𝓝 (x₀.2, x₀.1)]
          ((fun p : ℝ × ℝ => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) ∘ sw) := by
        have hcont : ContinuousAt sw (x₀.2, x₀.1) := sw.continuous.continuousAt
        filter_upwards [hcont.eventually h2.1] with p hp
        exact ((hld_eq p (1, 0)).mpr hp.hasLineDerivAt).lineDeriv
      exact (h2.2.comp (x₀.2, x₀.1) sw.differentiableAt).congr_of_eventuallyEq heq
  · rw [Set.mem_singleton_iff] at hv
    subst hv
    have h1 := hdef ((1 : ℝ), (0 : ℝ)) (by simp)
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt sw (x₀.2, x₀.1) := sw.continuous.continuousAt
      filter_upwards [hcont.eventually h1.1] with p hp
      exact ((hld_eq p (0, 1)).mpr hp.hasLineDerivAt).lineDifferentiableAt
    · have heq : (fun p : ℝ × ℝ => lineDeriv ℝ (fun q => f (q.2, q.1)) p ((0 : ℝ), (1 : ℝ))) =ᶠ[𝓝 (x₀.2, x₀.1)]
          ((fun p : ℝ × ℝ => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) ∘ sw) := by
        have hcont : ContinuousAt sw (x₀.2, x₀.1) := sw.continuous.continuousAt
        filter_upwards [hcont.eventually h1.1] with p hp
        exact ((hld_eq p (0, 1)).mpr hp.hasLineDerivAt).lineDeriv
      exact (h1.2.comp (x₀.2, x₀.1) sw.differentiableAt).congr_of_eventuallyEq heq

lemma bullet2 (f : ℝ × ℝ → ℝ) (x₀ : ℝ × ℝ) (hdef : TwiceDiffDef1 f x₀) :
    DifferentiableAt ℝ f x₀ ∧
    fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ)) =
      fderiv ℝ (fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) x₀ ((1 : ℝ), (0 : ℝ)) ∧
    (fun h : ℝ × ℝ =>
      f (x₀ + h) -
        (f x₀ +
          lineDeriv ℝ f x₀ ((1 : ℝ), (0 : ℝ)) * h.1 +
          lineDeriv ℝ f x₀ ((0 : ℝ), (1 : ℝ)) * h.2 +
          (1 / 2 : ℝ) *
            (fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((1 : ℝ), (0 : ℝ)) * h.1 ^ 2 +
             2 * fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ)) *
               h.1 * h.2 +
             fderiv ℝ (fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ)) * h.2 ^ 2)))
      =o[𝓝 0] (fun h : ℝ × ℝ => ‖h‖ ^ 2) := by
  have htaylor := taylor_peano_order_xy f x₀ hdef
  have hdiff : DifferentiableAt ℝ f x₀ := by
    let L : ℝ × ℝ →L[ℝ] ℝ :=
      (lineDeriv ℝ f x₀ ((1 : ℝ), (0 : ℝ))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (lineDeriv ℝ f x₀ ((0 : ℝ), (1 : ℝ))) • ContinuousLinearMap.snd ℝ ℝ ℝ
    refine ⟨L, ?_⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    set Q : ℝ × ℝ → ℝ := fun h =>
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((1 : ℝ), (0 : ℝ)) * h.1 ^ 2 +
         2 * fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ)) *
           h.1 * h.2 +
         fderiv ℝ (fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ)) * h.2 ^ 2)
    have hsplit : (fun h : ℝ × ℝ => f (x₀ + h) - f x₀ - L h) =
        fun h : ℝ × ℝ =>
          (f (x₀ + h) - (f x₀ + lineDeriv ℝ f x₀ ((1 : ℝ), (0 : ℝ)) * h.1 +
            lineDeriv ℝ f x₀ ((0 : ℝ), (1 : ℝ)) * h.2 + Q h)) + Q h := by
      funext h; simp [L]; ring
    rw [hsplit]
    have h1o : (fun h : ℝ × ℝ => ‖h‖ ^ 2) =o[𝓝 0] (fun h : ℝ × ℝ => h) :=
      isLittleO_norm_pow_id (by norm_num)
    have hQo : Q =o[𝓝 0] (fun h : ℝ × ℝ => h) := by
      set C := (1 / 2 : ℝ) *
        (|fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((1 : ℝ), (0 : ℝ))| +
         2 * |fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ))| +
         |fderiv ℝ (fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ))|)
      have hQbig : Q =O[𝓝 0] (fun h : ℝ × ℝ => ‖h‖ ^ 2) := by
        refine IsBigO.of_bound C (Eventually.of_forall fun h => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]
        have h1n : |h.1| ≤ ‖h‖ := norm_fst_le h
        have h2n : |h.2| ≤ ‖h‖ := norm_snd_le h
        have h12 : |h.1 * h.2| ≤ ‖h‖ ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul h1n h2n (abs_nonneg _) (norm_nonneg _)
        have h1sq : |h.1 ^ 2| ≤ ‖h‖ ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1n 2
        have h2sq : |h.2 ^ 2| ≤ ‖h‖ ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h2n 2
        unfold Q
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc (1 / 2 : ℝ) *
              |fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (1, 0) * h.1 ^ 2 +
               2 * fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (0, 1) * h.1 * h.2 +
               fderiv ℝ (fun p => lineDeriv ℝ f p (0, 1)) x₀ (0, 1) * h.2 ^ 2|
            ≤ (1 / 2 : ℝ) *
              (|fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (1, 0)| * |h.1 ^ 2| +
               2 * |fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (0, 1)| * |h.1 * h.2| +
               |fderiv ℝ (fun p => lineDeriv ℝ f p (0, 1)) x₀ (0, 1)| * |h.2 ^ 2|) := by
              gcongr
              have := abs_add_le
                (fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (1, 0) * h.1 ^ 2 +
                  2 * fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (0, 1) * h.1 * h.2)
                (fderiv ℝ (fun p => lineDeriv ℝ f p (0, 1)) x₀ (0, 1) * h.2 ^ 2)
              have := abs_add_le
                (fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (1, 0) * h.1 ^ 2)
                (2 * fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (0, 1) * h.1 * h.2)
              simp only [abs_mul, mul_assoc, abs_two] at *
              linarith
          _ ≤ (1 / 2 : ℝ) *
              (|fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (1, 0)| * ‖h‖ ^ 2 +
               2 * |fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (0, 1)| * ‖h‖ ^ 2 +
               |fderiv ℝ (fun p => lineDeriv ℝ f p (0, 1)) x₀ (0, 1)| * ‖h‖ ^ 2) := by
              gcongr
          _ = C * ‖h‖ ^ 2 := by ring
      exact hQbig.trans_isLittleO h1o
    exact (htaylor.trans h1o).add hQo
  have hyoung :
      fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀ ((0 : ℝ), (1 : ℝ)) =
        fderiv ℝ (fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) x₀ ((1 : ℝ), (0 : ℝ)) := by
    let sw : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
    let f' : ℝ × ℝ → ℝ := fun p => f (p.2, p.1)
    have hdef' := swap_twiceDiffDef1 f x₀ hdef
    have htaylor' := taylor_peano_order_xy f' (x₀.2, x₀.1) hdef'
    have h1 := hdef ((1 : ℝ), (0 : ℝ)) (by simp)
    have h2 := hdef ((0 : ℝ), (1 : ℝ)) (by simp)
    have hfx'_eq : (fun p : ℝ × ℝ => lineDeriv ℝ f' p ((1 : ℝ), (0 : ℝ))) =ᶠ[𝓝 (x₀.2, x₀.1)]
        fun p => lineDeriv ℝ f (sw p) ((0 : ℝ), (1 : ℝ)) := by
      filter_upwards [sw.continuous.continuousAt.eventually h2.1] with p hp
      have hld := hp.hasLineDerivAt
      have heq : (fun t : ℝ => f' (p + t • ((1 : ℝ), (0 : ℝ)))) =
          fun t : ℝ => f (sw p + t • ((0 : ℝ), (1 : ℝ))) := by
        funext t; rfl
      have hld' : HasLineDerivAt ℝ f' (lineDeriv ℝ f (sw p) ((0 : ℝ), (1 : ℝ))) p ((1 : ℝ), (0 : ℝ)) := by
        unfold HasLineDerivAt
        rw [heq]
        exact hld
      exact hld'.lineDeriv
    have hfy'_eq : (fun p : ℝ × ℝ => lineDeriv ℝ f' p ((0 : ℝ), (1 : ℝ))) =ᶠ[𝓝 (x₀.2, x₀.1)]
        fun p => lineDeriv ℝ f (sw p) ((1 : ℝ), (0 : ℝ)) := by
      filter_upwards [sw.continuous.continuousAt.eventually h1.1] with p hp
      have hld := hp.hasLineDerivAt
      have heq : (fun t : ℝ => f' (p + t • ((0 : ℝ), (1 : ℝ)))) =
          fun t : ℝ => f (sw p + t • ((1 : ℝ), (0 : ℝ))) := by
        funext t; rfl
      have hld' : HasLineDerivAt ℝ f' (lineDeriv ℝ f (sw p) ((1 : ℝ), (0 : ℝ))) p ((0 : ℝ), (1 : ℝ)) := by
        unfold HasLineDerivAt
        rw [heq]
        exact hld
      exact hld'.lineDeriv
    have hfx'_0 : lineDeriv ℝ f' (x₀.2, x₀.1) ((1 : ℝ), (0 : ℝ)) =
        lineDeriv ℝ f x₀ ((0 : ℝ), (1 : ℝ)) := hfx'_eq.eq_of_nhds
    have hfy'_0 : lineDeriv ℝ f' (x₀.2, x₀.1) ((0 : ℝ), (1 : ℝ)) =
        lineDeriv ℝ f x₀ ((1 : ℝ), (0 : ℝ)) := hfy'_eq.eq_of_nhds
    have hfderiv_x' : fderiv ℝ (fun p => lineDeriv ℝ f' p ((1 : ℝ), (0 : ℝ))) (x₀.2, x₀.1) =
        (fderiv ℝ (fun p => lineDeriv ℝ f p ((0 : ℝ), (1 : ℝ))) x₀).comp sw.toContinuousLinearMap := by
      rw [hfx'_eq.fderiv_eq]
      exact (h2.2.hasFDerivAt.comp (x₀.2, x₀.1) sw.hasFDerivAt).fderiv
    have hfderiv_y' : fderiv ℝ (fun p => lineDeriv ℝ f' p ((0 : ℝ), (1 : ℝ))) (x₀.2, x₀.1) =
        (fderiv ℝ (fun p => lineDeriv ℝ f p ((1 : ℝ), (0 : ℝ))) x₀).comp sw.toContinuousLinearMap := by
      rw [hfy'_eq.fderiv_eq]
      exact (h1.2.hasFDerivAt.comp (x₀.2, x₀.1) sw.hasFDerivAt).fderiv
    have hsw_comp : Tendsto sw (𝓝 (0 : ℝ × ℝ)) (𝓝 0) := by
      have h0 : sw 0 = 0 := map_zero sw
      simpa [h0] using (sw.continuous.continuousAt (x := (0 : ℝ × ℝ))).tendsto
    have htaylor_sw := htaylor'.comp_tendsto hsw_comp
    have hnorm_sw : (fun h : ℝ × ℝ => ‖sw h‖ ^ 2) = fun h : ℝ × ℝ => ‖h‖ ^ 2 := by
      funext h; simp [sw, Prod.norm_def, max_comm]
    rw [Function.comp_def, Function.comp_def, hnorm_sw] at htaylor_sw
    have hdiff_o := htaylor_sw.sub htaylor
    have hsimp : (fun h : ℝ × ℝ =>
        (f' ((x₀.2, x₀.1) + sw h) -
          (f' (x₀.2, x₀.1) +
            lineDeriv ℝ f' (x₀.2, x₀.1) (1, 0) * (sw h).1 +
            lineDeriv ℝ f' (x₀.2, x₀.1) (0, 1) * (sw h).2 +
            (1 / 2 : ℝ) *
              (fderiv ℝ (fun p => lineDeriv ℝ f' p (1, 0)) (x₀.2, x₀.1) (1, 0) * (sw h).1 ^ 2 +
               2 * fderiv ℝ (fun p => lineDeriv ℝ f' p (1, 0)) (x₀.2, x₀.1) (0, 1) *
                 (sw h).1 * (sw h).2 +
               fderiv ℝ (fun p => lineDeriv ℝ f' p (0, 1)) (x₀.2, x₀.1) (0, 1) * (sw h).2 ^ 2))) -
        (f (x₀ + h) -
          (f x₀ +
            lineDeriv ℝ f x₀ (1, 0) * h.1 +
            lineDeriv ℝ f x₀ (0, 1) * h.2 +
            (1 / 2 : ℝ) *
              (fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (1, 0) * h.1 ^ 2 +
               2 * fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (0, 1) * h.1 * h.2 +
               fderiv ℝ (fun p => lineDeriv ℝ f p (0, 1)) x₀ (0, 1) * h.2 ^ 2)))) =
        fun h : ℝ × ℝ =>
          (fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (0, 1) -
           fderiv ℝ (fun p => lineDeriv ℝ f p (0, 1)) x₀ (1, 0)) * (h.1 * h.2) := by
      funext h
      rw [hfx'_0, hfy'_0, hfderiv_x', hfderiv_y']
      simp only [f', sw, ContinuousLinearEquiv.prodComm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Prod.fst_add, Prod.snd_add, Prod.swap_prod_mk,
        Prod.fst_swap, Prod.snd_swap]
      have hxh : (x₀.1 + h.1, x₀.2 + h.2) = x₀ + h := rfl
      rw [hxh]
      ring
    rw [hsimp] at hdiff_o
    by_contra hne
    set d := fderiv ℝ (fun p => lineDeriv ℝ f p (1, 0)) x₀ (0, 1) -
      fderiv ℝ (fun p => lineDeriv ℝ f p (0, 1)) x₀ (1, 0)
    have hdpos : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.mp (hdiff_o.bound (half_pos hdpos))
    set t := δ / 2
    have htpos : 0 < t := half_pos hδ
    have hdist : dist (t, t) (0 : ℝ × ℝ) < δ := by
      rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, abs_of_pos htpos, max_self]
      exact half_lt_self hδ
    have hbt := hB hdist
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, abs_of_pos htpos,
      max_self, abs_mul, abs_of_pos (mul_pos htpos htpos), abs_of_nonneg (sq_nonneg t), ← sq] at hbt
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
    nlinarith
  exact ⟨hdiff, hyoung, htaylor⟩

end MO351201Taylor

theorem OMA.solution : type_of% @OMA.S_mo_351201_c2.main :=
  ⟨MO351201Parent.bullet1, MO351201Taylor.bullet2⟩
