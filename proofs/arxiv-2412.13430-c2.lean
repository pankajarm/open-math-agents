import OMAStatements.S_arxiv_2412_13430_c2
import Mathlib

namespace W27Avg
open Set Filter Topology

private def Slope (f : ℝ → ℝ) (s m : ℝ) : Prop := ∀ r, m < r → ∀ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (f z - f s) < r

private lemma Slope.add {f g : ℝ → ℝ} {s a b : ℝ} (hf : Slope f s a) (hg : Slope g s b) :
    Slope (fun z => f z + g z) s (a + b) := by
  intro r hr
  filter_upwards [hf (a + (r - a - b) / 2) (by linarith), hg (b + (r - a - b) / 2) (by linarith)] with z h1 h2
  have : (z - s)⁻¹ * (f z + g z - (f s + g s)) = (z - s)⁻¹ * (f z - f s) + (z - s)⁻¹ * (g z - g s) := by ring
  rw [this]; linarith

private lemma Slope.smul {f : ℝ → ℝ} {s a c : ℝ} (hc : 0 < c) (hf : Slope f s a) :
    Slope (fun z => c * f z) s (c * a) := by
  intro r hr
  filter_upwards [hf (r / c) (by rwa [lt_div_iff₀ hc, mul_comm])] with z h1
  rw [lt_div_iff₀ hc] at h1
  calc _ = (z - s)⁻¹ * (f z - f s) * c := by ring
    _ < r := h1

private lemma Slope.mono {f g : ℝ → ℝ} {s a : ℝ} (hg : Slope g s a) (h : ∀ z, f z ≤ g z) (hs : f s = g s) :
    Slope f s a := by
  intro r hr
  filter_upwards [hg r hr, self_mem_nhdsWithin] with z h1 h2
  have : 0 < z - s := sub_pos.2 h2
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
  rw [hs]; linarith [h z]

private lemma Slope.le {f : ℝ → ℝ} {s a b : ℝ} (hf : Slope f s a) (h : a ≤ b) : Slope f s b :=
  fun r hr => hf r (h.trans_lt hr)

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private lemma slope_norm {g : ℝ → H} {g' : H} {s : ℝ} (hg : HasDerivWithinAt g g' (Ioi s) s) :
    Slope (fun z => ‖g z‖) s ‖g'‖ := by
  intro r hr
  filter_upwards [hg.limsup_slope_norm_le hr, self_mem_nhdsWithin] with z h1 h2
  have : 0 < z - s := sub_pos.2 h2
  rwa [Real.norm_of_nonneg this.le] at h1

private lemma slope_diss {g : ℝ → H} {g' : H} {s c : ℝ} (hg : HasDerivWithinAt g g' (Ioi s) s)
    (h0 : g s = 0 → g' = 0) (h : inner ℝ (g s) g' ≤ -c * ‖g s‖ ^ 2) :
    Slope (fun z => ‖g z‖) s (-c * ‖g s‖) := by
  by_cases hs : g s = 0
  · have := slope_norm hg
    rw [h0 hs] at this
    rw [hs]; simpa using this
  · have hp : 0 < ‖g s‖ := norm_pos_iff.2 hs
    have h1 := hg.norm_sq.sqrt (by positivity)
    have h2 : HasDerivWithinAt (fun z => ‖g z‖) (inner ℝ (g s) g' / ‖g s‖) (Ioi s) s := by
      convert h1 using 1
      · ext z; simp
      · simp only [Real.sqrt_sq hp.le]; field_simp
    have h3 : inner ℝ (g s) g' / ‖g s‖ ≤ -c * ‖g s‖ := by
      rw [div_le_iff₀ hp]; linarith
    intro r hr
    have h4 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h2
    filter_upwards [h4.eventually (gt_mem_nhds (h3.trans_lt hr))] with z hz
    simpa [slope, smul_eq_mul] using hz

private lemma gron {f f' : ℝ → ℝ} {δ c e T : ℝ} (hc : c ≠ 0) (hf : ContinuousOn f (Icc 0 T))
    (hs : ∀ s ∈ Ico 0 T, Slope f s (f' s)) (h0 : f 0 ≤ δ) (hb : ∀ s ∈ Ico 0 T, f' s ≤ c * f s + e) :
    ∀ t ∈ Icc 0 T, f t ≤ δ * Real.exp (c * t) + e / c * (Real.exp (c * t) - 1) := by
  intro t ht
  have := le_gronwallBound_of_liminf_deriv_right_le hf (fun s h r hr => (hs s h r hr).frequently) h0 hb t ht
  rwa [gronwallBound_of_K_ne_0 hc, sub_zero] at this

private lemma frozen [CompleteSpace K] {f : K → K} {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (hl : ∀ v w, ‖f v - f w‖ ≤ L * ‖v - w‖) (hd : ∀ v w, inner ℝ (f v - f w) (v - w) ≤ -κ * ‖v - w‖ ^ 2) :
    ∃ v, f v = 0 := by
  set τ := κ / (L ^ 2 + κ ^ 2) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ * (L ^ 2 + κ ^ 2) = κ := by rw [hτ]; field_simp
  have hq : 0 ≤ 1 - τ * κ := by
    have : 0 < L ^ 2 + κ ^ 2 := by positivity
    have : τ * κ ≤ 1 := by rw [hτ, div_mul_eq_mul_div, div_le_one this]; nlinarith
    linarith
  have hlip : LipschitzWith (Real.toNNReal (√(1 - τ * κ))) (fun v => v + τ • f v) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm, dist_eq_norm]
    have e : v + τ • f v - (w + τ • f w) = (v - w) + τ • (f v - f w) := by rw [smul_sub]; abel
    rw [e]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hq, norm_add_sq_real, norm_smul, inner_smul_right, real_inner_comm, mul_pow,
      Real.norm_of_nonneg hτ0.le]
    have h1 := hd v w
    have h2 : ‖f v - f w‖ ^ 2 ≤ L ^ 2 * ‖v - w‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hl v w) 2
    have h3 : τ ^ 2 * ‖f v - f w‖ ^ 2 ≤ τ ^ 2 * (L ^ 2 * ‖v - w‖ ^ 2) := by gcongr
    have h4 : 2 * (τ * inner ℝ (f v - f w) (v - w)) ≤ 2 * (τ * (-κ * ‖v - w‖ ^ 2)) := by gcongr
    have h5 : τ ^ 2 * L ^ 2 ≤ τ * κ := by
      nlinarith [mul_pos hτ0 hτ0, sq_nonneg κ, mul_nonneg (mul_pos hτ0 hτ0).le (sq_nonneg κ)]
    nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖v - w‖)]
  have hc : ContractingWith (Real.toNNReal (√(1 - τ * κ))) (fun v => v + τ • f v) := by
    refine ⟨?_, hlip⟩
    rw [Real.toNNReal_lt_one, Real.sqrt_lt' one_pos]
    nlinarith [mul_pos hτ0 hκ]
  have := hc.fixedPoint_isFixedPt
  exact ⟨_, (smul_eq_zero.1 (add_eq_left.1 this)).resolve_left hτ0.ne'⟩

private theorem avg [CompleteSpace K] (B : H → K → H) (G : H → K → K) (L κ M : ℝ) (hL : 0 < L) (hκ : 0 < κ)
    (hM : ∀ U V, ‖B U V‖ ≤ M)
    (hB : ∀ U V U' V', ‖B U V - B U' V'‖ ≤ L * (‖U - U'‖ + ‖V - V'‖))
    (hG : ∀ U V U' V', ‖G U V - G U' V'‖ ≤ L * (‖U - U'‖ + ‖V - V'‖))
    (hd : ∀ U V V', inner ℝ (G U V - G U V') (V - V') ≤ -κ * ‖V - V'‖ ^ 2) :
    ∃ h : H → K, (∀ U V, G U V = 0 ↔ V = h U) ∧ (∀ U U', ‖h U - h U'‖ ≤ L / κ * ‖U - U'‖) ∧
      ∀ (T ε : ℝ) (X Xbar : ℝ → H) (Y : ℝ → K), 0 < ε →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt X (B (X t) (Y t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt Y (ε⁻¹ • G (X t) (Y t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt Xbar (B (Xbar t) (h (Xbar t))) (Icc 0 T) t) →
        Xbar 0 = X 0 →
        ∀ t ∈ Icc 0 T, ∀ C, C = L / κ * (‖Y 0 - h (X 0)‖ * Real.exp ((L + L ^ 2 / κ) * t)
            + M / (κ + L) * (Real.exp ((L + L ^ 2 / κ) * t) - 1)) →
          ‖X t - Xbar t‖ ≤ C * ε ∧
          ‖Y t - h (Xbar t)‖ ≤ Real.exp (-κ * t / ε) * ‖Y 0 - h (X 0)‖ + L / κ * (M / κ + C) * ε := by
  have hex : ∀ U, ∃ V, G U V = 0 := fun U =>
    frozen hL hκ (fun v w => by simpa using hG U v U w) (hd U)
  choose h hh using hex
  have huniq : ∀ U V, G U V = 0 → V = h U := by
    intro U V hV
    have := hd U V (h U)
    rw [hV, hh, sub_zero, inner_zero_left] at this
    have h1 : ‖V - h U‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h1 (sq_nonneg _))))
  have hhl : ∀ U U', ‖h U - h U'‖ ≤ L / κ * ‖U - U'‖ := by
    intro U U'
    have h1 := hd U (h U) (h U')
    have h2 := hG U (h U') U' (h U')
    rw [hh, zero_sub, inner_neg_left] at h1
    rw [hh U', sub_zero, sub_self, norm_zero, add_zero] at h2
    have h3 := real_inner_le_norm (G U (h U')) (h U - h U')
    have h4 : κ * ‖h U - h U'‖ ^ 2 ≤ L * ‖U - U'‖ * ‖h U - h U'‖ := by
      nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (h U - h U'))]
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    rcases (norm_nonneg (h U - h U')).eq_or_lt with h5 | h5
    · rw [← h5]; simp; positivity
    · nlinarith
  refine ⟨h, fun U V => ⟨huniq U V, fun e => e ▸ hh U⟩, hhl, ?_⟩
  intro T ε X Xbar Y hε hX hY hXb h0 t ht C hC
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hhc : Continuous h := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (L / κ)) fun U U' => ?_).continuous
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]; exact hhl U U'
  have cX : ContinuousOn X (Icc 0 T) := fun s hs => (hX s hs).continuousWithinAt
  have cXb : ContinuousOn Xbar (Icc 0 T) := fun s hs => (hXb s hs).continuousWithinAt
  have cY : ContinuousOn Y (Icc 0 T) := fun s hs => (hY s hs).continuousWithinAt
  have toR : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → E} {g' : E} {s : ℝ}, s ∈ Ico 0 T →
      HasDerivWithinAt g g' (Icc 0 T) s → HasDerivWithinAt g g' (Ioi s) s := by
    intro E _ _ g g' s hs hg
    refine (hg.mono_of_mem_nhdsWithin ?_)
    exact mem_of_superset (Ioo_mem_nhdsGT hs.2) fun z hz => ⟨hs.1.trans hz.1.le, hz.2.le⟩
  set r : ℝ → ℝ := fun s => ‖Y s - h (X s)‖ with hr
  have cr : ContinuousOn r (Icc 0 T) := (cY.sub (hhc.comp_continuousOn cX)).norm
  have sr : ∀ s ∈ Ico 0 T, Slope r s (-(κ / ε) * r s + L / κ * M) := by
    intro s hs
    have hsI : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
    have a1 : Slope (fun z => ‖Y z - h (X s)‖) s (-(κ / ε) * ‖Y s - h (X s)‖) := by
      refine slope_diss ((toR hs (hY s hsI)).sub_const _) ?_ ?_
      · intro e
        rw [sub_eq_zero.1 e, hh, smul_zero]
      · have := hd (X s) (Y s) (h (X s))
        rw [hh, sub_zero] at this
        rw [inner_smul_right, real_inner_comm]
        calc _ ≤ ε⁻¹ * (-κ * ‖Y s - h (X s)‖ ^ 2) := by gcongr
          _ = _ := by ring
    have a2 : Slope (fun z => ‖X z - X s‖) s M :=
      (slope_norm ((toR hs (hX s hsI)).sub_const _)).le (hM _ _)
    refine (a1.add (a2.smul (show 0 < L / κ by positivity))).mono ?_ ?_
    · intro z
      calc ‖Y z - h (X z)‖ = ‖(Y z - h (X s)) + (h (X s) - h (X z))‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_sub_rev (X z)]; gcongr; exact hhl _ _)
    · simp [hr]
  have b1 : r t ≤ Real.exp (-κ * t / ε) * r 0 + L / κ * (M / κ) * ε := by
    have := gron (c := -(κ / ε)) (e := L / κ * M) (by simp; exact ⟨hκ.ne', hε.ne'⟩) cr sr le_rfl
      (fun s _ => le_rfl) t ht
    have e1 : -(κ / ε) * t = -κ * t / ε := by ring
    have e2 : L / κ * M / -(κ / ε) = -(L / κ * (M / κ) * ε) := by field_simp
    rw [e1, e2] at this
    have : 0 ≤ L / κ * (M / κ) * ε * Real.exp (-κ * t / ε) := by positivity
    linarith
  have b2 : ‖X t - Xbar t‖ ≤ C * ε := by
    have sP : ∀ s ∈ Ico 0 T, Slope (fun z => ‖X z - Xbar z‖ + L * ε / κ * r z) s
        ((L + L ^ 2 / κ) * ‖X s - Xbar s‖ + L * r s + L * ε / κ * (-(κ / ε) * r s + L / κ * M)) := by
      intro s hs
      have hsI : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      refine Slope.add ((slope_norm ((toR hs (hX s hsI)).sub (toR hs (hXb s hsI)))).le ?_)
        ((sr s hs).smul (by positivity))
      refine (hB _ _ _ _).trans ?_
      have : ‖Y s - h (Xbar s)‖ ≤ r s + L / κ * ‖X s - Xbar s‖ := by
        calc ‖Y s - h (Xbar s)‖ = ‖(Y s - h (X s)) + (h (X s) - h (Xbar s))‖ := by congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact hhl _ _)
      calc _ ≤ L * (‖X s - Xbar s‖ + (r s + L / κ * ‖X s - Xbar s‖)) := by gcongr
        _ = _ := by ring
    have hKpos : 0 < L + L ^ 2 / κ := by positivity
    have := gron (c := L + L ^ 2 / κ) (e := L * ε / κ * (L / κ * M)) (δ := L * ε / κ * r 0) hKpos.ne'
      (((cX.sub cXb).norm).add (continuousOn_const.mul cr)) sP (by simp [h0]) (fun s _ => by
        have hrs : 0 ≤ r s := norm_nonneg _
        have e : L * ε / κ * (-(κ / ε) * r s) = - (L * r s) := by field_simp
        have : 0 ≤ (L + L ^ 2 / κ) * (L * ε / κ * r s) := by positivity
        rw [mul_add (L * ε / κ), e]
        change _ ≤ (L + L ^ 2 / κ) * (‖X s - Xbar s‖ + L * ε / κ * r s) + _
        linarith [mul_add (L + L ^ 2 / κ) ‖X s - Xbar s‖ (L * ε / κ * r s)]) t ht
    have hrt : 0 ≤ L * ε / κ * r t := mul_nonneg (by positivity) (norm_nonneg _)
    have e : L * ε / κ * (L / κ * M) / (L + L ^ 2 / κ) = L / κ * (M / (κ + L)) * ε := by
      field_simp
    rw [e] at this
    rw [hC]
    change ‖X t - Xbar t‖ + L * ε / κ * r t ≤ _ at this
    calc ‖X t - Xbar t‖ ≤ _ := (le_add_of_nonneg_right hrt).trans this
      _ = _ := by simp only [hr]; ring
  refine ⟨b2, ?_⟩
  calc ‖Y t - h (Xbar t)‖ = ‖(Y t - h (X t)) + (h (X t) - h (Xbar t))‖ := by congr 1; abel
    _ ≤ r t + L / κ * ‖X t - Xbar t‖ := (norm_add_le _ _).trans (by gcongr; exact hhl _ _)
    _ ≤ (Real.exp (-κ * t / ε) * r 0 + L / κ * (M / κ) * ε) + L / κ * (C * ε) := by gcongr
    _ = _ := by simp only [hr]; ring

end W27Avg

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430_c2.main := by
  intro Ω _ P _ d₁ d₂ b F B G _ _ L κ M hL hκ hM hB hG hd
  exact W27Avg.avg B G L κ M hL hκ hM hB hG hd
