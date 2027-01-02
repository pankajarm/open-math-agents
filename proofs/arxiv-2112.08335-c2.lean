import OMAStatements.S_arxiv_2112_08335_c2
import Mathlib

/-!
Proof of `arxiv-2112.08335-c2`.

Part 1 is the disproof of the printed Lemma `lem:covering_lemma` that is merged on upstream main
for `arxiv-2112.08335` (segment counterexample), reused with the namespace changed.

Part 2 follows the covering argument of the paper (Jason Miller, arXiv:2112.08335): a finite
ε-net of `K`, a part `T` of it of largest size whose points are `4ε` apart (so `K` lies in the
`5ε`-balls around `T` and the `ε`-neighborhood of `K` in the `6ε`-balls), and, around each
`t ∈ T`, points `y t j ∈ K` with `dist t (y t j) = 2δεj` for `j = 0, ..., ⌊1/(4δ)⌋`; they exist
because `K` is connected and reaches distance `ε/2` from `t` (this is where `ε ≤ diam K` is
used). All the balls `B(y t j, δε)` are disjoint and lie in the `δε`-neighborhood of `K`.
-/

open MeasureTheory

namespace OMA.P_arxiv_2112_08335_c2

private theorem printed_false : ¬ OMA.S_arxiv_2112_08335_c2.PrintedLemma := by
  intro h
  unfold OMA.S_arxiv_2112_08335_c2.PrintedLemma at h
  obtain ⟨c₀, hc₀, hmain⟩ := h
  let δ : ℝ := min (1 / 4) (c₀ / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_c : δ ≤ c₀ / 4 := min_le_right _ _
  have hδ_lt_half : δ < 1 / 2 := by linarith
  let K : Set ℂ := Complex.ofReal '' Set.Icc 0 δ
  have hK_conn : IsConnected K :=
    (isConnected_Icc hδ_pos.le).image Complex.ofReal Complex.continuous_ofReal.continuousOn
  have hK_comp : IsCompact K :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hineq := hmain 1 zero_lt_one δ hδ_pos hδ_lt_half K hK_conn hK_comp
  rw [mul_one] at hineq
  have h0K : (0 : ℂ) ∈ K := ⟨0, ⟨le_rfl, hδ_pos.le⟩, Complex.ofReal_zero⟩
  have hlow_sub : Metric.ball (0 : ℂ) 1 ⊆ Metric.thickening 1 K := by
    intro z hz
    exact Metric.mem_thickening_iff.mpr ⟨0, h0K, by simpa [Metric.mem_ball] using hz⟩
  have hup_sub : Metric.thickening δ K ⊆ Metric.ball ((δ / 2 : ℝ) : ℂ) (3 * δ / 2) := by
    intro z hz
    rcases Metric.mem_thickening_iff.mp hz with ⟨w, ⟨t, ⟨ht0, htδ⟩, rfl⟩, hzw⟩
    rw [Metric.mem_ball]
    have hwd : dist ((t : ℝ) : ℂ) ((δ / 2 : ℝ) : ℂ) ≤ δ / 2 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    linarith [dist_triangle z ((t : ℝ) : ℂ) ((δ / 2 : ℝ) : ℂ)]
  have hlow : volume (Metric.ball (0 : ℂ) 1) ≤ volume (Metric.thickening 1 K) :=
    measure_mono hlow_sub
  have hup : volume (Metric.thickening δ K) ≤
      volume (Metric.ball ((δ / 2 : ℝ) : ℂ) (3 * δ / 2)) :=
    measure_mono hup_sub
  have hchain : ENNReal.ofReal (c₀ * δ) * volume (Metric.ball (0 : ℂ) 1) ≤
      volume (Metric.ball ((δ / 2 : ℝ) : ℂ) (3 * δ / 2)) :=
    le_trans (by gcongr) (le_trans hineq hup)
  rw [Complex.volume_ball, Complex.volume_ball] at hchain
  have hpi_pos : (0 : ENNReal) < ↑NNReal.pi := by
    exact_mod_cast Real.pi_pos
  have hpi_ne_top : (↑NNReal.pi : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  rw [← mul_assoc] at hchain
  have hchain2 : ENNReal.ofReal (c₀ * δ) * ENNReal.ofReal 1 ^ 2 ≤
      ENNReal.ofReal (3 * δ / 2) ^ 2 := by
    exact (ENNReal.mul_le_mul_iff_left hpi_pos.ne' hpi_ne_top).mp hchain
  rw [ENNReal.ofReal_one, one_pow, mul_one,
    ← ENNReal.ofReal_pow (by linarith : 0 ≤ 3 * δ / 2)] at hchain2
  have hreal : c₀ * δ ≤ (3 * δ / 2) ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hchain2
  nlinarith

private theorem vol_ball (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball a r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

private theorem natmul (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (n : ENNReal) * ENNReal.ofReal x = ENNReal.ofReal ((n : ℝ) * x) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- A connected compact set with `ε ≤ diam K` meets every circle of radius `r ≤ ε / 2` around
each of its points. -/
private theorem reach {K : Set ℂ} (hK : IsConnected K) (hKc : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) (hd : ε ≤ Metric.diam K) {t : ℂ} (ht : t ∈ K) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r ≤ ε / 2) : ∃ y ∈ K, dist t y = r := by
  have hcont : ContinuousOn (fun y : ℂ => dist t y) K :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨p, hpK, hpmax⟩ := hKc.exists_isMaxOn ⟨t, ht⟩ hcont
  have hmax : ∀ x ∈ K, dist t x ≤ dist t p := fun x hx => (isMaxOn_iff.mp hpmax) x hx
  have hp : ε / 2 ≤ dist t p := by
    by_contra hlt
    push_neg at hlt
    have hdiam : Metric.diam K ≤ 2 * dist t p := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      intro x hx y hy
      have hx' := hmax x hx
      have hy' := hmax y hy
      have htri : dist x y ≤ dist x t + dist t y := dist_triangle _ _ _
      rw [dist_comm x t] at htri
      linarith
    linarith
  have hsub := hK.isPreconnected.intermediate_value ht hpK hcont
  have hmem : r ∈ Set.Icc (dist t t) (dist t p) := ⟨by simpa using hr0, by linarith⟩
  obtain ⟨y, hyK, hy⟩ := hsub hmem
  exact ⟨y, hyK, hy⟩

private theorem diam_lemma : OMA.S_arxiv_2112_08335_c2.DiamLemma := by
  unfold OMA.S_arxiv_2112_08335_c2.DiamLemma
  refine ⟨1 / 144, by norm_num, ?_⟩
  intro ε hε δ hδ hδ2 K hK hKc hd
  classical
  obtain ⟨S, hSK, hSfin, hcov⟩ := finite_cover_balls_of_compact hKc hε
  let Sep : Finset ℂ → Prop := fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 4 * ε ≤ dist x y
  have hne : ((hSfin.toFinset.powerset).filter Sep).Nonempty :=
    ⟨∅, by simp [Sep]⟩
  obtain ⟨T, hTmem, hTmax⟩ :=
    Finset.exists_max_image ((hSfin.toFinset.powerset).filter Sep) Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hTmem
  obtain ⟨hTS, hTsep⟩ := hTmem
  have hnear : ∀ s ∈ S, ∃ t ∈ T, dist s t < 4 * ε := by
    intro s hs
    by_contra hno
    push_neg at hno
    have hsT : s ∉ T := by
      intro hsT
      have h1 := hno s hsT
      rw [dist_self] at h1
      linarith
    have hins : insert s T ∈ (hSfin.toFinset.powerset).filter Sep := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset (by simpa using hs) hTS, ?_⟩
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · rw [hx]; exact hno y hy
      · rw [hy, dist_comm]; exact hno x hx
      · exact hTsep x hx y hy hxy
    have hle := hTmax _ hins
    rw [Finset.card_insert_of_notMem hsT] at hle
    omega
  have hTK : ∀ t ∈ T, t ∈ K := fun t ht => hSK (by simpa using hTS ht)
  -- upper bound for the ε-neighborhood
  have hup : Metric.thickening ε K ⊆ ⋃ t ∈ T, Metric.ball t (6 * ε) := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := Metric.mem_thickening_iff.mp hz
    have hk' := hcov hk
    rw [Set.mem_iUnion₂] at hk'
    obtain ⟨s, hs, hks⟩ := hk'
    obtain ⟨t, ht, hst⟩ := hnear s hs
    rw [Set.mem_iUnion₂]
    refine ⟨t, ht, ?_⟩
    rw [Metric.mem_ball] at hks ⊢
    have h4 := dist_triangle4 z k s t
    linarith
  -- the number of radii
  set M := ⌊1 / (4 * δ)⌋₊ with hM
  have hMle : (M : ℝ) * (4 * δ) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hMlt : 1 < ((M : ℝ) + 1) * (4 * δ) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hMδ : ∀ j : ℕ, j ≤ M → 2 * δ * ε * j ≤ ε / 2 := by
    intro j hj
    have hj' : (j : ℝ) ≤ M := by exact_mod_cast hj
    have h1 : (j : ℝ) * (4 * δ) ≤ 1 := le_trans (by gcongr) hMle
    nlinarith [mul_le_mul_of_nonneg_left h1 hε.le]
  have hM1 : 1 / 4 ≤ ((M : ℝ) + 1) * δ := by linarith
  -- the points
  have hex : ∀ t : ℂ, ∀ j : ℕ, ∃ y : ℂ,
      (t ∈ K → j ≤ M → y ∈ K ∧ dist t y = 2 * δ * ε * j) := by
    intro t j
    by_cases h : t ∈ K ∧ j ≤ M
    · obtain ⟨y, hy, hyd⟩ := reach hK hKc hε hd h.1 (r := 2 * δ * ε * j) (by positivity)
        (hMδ j h.2)
      exact ⟨y, fun _ _ => ⟨hy, hyd⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose y hy using hex
  have hδε : 0 < δ * ε := mul_pos hδ hε
  have hsubI : (⋃ q ∈ T ×ˢ Finset.range (M + 1), Metric.ball (y q.1 q.2) (δ * ε)) ⊆
      Metric.thickening (δ * ε) K := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨q, hq, hzq⟩ := hz
    rw [Finset.mem_product, Finset.mem_range] at hq
    exact Metric.ball_subset_thickening (hy q.1 q.2 (hTK _ hq.1) (by omega)).1 _ hzq
  have hdisj : ((T ×ˢ Finset.range (M + 1) : Finset (ℂ × ℕ)) : Set (ℂ × ℕ)).PairwiseDisjoint
      (fun q => Metric.ball (y q.1 q.2) (δ * ε)) := by
    intro q hq q' hq' hne'
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hq hq'
    apply Metric.ball_disjoint_ball
    obtain ⟨_, hd1⟩ := hy q.1 q.2 (hTK _ hq.1) (by omega)
    obtain ⟨_, hd2⟩ := hy q'.1 q'.2 (hTK _ hq'.1) (by omega)
    have hr1 := hMδ q.2 (by omega)
    have hr2 := hMδ q'.2 (by omega)
    by_cases ht : q.1 = q'.1
    · have hj : q.2 ≠ q'.2 := fun h => hne' (Prod.ext ht h)
      rw [← ht] at hd2 ⊢
      have ta := dist_triangle q.1 (y q.1 q.2) (y q.1 q'.2)
      have tb := dist_triangle q.1 (y q.1 q'.2) (y q.1 q.2)
      rw [dist_comm (y q.1 q'.2) (y q.1 q.2)] at tb
      rcases Nat.lt_or_gt_of_ne hj with hlt | hlt
      · have hlt' : (q.2 : ℝ) + 1 ≤ q'.2 := by exact_mod_cast hlt
        have hstep : 2 * δ * ε * ((q.2 : ℝ) + 1) ≤ 2 * δ * ε * q'.2 :=
          mul_le_mul_of_nonneg_left hlt' (by positivity)
        linarith
      · have hlt' : (q'.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast hlt
        have hstep : 2 * δ * ε * ((q'.2 : ℝ) + 1) ≤ 2 * δ * ε * q.2 :=
          mul_le_mul_of_nonneg_left hlt' (by positivity)
        linarith
    · have hsep := hTsep q.1 hq.1 q'.1 hq'.1 ht
      have h4 := dist_triangle4 q.1 (y q.1 q.2) (y q'.1 q'.2) q'.1
      rw [dist_comm (y q'.1 q'.2) q'.1] at h4
      nlinarith
  -- the volumes
  have hvolI : volume (⋃ q ∈ T ×ˢ Finset.range (M + 1), Metric.ball (y q.1 q.2) (δ * ε)) =
      ENNReal.ofReal (((T.card : ℝ) * ((M : ℝ) + 1)) * (Real.pi * (δ * ε) ^ 2)) := by
    rw [measure_biUnion_finset hdisj (fun q _ => Metric.isOpen_ball.measurableSet)]
    simp only [vol_ball _ hδε.le]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range,
      natmul _ (by positivity)]
    congr 1
    push_cast
    ring
  have hvolT : volume (⋃ t ∈ T, Metric.ball t (6 * ε)) ≤
      ENNReal.ofReal ((T.card : ℝ) * (Real.pi * (6 * ε) ^ 2)) := by
    refine le_trans (measure_biUnion_finset_le T _) (le_of_eq ?_)
    simp only [vol_ball _ (by positivity : (0 : ℝ) ≤ 6 * ε)]
    rw [Finset.sum_const, nsmul_eq_mul, natmul _ (by positivity)]
  have hreal : 1 / 144 * δ * ((T.card : ℝ) * (Real.pi * (6 * ε) ^ 2)) ≤
      ((T.card : ℝ) * ((M : ℝ) + 1)) * (Real.pi * (δ * ε) ^ 2) := by
    have e1 : 1 / 144 * δ * ((T.card : ℝ) * (Real.pi * (6 * ε) ^ 2)) =
        ((T.card : ℝ) * Real.pi * ε ^ 2 * δ) * (1 / 4) := by ring
    have e2 : ((T.card : ℝ) * ((M : ℝ) + 1)) * (Real.pi * (δ * ε) ^ 2) =
        ((T.card : ℝ) * Real.pi * ε ^ 2 * δ) * (((M : ℝ) + 1) * δ) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hM1 (by positivity)
  have hthick : volume (Metric.thickening ε K) ≤
      ENNReal.ofReal ((T.card : ℝ) * (Real.pi * (6 * ε) ^ 2)) :=
    le_trans (measure_mono hup) hvolT
  calc ENNReal.ofReal (1 / 144 * δ) * volume (Metric.thickening ε K)
      ≤ ENNReal.ofReal (1 / 144 * δ) *
          ENNReal.ofReal ((T.card : ℝ) * (Real.pi * (6 * ε) ^ 2)) := by gcongr
    _ = ENNReal.ofReal (1 / 144 * δ * ((T.card : ℝ) * (Real.pi * (6 * ε) ^ 2))) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (((T.card : ℝ) * ((M : ℝ) + 1)) * (Real.pi * (δ * ε) ^ 2)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = volume (⋃ q ∈ T ×ˢ Finset.range (M + 1), Metric.ball (y q.1 q.2) (δ * ε)) :=
        hvolI.symm
    _ ≤ volume (Metric.thickening (δ * ε) K) := measure_mono hsubI

end OMA.P_arxiv_2112_08335_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08335_c2.main :=
  ⟨OMA.P_arxiv_2112_08335_c2.printed_false, OMA.P_arxiv_2112_08335_c2.diam_lemma⟩
