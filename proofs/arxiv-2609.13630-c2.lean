import OMAStatements.S_arxiv_2609_13630_c2
import Mathlib

namespace DiskRing
open OMA.S_arxiv_2609_13630_c2 MeasureTheory Filter

abbrev Pl := EuclideanSpace ℝ (Fin 2)

lemma vol (x : Pl) {r : ℝ} (hr : 0 ≤ r) : (volume (Metric.ball x r)).toReal = r ^ 2 * Real.pi := by
  rw [EuclideanSpace.volume_ball_fin_two]
  simp [ENNReal.toReal_mul, hr, Real.pi_pos.le]

lemma sq_sum (n : ℕ) : ∑ k : Fin n, (((k : ℕ) : ℝ) + 1) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k : ℝ) + 1) ^ 2)]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The area bound. -/
lemma area {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) {c : Fin n → Pl} (h : Placed n r c) :
    ((n : ℝ) + 1) * (2 * n + 1) / 24 - n ≤ r := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : ∀ k : Fin n, ((k : ℕ) : ℝ) + 1 ≤ n := fun k => by exact_mod_cast k.2
  have hsub : (⋃ k, Metric.ball (c k) ((k : ℕ) + 1)) ∪ Metric.ball (0 : Pl) r ⊆ Metric.ball (0 : Pl) (r + 2 * n) := by
    rintro x (hx | hx)
    · obtain ⟨k, hx⟩ := Set.mem_iUnion.1 hx
      rw [mem_ball_iff_norm] at hx
      rw [mem_ball_zero_iff]
      have h1 := h.1 k
      have h2 := norm_le_norm_add_norm_sub' x (c k)
      linarith [hk k]
    · exact Metric.ball_subset_ball (by linarith) hx
  have hdis : Disjoint (⋃ k, Metric.ball (c k) ((k : ℕ) + 1)) (Metric.ball (0 : Pl) r) := by
    rw [Set.disjoint_iUnion_left]
    intro k
    refine Metric.ball_disjoint_ball ?_
    rw [dist_zero_right, h.1 k]; linarith
  have hm := measure_mono (μ := volume) hsub
  rw [measure_union hdis measurableSet_ball, measure_iUnion (fun j k hjk => h.2 j k hjk) fun k => measurableSet_ball,
    tsum_fintype] at hm
  have hfin : ∀ (x : Pl) (r : ℝ), volume (Metric.ball x r) ≠ ⊤ := fun x r => measure_ball_lt_top.ne
  have hm2 := ENNReal.toReal_mono (hfin _ _) hm
  rw [ENNReal.toReal_add (ENNReal.sum_ne_top.2 fun k _ => hfin _ _) (hfin _ _),
    ENNReal.toReal_sum fun k _ => hfin _ _, vol _ hr.le, vol _ (by positivity)] at hm2
  rw [Finset.sum_congr rfl fun k _ => vol (c k) (by positivity : (0 : ℝ) ≤ ((k : ℕ) : ℝ) + 1), ← Finset.sum_mul,
    sq_sum, ← add_mul] at hm2
  have hm3 := le_of_mul_le_mul_right hm2 Real.pi_pos
  have hn0 : (0 : ℝ) < n := by linarith
  refine le_of_mul_le_mul_left ?_ hn0
  nlinarith

/-- The centres at equal angles. -/
noncomputable def cen (n : ℕ) (r : ℝ) (k : Fin n) : Pl :=
  !₂[(r + ((k : ℕ) + 1)) * Real.cos (2 * Real.pi * (k : ℕ) / n), (r + ((k : ℕ) + 1)) * Real.sin (2 * Real.pi * (k : ℕ) / n)]

lemma half_sin {n : ℕ} (hn : 1 ≤ n) {j k : Fin n} (hjk : j < k) :
    2 / (n : ℝ) ≤ Real.sin (Real.pi * ((k : ℕ) - (j : ℕ)) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have h1 : (1 : ℝ) ≤ ((k : ℕ) : ℝ) - (j : ℕ) := by
    have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hjk
    linarith
  have h2 : ((k : ℕ) : ℝ) - (j : ℕ) ≤ n - 1 := by
    have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    have : (0 : ℝ) ≤ (j : ℕ) := by positivity
    linarith
  set d : ℝ := ((k : ℕ) : ℝ) - (j : ℕ) with hd
  have key : ∀ e : ℝ, 1 ≤ e → e ≤ n / 2 → 2 / (n : ℝ) ≤ Real.sin (Real.pi * e / n) := by
    intro e he1 he2
    have h3 := Real.mul_le_sin (x := Real.pi * e / n) (by positivity) (by
      rw [div_le_div_iff₀ hn0 two_pos]; nlinarith)
    refine le_trans ?_ h3
    have : 2 / Real.pi * (Real.pi * e / n) = 2 / n * e := by field_simp
    rw [this]
    exact le_mul_of_one_le_right (by positivity) he1
  rcases le_total d (n / 2) with h | h
  · exact key d h1 h
  · have h3 := key (n - d) (by linarith) (by linarith)
    have : Real.pi * (n - d) / n = Real.pi - Real.pi * d / n := by field_simp
    rwa [this, Real.sin_pi_sub] at h3

lemma dist_cen {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : (n : ℝ) ^ 2 / 2 ≤ r) {j k : Fin n} (hjk : j < k) :
    (((j : ℕ) : ℝ) + 1) + ((k : ℕ) + 1) ≤ dist (cen n r j) (cen n r k) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := by positivity
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := by positivity
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hs := half_sin hn hjk
  set s := Real.sin (Real.pi * ((k : ℕ) - (j : ℕ)) / n) with hsdef
  have hcos : Real.cos (2 * Real.pi * (j : ℕ) / n) * Real.cos (2 * Real.pi * (k : ℕ) / n) +
      Real.sin (2 * Real.pi * (j : ℕ) / n) * Real.sin (2 * Real.pi * (k : ℕ) / n) = 1 - 2 * s ^ 2 := by
    have h1 := Real.cos_sub (2 * Real.pi * (k : ℕ) / n) (2 * Real.pi * (j : ℕ) / n)
    have h2 := Real.cos_two_mul (Real.pi * ((k : ℕ) - (j : ℕ)) / n)
    have h3 := Real.sin_sq_add_cos_sq (Real.pi * ((k : ℕ) - (j : ℕ)) / n)
    have h4 : 2 * (Real.pi * (((k : ℕ) : ℝ) - (j : ℕ)) / n) =
        2 * Real.pi * (k : ℕ) / n - 2 * Real.pi * (j : ℕ) / n := by ring
    rw [h4] at h2
    rw [hsdef]
    linarith
  rw [EuclideanSpace.dist_eq]
  refine Real.le_sqrt_of_sq_le ?_
  have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * (j : ℕ) / n)
  have e2 := Real.sin_sq_add_cos_sq (2 * Real.pi * (k : ℕ) / n)
  simp only [Fin.sum_univ_two, cen, Real.dist_eq, sq_abs]
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set u := r + (((j : ℕ) : ℝ) + 1)
  set v := r + (((k : ℕ) : ℝ) + 1)
  set cj := Real.cos (2 * Real.pi * (j : ℕ) / n)
  set ck := Real.cos (2 * Real.pi * (k : ℕ) / n)
  set sj := Real.sin (2 * Real.pi * (j : ℕ) / n)
  set sk := Real.sin (2 * Real.pi * (k : ℕ) / n)
  have hE : (u * cj - v * ck) ^ 2 + (u * sj - v * sk) ^ 2 = (u - v) ^ 2 + 4 * (u * v) * s ^ 2 := by
    linear_combination u ^ 2 * e1 + v ^ 2 * e2 - 2 * u * v * hcos
  rw [hE]
  have h5 : (n : ℝ) ≤ r * s := by
    calc (n : ℝ) = (n : ℝ) ^ 2 / 2 * (2 / n) := by field_simp
      _ ≤ r * s := mul_le_mul hr hs (by positivity) hr0
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have h6 : r * r ≤ u * v := mul_le_mul (by linarith) (by linarith) hr0 (by linarith)
  have h7 : (n : ℝ) ^ 2 ≤ u * v * s ^ 2 := by
    calc (n : ℝ) ^ 2 ≤ (r * s) ^ 2 := pow_le_pow_left₀ hn0.le h5 2
      _ = r * r * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)
  nlinarith [sq_nonneg (u - v)]

lemma fits {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : (n : ℝ) ^ 2 / 2 ≤ r) : r ∈ admissible n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  refine ⟨hr0, cen n r, fun k => ?_, fun j k hjk => Metric.ball_disjoint_ball ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have e1 := Real.sin_sq_add_cos_sq (2 * Real.pi * (k : ℕ) / n)
    simp only [Fin.sum_univ_two, cen, Real.norm_eq_abs, sq_abs, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (r + (((k : ℕ) : ℝ) + 1)) ^ 2 * e1
  · rcases lt_or_gt_of_ne hjk with h | h
    · exact dist_cen hn hr h
    · rw [add_comm, dist_comm]; exact dist_cen hn hr h

lemma bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * (2 * n + 1) / 24 - n ≤ R n ∧ R n ≤ (n : ℝ) ^ 2 / 2 := by
  have h1 : (n : ℝ) ^ 2 / 2 ∈ admissible n := fits hn le_rfl
  exact ⟨le_csInf ⟨_, h1⟩ fun r hr => area hn hr.1 hr.2.choose_spec, csInf_le ⟨0, fun r hr => hr.1.le⟩ h1⟩

lemma cluster (x : ℝ) (hx : MapClusterPt x atTop (fun n : ℕ => R n / (n : ℝ) ^ 2)) : 1 / 12 ≤ x ∧ x ≤ 1 / 2 := by
  constructor
  · refine le_of_forall_pos_lt_add fun e he => ?_
    have hc : IsClosed (Set.Ici (1 / 12 - e / 2)) := isClosed_Ici
    have hev : ∀ᶠ n : ℕ in atTop, R n / (n : ℝ) ^ 2 ∈ Set.Ici (1 / 12 - e / 2) := by
      filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / e)] with n hn hn2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Set.mem_Ici, le_div_iff₀ (by positivity)]
      have hb := (bounds hn).1
      have h3 : 2 ≤ n * e := (div_le_iff₀ he).1 hn2
      nlinarith [mul_le_mul_of_nonneg_left h3 hn0.le]
    have := hc.mem_of_mapClusterPt hx hev
    rw [Set.mem_Ici] at this; linarith
  · have hev : ∀ᶠ n : ℕ in atTop, R n / (n : ℝ) ^ 2 ∈ Set.Iic (1 / 2 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Set.mem_Iic, div_le_iff₀ (by positivity)]
      linarith [(bounds hn).2]
    exact isClosed_Iic.mem_of_mapClusterPt hx hev

end DiskRing

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13630_c2.main :=
  ⟨fun _ hn => ⟨fun _ hr => DiskRing.fits hn hr, DiskRing.bounds hn⟩, DiskRing.cluster⟩
