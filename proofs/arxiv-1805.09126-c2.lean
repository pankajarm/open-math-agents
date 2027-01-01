import OMAStatements.S_arxiv_1805_09126_c2
import Mathlib

namespace CrossChar

open OMA.S_arxiv_1805_09126_c2

lemma decomp {d m : ℕ} (L : (ℝ × (Fin d → ℝ)) →L[ℝ] (Fin m → ℝ)) (c : Fin d → ℝ) :
    L (1, c) = L (1, 0) + ∑ i, c i • L (0, Pi.single i 1) := by
  have h1 : ((1 : ℝ), c) = (1, 0) + ∑ i, c i • ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) ?_
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add]
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [h1, map_add, map_sum]; simp only [map_smul]

lemma line {d m : ℕ} (a : (Fin m → ℝ) → (Fin d → ℝ)) (ha : ContDiff ℝ 1 a) (T : ℝ)
    (u : ℝ × (Fin d → ℝ) → (Fin m → ℝ)) (hu : IsSolution a T u) (e : ℝ) (he : |e| = 1) (s0 : ℝ) (x : Fin d → ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hI : ∀ r ∈ Set.Icc (0 : ℝ) L, s0 + e * r ∈ Set.Icc (0 : ℝ) T) :
    u (s0 + e * L, x + (e * L) • a (u (s0, x))) = u (s0, x) := by
  obtain ⟨hC, hpde⟩ := hu
  set w := u (s0, x) with hw
  set c := a w with hc
  let γ : ℝ → ℝ × (Fin d → ℝ) := fun r => (s0 + e * r, x + (e * r) • c)
  have hγ : ∀ r, HasDerivAt γ (e • ((1 : ℝ), c)) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => e * r) e r := by simpa using (hasDerivAt_id r).const_mul e
    have h2 := (h1.const_add s0).prodMk ((h1.smul_const c).const_add x)
    convert h2 using 1
    simp [Prod.smul_mk]
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun r => (hγ r).continuousAt
  let g : ℝ → (Fin m → ℝ) := fun r => u (γ r) - w
  have hg : ∀ r, HasDerivAt g (fderiv ℝ u (γ r) (e • ((1 : ℝ), c))) r := fun r =>
    (((hC.differentiable (by norm_num)) (γ r)).hasFDerivAt.comp_hasDerivAt r (hγ r)).sub_const w
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun r => (hg r).continuousAt
  -- bound for the space derivatives along the line
  have hDc : Continuous fun r => ∑ i, ‖fderiv ℝ u (γ r) (0, (Pi.single i 1 : Fin d → ℝ))‖ := by
    have := (hC.continuous_fderiv (by norm_num)).comp hγc
    refine continuous_finset_sum _ fun i _ => (this.clm_apply continuous_const).norm
  obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn hDc.continuousOn
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn hgc.continuousOn
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 ⟨le_rfl, hL⟩)
  obtain ⟨K2, hK2⟩ := (isCompact_closedBall w R).exists_bound_of_continuousOn
    (ha.continuous_fderiv (by norm_num)).continuousOn
  have hlip : ∀ y ∈ Metric.closedBall w R, ‖a y - a w‖ ≤ K2 * ‖y - w‖ := fun y hy =>
    (convex_closedBall w R).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => (ha.differentiable (by norm_num)) z) (fun z hz => hK2 z hz) (Metric.mem_closedBall_self hR0) hy
  have hbound : ∀ r ∈ Set.Ico (0:ℝ) L, ‖fderiv ℝ u (γ r) (e • ((1 : ℝ), c))‖ ≤ (K2 * K1) * ‖g r‖ + 0 := by
    intro r hr
    have hr' : r ∈ Set.Icc (0:ℝ) L := ⟨hr.1, hr.2.le⟩
    have hp := hpde _ (hI r hr') (x + (e * r) • c)
    change fderiv ℝ u (γ r) (1, 0) + ∑ i, a (u (γ r)) i • fderiv ℝ u (γ r) (0, Pi.single i 1) = 0 at hp
    have h1 : fderiv ℝ u (γ r) ((1 : ℝ), c) =
        ∑ i, (c i - a (u (γ r)) i) • fderiv ℝ u (γ r) (0, (Pi.single i 1 : Fin d → ℝ)) := by
      rw [decomp, eq_neg_of_add_eq_zero_left hp]
      simp only [sub_smul, Finset.sum_sub_distrib]; abel
    have hmem : u (γ r) ∈ Metric.closedBall w R := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hR r hr'
    have h2 := hlip _ hmem
    have hk := hK1 r hr'
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hk
    rw [map_smul, norm_smul, Real.norm_eq_abs, he, one_mul, h1, add_zero]
    calc _ ≤ ∑ i, ‖(c i - a (u (γ r)) i) • fderiv ℝ u (γ r) (0, (Pi.single i 1 : Fin d → ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖a (u (γ r)) - a w‖ * ‖fderiv ℝ u (γ r) (0, (Pi.single i 1 : Fin d → ℝ))‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [norm_sub_rev]
          exact norm_le_pi_norm (a (u (γ r)) - a w) i
      _ = ‖a (u (γ r)) - a w‖ * ∑ i, ‖fderiv ℝ u (γ r) (0, (Pi.single i 1 : Fin d → ℝ))‖ := by rw [Finset.mul_sum]
      _ ≤ (K2 * ‖g r‖) * K1 := mul_le_mul h2 hk (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          ((norm_nonneg _).trans h2)
      _ = _ := by ring
  have h0 : ‖g 0‖ ≤ 0 := by simp [g, γ, hw]
  have := norm_le_gronwallBound_of_norm_deriv_right_le hgc.continuousOn
    (fun r _ => (hg r).hasDerivWithinAt) h0 hbound L ⟨hL, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma forward {d m : ℕ} (a : (Fin m → ℝ) → (Fin d → ℝ)) (ha : ContDiff ℝ 1 a) (T : ℝ)
    (u : ℝ × (Fin d → ℝ) → (Fin m → ℝ)) (hu : IsSolution a T u) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) :
    u (t, x + t • a (u (0, x))) = u (0, x) := by
  have := line a ha T u hu 1 (by simp) 0 x t ht.1 (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, ht.2]⟩)
  simpa using this

lemma backward {d m : ℕ} (a : (Fin m → ℝ) → (Fin d → ℝ)) (ha : ContDiff ℝ 1 a) (T : ℝ)
    (u : ℝ × (Fin d → ℝ) → (Fin m → ℝ)) (hu : IsSolution a T u) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (x : Fin d → ℝ) :
    u (0, x - t • a (u (t, x))) = u (t, x) := by
  have := line a ha T u hu (-1) (by simp) t x t ht.1 (fun r hr => ⟨by linarith [hr.2], by linarith [hr.1, ht.2]⟩)
  simpa [sub_eq_add_neg] using this

end CrossChar

open CrossChar in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09126_c2.main := by
  refine ⟨fun d m a ha T u hu => ⟨fun t ht x => forward a ha T u hu t ht x, fun v hv h0 t ht x => ?_⟩, ?_⟩
  · have hb := backward a ha T u hu t ht x
    have hf := forward a ha T v hv t ht (x - t • a (u (t, x)))
    rw [h0, hb] at hf
    simpa using hf
  · intro d m hd hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine ⟨fun v => Pi.single 0 (v 0), fun x _ => Real.cos (x 0), ⟨fun v w => by simp [Pi.single_add], fun c v => by ext i; by_cases hi : i = 0 <;> simp [Pi.single_apply, hi]⟩, ?_, ?_, ?_, ?_⟩
    · rw [contDiff_pi]; intro i
      by_cases hi : i = 0
      · subst hi; simpa using contDiff_apply ℝ ℝ 0
      · simpa [Pi.single_apply, hi] using contDiff_const
    · rw [contDiff_pi]; intro i
      exact Real.contDiff_cos.comp (contDiff_apply ℝ ℝ 0)
    · intro x _; exact Real.abs_cos_le_one _
    · rintro ⟨u, hu, h0⟩
      have ha : ContDiff ℝ 1 (fun v : Fin (m+1) → ℝ => (Pi.single 0 (v 0) : Fin (d+1) → ℝ)) := by
        rw [contDiff_pi]; intro i
        by_cases hi : i = 0
        · subst hi; simpa using contDiff_apply ℝ ℝ 0
        · simpa [Pi.single_apply, hi] using contDiff_const
      have hT : Real.pi / 2 ∈ Set.Icc (0:ℝ) 2 := ⟨by positivity, by linarith [Real.pi_lt_d2]⟩
      have h1 := forward _ ha 2 u hu _ hT 0
      have h2 := forward _ ha 2 u hu _ hT (Pi.single 0 Real.pi)
      rw [h0] at h1 h2
      have e : (Pi.single 0 Real.pi : Fin (d+1) → ℝ) + (Real.pi / 2) • Pi.single 0 (-1) =
          0 + (Real.pi / 2) • Pi.single 0 1 := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp; ring
        · simp [hi]
      simp only [Pi.single_eq_same, Real.cos_pi, Pi.zero_apply, Real.cos_zero] at h1 h2
      rw [e, h1] at h2
      have := congrFun h2 0
      norm_num at this
