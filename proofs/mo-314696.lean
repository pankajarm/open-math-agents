import OMAStatements.S_mo_314696
import Mathlib

namespace OMA.P314696

open Set Filter Topology OMA.S_mo_314696

lemma interp {X A B h θ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (h1 : X ≤ A) (h2 : X ≤ B * h) : X ≤ A ^ (1 - θ) * B ^ θ * h ^ θ := by
  rw [mul_assoc, ← Real.mul_rpow hB hh]
  have hBh : 0 ≤ B * h := mul_nonneg hB hh
  rcases le_total A (B * h) with hc | hc
  · calc X ≤ A := h1
      _ = A ^ (1 - θ) * A ^ θ := by
        rw [← Real.rpow_add' hA (by norm_num), sub_add_cancel, Real.rpow_one]
      _ ≤ A ^ (1 - θ) * (B * h) ^ θ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA hc hθ0.le) (Real.rpow_nonneg hA _)
  · calc X ≤ B * h := h2
      _ = (B * h) ^ (1 - θ) * (B * h) ^ θ := by
        rw [← Real.rpow_add' hBh (by norm_num), sub_add_cancel, Real.rpow_one]
      _ ≤ A ^ (1 - θ) * (B * h) ^ θ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hBh hc (by linarith))
          (Real.rpow_nonneg hBh _)

lemma lipx {a b T α β C : ℝ} {f : ℝ × ℝ → ℝ} (hf : upperBound a b T α β C f) {x y t : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (ht : t ∈ Ioo 0 T) :
    |f (x, t) - f (y, t)| ≤ C * |x - y| := by
  have := (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le (f := fun z => f (z, t)) (C := C)
    (fun z hz => (hf.1 (z, t) ⟨hz, ht⟩).1)
    (fun z hz => by
      have := hf.2.2.1.1 (z, t) ⟨hz, ht⟩
      simpa [spaceDeriv] using this) hy hx
  simpa [Real.norm_eq_abs] using this

lemma lipt {a b T α β C : ℝ} {f : ℝ × ℝ → ℝ} (hf : upperBound a b T α β C f) {x t s : ℝ}
    (hx : x ∈ Ioo a b) (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 T) :
    |f (x, t) - f (x, s)| ≤ C * |t - s| := by
  have := (convex_Ioo 0 T).norm_image_sub_le_of_norm_deriv_le (f := fun z => f (x, z)) (C := C)
    (fun z hz => (hf.1 (x, z) ⟨hx, hz⟩).2.2)
    (fun z hz => by
      have := hf.2.2.2.2.1 (x, z) ⟨hx, hz⟩
      simpa [timeDeriv] using this) hs ht
  simpa [Real.norm_eq_abs] using this

end OMA.P314696

open Set Filter Topology OMA.S_mo_314696 OMA.P314696 in
theorem OMA.solution : type_of% @OMA.S_mo_314696.main := by
  intro a b T σ hab hT hσ0 hσ1 u C hC hu
  classical
  set R := rectangle a b T with hRdef
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 T with hKdef
  have hRK : R ⊆ K := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hlip : ∀ n, LipschitzOnWith (Real.toNNReal (2 * C)) (u n) R := by
    intro n
    apply LipschitzOnWith.of_dist_le_mul
    rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨y, s⟩ ⟨hy, hs⟩
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq, Prod.dist_eq, Real.dist_eq,
      Real.dist_eq]
    have h1 := lipx (hu n) hx hy ht
    have h2 := lipt (hu n) hy ht hs
    have h3 := le_max_left |x - y| |t - s|
    have h4 := le_max_right |x - y| |t - s|
    calc |u n (x, t) - u n (y, s)|
        ≤ |u n (x, t) - u n (y, t)| + |u n (y, t) - u n (y, s)| := abs_sub_le _ _ _
      _ ≤ C * |x - y| + C * |t - s| := add_le_add h1 h2
      _ ≤ 2 * C * max |x - y| |t - s| := by nlinarith
  choose g hg hgeq using fun n => (hlip n).extend_real
  set p0 : ℝ × ℝ := ((a + b) / 2, T / 2) with hp0def
  have hp0 : p0 ∈ R := by
    rw [hp0def]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set M := C + 2 * C * ((b - a) + T) with hMdef
  have hgM : ∀ n, ∀ p ∈ K, |g n p| ≤ M := by
    intro n p hp
    have h1 := (hg n).dist_le_mul p p0
    rw [Real.coe_toNNReal _ (by linarith), Real.dist_eq] at h1
    have h2 : |g n p0| ≤ C := by rw [← hgeq n hp0]; exact (hu n).2.1.1 p0 hp0
    have h3 : dist p p0 ≤ (b - a) + T := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      obtain ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩ := hp
      apply max_le
      · rw [abs_le]; constructor <;> simp only [hp0def] <;> linarith
      · rw [abs_le]; constructor <;> simp only [hp0def] <;> linarith
    have h4 := abs_sub_abs_le_abs_sub (g n p) (g n p0)
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * C)]
  let F : ℕ → BoundedContinuousFunction K ℝ := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨fun p => g n p, (hg n).continuous.comp continuous_subtype_val⟩
  have hFapply : ∀ n p, F n p = g n p := fun _ _ => rfl
  have hFlip : ∀ n, LipschitzWith (Real.toNNReal (2 * C)) (F n) := fun n =>
    LipschitzWith.of_dist_le_mul fun p q => (hg n).dist_le_mul p q
  have hcpt := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc (range F)
    (by rintro f p ⟨n, rfl⟩; exact abs_le.mp (hgM n p p.2))
    (by
      have : UniformEquicontinuous ((↑) : range F → K → ℝ) :=
        LipschitzWith.uniformEquicontinuous _ (Real.toNNReal (2 * C))
          (by rintro ⟨f, n, rfl⟩; exact hFlip n)
      exact this.equicontinuous)
  obtain ⟨finf, -, φ, hφ, hlim⟩ :=
    hcpt.tendsto_subseq (x := F) (fun n => subset_closure (mem_range_self n))
  set δ := fun n => dist (F (φ n)) finf with hδdef
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hlim
  let v : ℝ × ℝ → ℝ := fun p => if h : p ∈ K then finf ⟨p, h⟩ else 0
  have hclose : ∀ n, ∀ p ∈ R, |u (φ n) p - v p| ≤ δ n := by
    intro n p hp
    have hpK := hRK hp
    have e : u (φ n) p = F (φ n) ⟨p, hpK⟩ := hgeq (φ n) hp
    simp only [v, dif_pos hpK, e]
    rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist _
  have hpt : ∀ p ∈ R, Tendsto (fun n => u (φ n) p) atTop (𝓝 (v p)) := by
    intro p hp
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg)
      (fun n => by rw [Real.dist_eq]; exact hclose n p hp) hδ
  have hvx : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ∀ t ∈ Ioo 0 T,
      |v (x, t) - v (y, t)| ≤ C * |x - y| := fun x hx y hy t ht =>
    le_of_tendsto' (((hpt _ ⟨hx, ht⟩).sub (hpt _ ⟨hy, ht⟩)).abs)
      fun n => lipx (hu (φ n)) hx hy ht
  have hvt : ∀ x ∈ Ioo a b, ∀ t ∈ Ioo 0 T, ∀ s ∈ Ioo 0 T,
      |v (x, t) - v (x, s)| ≤ C * |t - s| := fun x hx t ht s hs =>
    le_of_tendsto' (((hpt _ ⟨hx, ht⟩).sub (hpt _ ⟨hx, hs⟩)).abs)
      fun n => lipt (hu (φ n)) hx ht hs
  refine ⟨φ, v, hφ, ⟨C, hC, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    exact le_of_tendsto' ((hpt p hp).abs) fun n => (hu (φ n)).2.1.1 p hp
  · intro x hx y hy t ht
    exact le_of_tendsto' (((hpt _ ⟨hx, ht⟩).sub (hpt _ ⟨hy, ht⟩)).abs)
      fun n => (hu (φ n)).2.1.2.1 x hx y hy t ht
  · intro x hx t ht s hs
    exact le_of_tendsto' (((hpt _ ⟨hx, ht⟩).sub (hpt _ ⟨hx, hs⟩)).abs)
      fun n => (hu (φ n)).2.1.2.2 x hx t ht s hs
  · intro ε hε
    have h2 : Tendsto (fun n => 2 * δ n) atTop (𝓝 0) := by simpa using hδ.const_mul 2
    have e1 : Tendsto (fun n => (2 * δ n) ^ (1 - σ) * (2 * C) ^ σ) atTop (𝓝 0) := by
      have := (h2.rpow_const (Or.inr (by linarith : (0 : ℝ) ≤ 1 - σ))).mul_const ((2 * C) ^ σ)
      rwa [Real.zero_rpow (by linarith), zero_mul] at this
    have e2 : Tendsto (fun n => (2 * δ n) ^ (1 - σ / 2) * (2 * C) ^ (σ / 2)) atTop (𝓝 0) := by
      have := (h2.rpow_const (Or.inr (by linarith : (0 : ℝ) ≤ 1 - σ / 2))).mul_const
        ((2 * C) ^ (σ / 2))
      rwa [Real.zero_rpow (by linarith), zero_mul] at this
    have hq := hδ.max (e1.max e2)
    rw [max_self, max_self] at hq
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hq).2 ε hε)
    refine ⟨N, fun n hn => ?_⟩
    have hq' := (hN n hn).le
    have hδn : δ n ≤ ε := le_trans (le_max_left _ _) hq'
    have he1 : (2 * δ n) ^ (1 - σ) * (2 * C) ^ σ ≤ ε :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq'
    have he2 : (2 * δ n) ^ (1 - σ / 2) * (2 * C) ^ (σ / 2) ≤ ε :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq'
    have hδ0 : 0 ≤ δ n := dist_nonneg
    refine ⟨fun p hp => le_trans (hclose n p hp) hδn, ?_, ?_⟩
    · intro x hx y hy t ht
      beta_reduce
      have hX1 : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (y, t) - v (y, t))| ≤ 2 * δ n := by
        have := hclose n (x, t) ⟨hx, ht⟩
        have := hclose n (y, t) ⟨hy, ht⟩
        calc _ ≤ |u (φ n) (x, t) - v (x, t)| + |u (φ n) (y, t) - v (y, t)| := abs_sub _ _
          _ ≤ _ := by linarith
      have hX2 : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (y, t) - v (y, t))|
          ≤ 2 * C * |x - y| := by
        have h1 := lipx (hu (φ n)) hx hy ht
        have h2 := hvx x hx y hy t ht
        calc _ = |(u (φ n) (x, t) - u (φ n) (y, t)) - (v (x, t) - v (y, t))| := by ring_nf
          _ ≤ |u (φ n) (x, t) - u (φ n) (y, t)| + |v (x, t) - v (y, t)| := abs_sub _ _
          _ ≤ _ := by linarith
      calc _ ≤ _ := interp (by linarith) (by linarith) (abs_nonneg (x - y)) hσ0 hσ1 hX1 hX2
        _ ≤ ε * |x - y| ^ σ :=
          mul_le_mul_of_nonneg_right he1 (Real.rpow_nonneg (abs_nonneg _) _)
    · intro x hx t ht s hs
      beta_reduce
      have hX1 : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (x, s) - v (x, s))| ≤ 2 * δ n := by
        have := hclose n (x, t) ⟨hx, ht⟩
        have := hclose n (x, s) ⟨hx, hs⟩
        calc _ ≤ |u (φ n) (x, t) - v (x, t)| + |u (φ n) (x, s) - v (x, s)| := abs_sub _ _
          _ ≤ _ := by linarith
      have hX2 : |(u (φ n) (x, t) - v (x, t)) - (u (φ n) (x, s) - v (x, s))|
          ≤ 2 * C * |t - s| := by
        have h1 := lipt (hu (φ n)) hx ht hs
        have h2 := hvt x hx t ht s hs
        calc _ = |(u (φ n) (x, t) - u (φ n) (x, s)) - (v (x, t) - v (x, s))| := by ring_nf
          _ ≤ |u (φ n) (x, t) - u (φ n) (x, s)| + |v (x, t) - v (x, s)| := abs_sub _ _
          _ ≤ _ := by linarith
      calc _ ≤ _ := interp (by linarith) (by linarith) (abs_nonneg (t - s))
            (by linarith) (by linarith) hX1 hX2
        _ ≤ ε * |t - s| ^ (σ / 2) :=
          mul_le_mul_of_nonneg_right he2 (Real.rpow_nonneg (abs_nonneg _) _)
