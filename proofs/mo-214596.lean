import OMAStatements.S_mo_214596
import Mathlib

open Filter Topology in
theorem OMA.aux214596_lim {n : ℕ} {K : Set (Fin n → ℝ)} {f : ℕ → (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → ℝ} (hu : TendstoUniformlyOn f g atTop K) (hc : ContinuousOn g K)
    {y : ℕ → (Fin n → ℝ)} {yl : Fin n → ℝ} (hy : ∀ N, y N ∈ K) (hyl : yl ∈ K)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (h : Tendsto (y ∘ φ) atTop (𝓝 yl)) :
    Tendsto (fun k => f (φ k) (y (φ k))) atTop (𝓝 (g yl)) := by
  refine tendsto_comp_of_locally_uniform_limit_within (F := fun k => f (φ k)) (g := y ∘ φ)
    (hc yl hyl) ?_ ?_
  · exact tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun k => hy _⟩
  · intro u hu'
    exact ⟨K, self_mem_nhdsWithin, hφ.eventually (hu u hu')⟩

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_214596.main := by
  intro n m K H G Hn Gn x xlim hK hKc hH hHc hG hGc hS hHu hGu hx hmin hsub
  obtain ⟨φ, hφm, hφ⟩ := hsub
  have hφt : Tendsto φ atTop atTop := hφm.tendsto_atTop
  have hxK : ∀ N, x N ∈ K := fun N => (hx N).1
  have hxG : ∀ N i, Gn N i (x N) ≤ 0 := fun N i => by
    have := (hx N).2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
    exact this i
  have hlimK : xlim ∈ K :=
    hK.isClosed.mem_of_tendsto hφ (Eventually.of_forall fun k => hxK _)
  refine ⟨hlimK, ?_, ?_⟩
  · intro i
    have ht := OMA.aux214596_lim (hGu i) (hG i) hxK hlimK hφt hφ
    exact le_of_tendsto' ht (fun k => hxG _ i)
  · intro z hz hzG
    obtain ⟨y, hyK, hyG⟩ := hS
    have hHlim := OMA.aux214596_lim hHu hH hxK hlimK hφt hφ
    -- the interpolated points
    let zt : ℝ → (Fin n → ℝ) := fun t => (1 - t) • z + t • y
    have hztK : ∀ t, 0 ≤ t → t ≤ 1 → zt t ∈ K := fun t h0 h1 =>
      hKc hz hyK (by linarith) h0 (by ring)
    have hstep : ∀ t, 0 < t → t ≤ 1 → H xlim ≤ H (zt t) := by
      intro t h0 h1
      have hK' := hztK t h0.le h1
      have hneg : ∀ i, G i (zt t) < 0 := by
        intro i
        have := (hGc i).2 hz hyK (by linarith : (0:ℝ) ≤ 1 - t) h0.le (by ring)
        have h2 := hzG i
        have h3 := hyG i
        simp only [smul_eq_mul] at this
        have : (1 - t) * G i z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
        have : t * G i y < 0 := mul_neg_of_pos_of_neg h0 h3
        show G i ((1 - t) • z + t • y) < 0
        linarith
      have hev : ∀ᶠ N in atTop, ∀ i, Gn N i (zt t) < 0 := by
        rw [eventually_all]
        intro i
        have hp : Tendsto (fun N => Gn N i (zt t)) atTop (𝓝 (G i (zt t))) :=
          (hGu i).tendsto_at hK'
        exact hp.eventually (gt_mem_nhds (hneg i))
      have hev2 : ∀ᶠ k in atTop, Hn (φ k) (x (φ k)) ≤ Hn (φ k) (zt t) := by
        filter_upwards [hφt.eventually hev] with k hk
        apply hmin
        refine ⟨hK', ?_⟩
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact fun i => (hk i).le
      have hp2 : Tendsto (fun k => Hn (φ k) (zt t)) atTop (𝓝 (H (zt t))) :=
        ((hHu.tendsto_at hK').comp hφt)
      exact le_of_tendsto_of_tendsto hHlim hp2 hev2
    -- let t tend to 0
    have hzt0 : Tendsto zt (𝓝[>] 0) (𝓝[K] z) := by
      have hc : Continuous zt := by fun_prop
      have h1 : Tendsto zt (𝓝 0) (𝓝 (zt 0)) := hc.tendsto 0
      have h0 : zt 0 = z := by simp [zt]
      rw [h0] at h1
      refine tendsto_nhdsWithin_iff.mpr ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      exact hztK t ht.1.le ht.2.le
    have hHt : Tendsto (fun t => H (zt t)) (𝓝[>] 0) (𝓝 (H z)) :=
      (hH z hz).tendsto.comp hzt0
    refine ge_of_tendsto hHt ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    exact hstep t ht.1 ht.2.le
