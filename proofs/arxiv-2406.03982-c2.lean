import OMAStatements.S_arxiv_2406_03982_c2
import Mathlib

/-! Proof: for a dense sequence `u`, the functions `z ↦ minᵢ≤ₖ (qᵢ + N d(z, uᵢ))`, normalised at
`x₀`, with rational `qᵢ` close to `f(uᵢ)` and `N ≥ Lip(f)`, form a countable family; they converge
pointwise to `f` with Lipschitz constant `N`, hence in the w* topology (dominated convergence). -/

namespace LipSep

open OMA.S_arxiv_2406_03982_c2 Filter Topology
open scoped NNReal

variable {M : Type} [MetricSpace M]

noncomputable def hmin (u : ℕ → M) (N k : ℕ) (q : Fin (k + 1) → ℚ) (z : M) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin (k + 1) => (q i : ℝ) + N * dist z (u i))

lemma hmin_le (u : ℕ → M) (N k : ℕ) (q : Fin (k + 1) → ℚ) (z : M) (i : Fin (k + 1)) :
    hmin u N k q z ≤ q i + N * dist z (u i) :=
  Finset.inf'_le (fun i : Fin (k + 1) => (q i : ℝ) + N * dist z (u i)) (Finset.mem_univ i)

lemma hmin_eq (u : ℕ → M) (N k : ℕ) (q : Fin (k + 1) → ℚ) (z : M) :
    ∃ i : Fin (k + 1), hmin u N k q z = q i + N * dist z (u i) := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (k + 1)))
    (fun i : Fin (k + 1) => (q i : ℝ) + N * dist z (u i))
  exact ⟨i, h⟩

lemma hmin_lip (u : ℕ → M) (N k : ℕ) (q : Fin (k + 1) → ℚ) (x y : M) :
    hmin u N k q x ≤ hmin u N k q y + N * dist x y := by
  obtain ⟨i, hi⟩ := hmin_eq u N k q y
  calc hmin u N k q x ≤ q i + N * dist x (u i) := hmin_le u N k q x i
    _ ≤ q i + N * (dist x y + dist y (u i)) := by gcongr; exact dist_triangle _ _ _
    _ = hmin u N k q y + N * dist x y := by rw [hi]; ring

noncomputable def elt (x₀ : M) (u : ℕ → M) (d : ℕ × Σ k : ℕ, Fin (k + 1) → ℚ) : Lip0 M x₀ :=
  ⟨fun z => hmin u d.1 d.2.1 d.2.2 z - hmin u d.1 d.2.1 d.2.2 x₀,
    ⟨(d.1 : ℝ≥0), LipschitzWith.of_le_add_mul _ fun x y => by
      have := hmin_lip u d.1 d.2.1 d.2.2 x y
      push_cast; linarith⟩, by simp⟩

lemma elt_lip (x₀ : M) (u : ℕ → M) (d : ℕ × Σ k : ℕ, Fin (k + 1) → ℚ) (x y : M) :
    |(elt x₀ u d).1 x - (elt x₀ u d).1 y| ≤ d.1 * dist x y := by
  have h1 := hmin_lip u d.1 d.2.1 d.2.2 x y
  have h2 := hmin_lip u d.1 d.2.1 d.2.2 y x
  rw [dist_comm] at h2
  simp only [elt]
  rw [abs_le]; constructor <;> linarith

lemma rat_spec (a : ℝ) (k : ℕ) : ∃ q : ℚ, a < q ∧ (q : ℝ) < a + 1 / (k + 1) :=
  exists_rat_btwn (lt_add_of_pos_right a (by positivity))

lemma pointwise (f : M → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f) (u : ℕ → M) (hu : DenseRange u)
    (N : ℕ) (hN : (K : ℝ) ≤ N) (q : (k : ℕ) → Fin (k + 1) → ℚ)
    (hq : ∀ k (i : Fin (k + 1)), f (u i) < q k i ∧ (q k i : ℝ) < f (u i) + 1 / (k + 1)) (z : M) :
    Tendsto (fun k => hmin u N k (q k) z) atTop (𝓝 (f z)) := by
  have hfl : ∀ a b, |f a - f b| ≤ K * dist a b := fun a b => by
    have := hf.dist_le_mul a b; rwa [Real.dist_eq] at this
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * (N + K + 1)) := by positivity
  obtain ⟨i, hi⟩ := hu.exists_dist_lt z hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 2)
  refine ⟨max i N₀, fun k hk => ?_⟩
  have hik : i < k + 1 := by have := le_max_left i N₀; omega
  have hk' : (N₀ : ℝ) ≤ k := by exact_mod_cast (le_max_right i N₀).trans hk
  have h1k : 1 / ((k : ℝ) + 1) < ε / 2 :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hN₀
  rw [Real.dist_eq, abs_lt]
  constructor
  · obtain ⟨j, hj⟩ := hmin_eq u N k (q k) z
    have := (hq k j).1
    have := hfl z (u j)
    have : (K : ℝ) * dist z (u j) ≤ N * dist z (u j) :=
      mul_le_mul_of_nonneg_right hN dist_nonneg
    linarith [(abs_le.1 (hfl z (u j))).1, (abs_le.1 (hfl z (u j))).2]
  · have h := hmin_le u N k (q k) z ⟨i, hik⟩
    have h2 := (hq k ⟨i, hik⟩).2
    have h3 := (abs_le.1 (hfl (u i) z)).2
    rw [dist_comm] at h3
    have hd : (N + K + 1) * dist z (u i) < ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hi
      nlinarith [dist_nonneg (x := z) (y := u i)]
    have : (N : ℝ) * dist z (u i) + K * dist z (u i) ≤ (N + K + 1) * dist z (u i) := by
      nlinarith [dist_nonneg (x := z) (y := u i)]
    linarith

end LipSep

open OMA.S_arxiv_2406_03982_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982_c2.main := by
  intro M _ _ x₀
  have : Nonempty M := ⟨x₀⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq M
  refine ⟨Set.range (LipSep.elt x₀ u), Set.countable_range _, ?_⟩
  intro f
  obtain ⟨K, hK⟩ := f.2.1
  set N : ℕ := ⌈(K : ℝ)⌉₊
  have hN : (K : ℝ) ≤ N := Nat.le_ceil _
  let q : (k : ℕ) → Fin (k + 1) → ℚ := fun k i => Classical.choose (LipSep.rat_spec (f.1 (u i)) k)
  have hq : ∀ k (i : Fin (k + 1)), f.1 (u i) < q k i ∧ (q k i : ℝ) < f.1 (u i) + 1 / (k + 1) :=
    fun k i => Classical.choose_spec (LipSep.rat_spec (f.1 (u i)) k)
  let G : ℕ → Lip0 M x₀ := fun k => LipSep.elt x₀ u (N, ⟨k, q k⟩)
  have hpt : ∀ z, Tendsto (fun k => (G k).1 z) atTop (𝓝 (f.1 z)) := by
    intro z
    have h1 := LipSep.pointwise f.1 K hK u hu N hN q hq z
    have h2 := LipSep.pointwise f.1 K hK u hu N hN q hq x₀
    rw [f.2.2] at h2
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    exact h3
  have hG : @Tendsto _ _ G atTop (@nhds _ (wstar x₀) f) := by
    show Tendsto G atTop (@nhds _ (⨅ c : FreeElt M,
      TopologicalSpace.induced (fun f : Lip0 M x₀ => pairing c f.1) inferInstance) f)
    rw [nhds_iInf, tendsto_iInf]
    intro c
    rw [@nhds_induced, tendsto_comap_iff]
    refine tendsto_tsum_of_dominated_convergence (bound := fun n => |(c.1 n).1| * N)
      (c.2.mul_right _) (fun n => ?_) (Eventually.of_forall fun k n => ?_)
    · exact (((hpt _).sub (hpt _)).const_mul _).div_const _
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (dist_nonneg)]
      rcases (dist_nonneg (x := (c.1 n).2.1) (y := (c.1 n).2.2)).lt_or_eq with hd | hd
      · rw [div_le_iff₀ hd, mul_assoc]
        exact mul_le_mul_of_nonneg_left (LipSep.elt_lip x₀ u _ _ _) (abs_nonneg _)
      · rw [← hd, div_zero]; positivity
  let _ : TopologicalSpace (Lip0 M x₀) := wstar x₀
  exact mem_closure_of_tendsto hG (Eventually.of_forall fun k => ⟨_, rfl⟩)
