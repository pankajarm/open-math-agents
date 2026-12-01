import OMAStatements.S_mo_47025
import Mathlib

open scoped InnerProductSpace

namespace W287

lemma small (δ A B C : ℝ) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → δ ≤ t * (A + t * (B + t * C))) :
    δ ≤ 0 := by
  by_contra hd
  push Not at hd
  set M := |A| + |B| + |C| + 1 with hM
  have hMp : 0 < M := by positivity
  set t := min 1 (δ / (2 * M)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ δ / (2 * M) := min_le_right _ _
  have h1 := h t ht0 ht1
  have hb : A + t * (B + t * C) ≤ M := by
    have hc : t * C ≤ |C| := by
      have := abs_le.mp (le_refl |C|)
      nlinarith [le_abs_self C, neg_abs_le C, abs_nonneg C]
    have : t * (B + t * C) ≤ |B| + |C| := by
      have h2 : B + t * C ≤ |B| + |C| := by linarith [le_abs_self B]
      have h3 : -(|B| + |C|) ≤ B + t * C := by
        have : -|C| ≤ t * C := by nlinarith [le_abs_self C, neg_abs_le C, abs_nonneg C]
        linarith [neg_abs_le B]
      nlinarith [abs_nonneg B, abs_nonneg C]
    linarith [le_abs_self A]
  have : t * (A + t * (B + t * C)) ≤ t * M := mul_le_mul_of_nonneg_left hb ht0.le
  have : t * M ≤ δ / 2 := by
    calc t * M ≤ δ / (2 * M) * M := mul_le_mul_of_nonneg_right ht2 hMp.le
      _ = δ / 2 := by field_simp
  linarith

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

lemma suff (B : F →L[ℝ] G) (c : G) (y v : F) (μ : ℝ) (hn : ‖v‖ = ‖y‖)
    (h1 : ∀ w : F, ⟪B y - c, B w⟫_ℝ + μ * ⟪y, w⟫_ℝ = 0)
    (h2 : ∀ w : F, 0 ≤ ‖B w‖ ^ 2 + μ * ‖w‖ ^ 2) : ‖B y - c‖ ≤ ‖B v - c‖ := by
  have e1 := h1 (v - y)
  have e2 := h2 (v - y)
  have hv : B v - c = (B y - c) + B (v - y) := by simp
  have hv' : v = y + (v - y) := by abel
  have k1 : ‖B v - c‖ ^ 2 = ‖B y - c‖ ^ 2 + 2 * ⟪B y - c, B (v - y)⟫_ℝ + ‖B (v - y)‖ ^ 2 := by
    rw [hv, norm_add_sq_real]
  have k2 : ‖v‖ ^ 2 = ‖y‖ ^ 2 + 2 * ⟪y, v - y⟫_ℝ + ‖v - y‖ ^ 2 := by
    conv_lhs => rw [hv']
    rw [norm_add_sq_real]
  have : ‖B y - c‖ ^ 2 ≤ ‖B v - c‖ ^ 2 := by
    rw [hn] at k2
    have : ‖B v - c‖ ^ 2 - ‖B y - c‖ ^ 2 = ‖B (v - y)‖ ^ 2 + μ * ‖v - y‖ ^ 2 := by
      linear_combination k1 + 2 * e1 + μ * k2
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

lemma nec (B : F →L[ℝ] G) (c : G) (y : F) (g : ℝ) (hg : 0 < g) (hy : ‖y‖ = g)
    (hmin : ∀ v : F, ‖v‖ = g → ‖B y - c‖ ≤ ‖B v - c‖) :
    ∃ μ : ℝ, (∀ v : F, ⟪B y - c, B v⟫_ℝ + μ * ⟪y, v⟫_ℝ = 0) ∧
      (∀ v : F, 0 ≤ ‖B v‖ ^ 2 + μ * ‖v‖ ^ 2) := by
  set r := B y - c with hr
  have hyy : ⟪y, y⟫_ℝ = g ^ 2 := by rw [real_inner_self_eq_norm_sq, hy]
  have hg2 : 0 < g ^ 2 := by positivity
  set μ := -⟪r, B y⟫_ℝ / g ^ 2 with hμ
  have hGy : ⟪r, B y⟫_ℝ + μ * g ^ 2 = 0 := by rw [hμ]; field_simp; ring
  -- expansions
  have eB : ∀ (z : F) (t : ℝ), ‖B (z + t • y)‖ ^ 2 =
      ‖B z‖ ^ 2 + 2 * t * ⟪B z, B y⟫_ℝ + t ^ 2 * ‖B y‖ ^ 2 := by
    intro z t
    rw [map_add, map_smul, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  have eN : ∀ (z : F) (t : ℝ), ‖z + t • y‖ ^ 2 =
      ‖z‖ ^ 2 + 2 * t * ⟪y, z⟫_ℝ + t ^ 2 * g ^ 2 := by
    intro z t
    rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs,
      mul_pow, sq_abs, hy, real_inner_comm]; ring
  have eA : ∀ (z : F) (t : ℝ), ⟪y, z + t • y⟫_ℝ = ⟪y, z⟫_ℝ + t * g ^ 2 := by
    intro z t
    rw [inner_add_right, inner_smul_right, hyy]
  have eR : ∀ (z : F) (t : ℝ), ⟪r, B (z + t • y)⟫_ℝ = ⟪r, B z⟫_ℝ + t * ⟪r, B y⟫_ℝ := by
    intro z t
    rw [map_add, map_smul, inner_add_right, inner_smul_right]
  have key1 : ∀ d : F, ‖y + d‖ = g →
      0 ≤ (‖B d‖ ^ 2 + μ * ‖d‖ ^ 2) + 2 * (⟪r, B d⟫_ℝ + μ * ⟪y, d⟫_ℝ) := by
    intro d hd
    have h1 := hmin (y + d) hd
    have h2 : B (y + d) - c = r + B d := by rw [hr, map_add]; abel
    rw [h2] at h1
    have h3 : ‖r‖ ^ 2 ≤ ‖r + B d‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_add_sq_real] at h3
    have h4 := norm_add_sq_real y d
    rw [hd, hy] at h4
    have e : ‖d‖ ^ 2 + 2 * ⟪y, d⟫_ℝ = 0 := by linarith
    have : (‖B d‖ ^ 2 + μ * ‖d‖ ^ 2) + 2 * (⟪r, B d⟫_ℝ + μ * ⟪y, d⟫_ℝ)
        = (‖B d‖ ^ 2 + 2 * ⟪r, B d⟫_ℝ) + μ * (‖d‖ ^ 2 + 2 * ⟪y, d⟫_ℝ) := by ring
    rw [this, e]; linarith
  have key2 : ∀ w : F, 0 ≤ ⟪y, w⟫_ℝ * (⟪y, w⟫_ℝ * (‖B w‖ ^ 2 + μ * ‖w‖ ^ 2)
      - (⟪r, B w⟫_ℝ + μ * ⟪y, w⟫_ℝ) * ‖w‖ ^ 2) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    have hN : 0 < ‖w‖ ^ 2 := by positivity
    set a := ⟪y, w⟫_ℝ with ha
    set N := ‖w‖ ^ 2 with hNdef
    set s := -2 * a / N with hs
    have hsw : ‖y + s • w‖ = g := by
      have : ‖y + s • w‖ ^ 2 = g ^ 2 := by
        rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
          hy, ← ha, ← hNdef, hs]
        field_simp; ring
      exact (sq_eq_sq₀ (norm_nonneg _) hg.le).mp this
    have k := key1 _ hsw
    rw [map_smul, norm_smul, inner_smul_right, inner_smul_right, Real.norm_eq_abs, mul_pow,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← ha, ← hNdef] at k
    have : a * (a * (‖B w‖ ^ 2 + μ * N) - (⟪r, B w⟫_ℝ + μ * a) * N) =
        N ^ 2 / 4 * (s ^ 2 * ‖B w‖ ^ 2 + μ * (s ^ 2 * N) + 2 * (s * ⟪r, B w⟫_ℝ + μ * (s * a))) := by
      rw [hs]; field_simp; ring
    rw [this]; positivity
  -- G vanishes on the orthogonal complement of y
  have GZ : ∀ z : F, ⟪y, z⟫_ℝ = 0 → ⟪r, B z⟫_ℝ + μ * ⟪y, z⟫_ℝ = 0 := by
    intro z hz
    have hk : ∀ t : ℝ, 0 ≤ (t * g ^ 2) * ((t * g ^ 2) * ((‖B z‖ ^ 2 + 2 * t * ⟪B z, B y⟫_ℝ
        + t ^ 2 * ‖B y‖ ^ 2) + μ * (‖z‖ ^ 2 + t ^ 2 * g ^ 2))
        - ⟪r, B z⟫_ℝ * (‖z‖ ^ 2 + t ^ 2 * g ^ 2)) := by
      intro t
      have k := key2 (z + t • y)
      rw [eB, eN, eA, eR, hz] at k
      have : ⟪r, B z⟫_ℝ + t * ⟪r, B y⟫_ℝ + μ * (0 + t * g ^ 2) = ⟪r, B z⟫_ℝ := by
        linear_combination t * hGy
      rw [this] at k
      simpa using k
    set Gz := ⟪r, B z⟫_ℝ
    have up : Gz * ‖z‖ ^ 2 ≤ 0 := by
      apply small _ (g ^ 2 * (‖B z‖ ^ 2 + μ * ‖z‖ ^ 2))
        (g ^ 2 * 2 * ⟪B z, B y⟫_ℝ - Gz * g ^ 2) (g ^ 2 * (‖B y‖ ^ 2 + μ * g ^ 2))
      intro t ht _
      have h := hk t
      have htg : 0 < t * g ^ 2 := by positivity
      have h' := (mul_nonneg_iff_of_pos_left htg).mp h
      nlinarith [h']
    have lo : -(Gz * ‖z‖ ^ 2) ≤ 0 := by
      apply small _ (g ^ 2 * (‖B z‖ ^ 2 + μ * ‖z‖ ^ 2))
        (-(g ^ 2 * 2 * ⟪B z, B y⟫_ℝ) + Gz * g ^ 2) (g ^ 2 * (‖B y‖ ^ 2 + μ * g ^ 2))
      intro t ht _
      have h := hk (-t)
      have htg : 0 < t * g ^ 2 := by positivity
      have h2 : 0 ≤ (t * g ^ 2) * -((-t * g ^ 2) * ((‖B z‖ ^ 2 + 2 * -t * ⟪B z, B y⟫_ℝ
        + (-t) ^ 2 * ‖B y‖ ^ 2) + μ * (‖z‖ ^ 2 + (-t) ^ 2 * g ^ 2))
        - Gz * (‖z‖ ^ 2 + (-t) ^ 2 * g ^ 2)) := by
        have e : (t * g ^ 2) * -((-t * g ^ 2) * ((‖B z‖ ^ 2 + 2 * -t * ⟪B z, B y⟫_ℝ
          + (-t) ^ 2 * ‖B y‖ ^ 2) + μ * (‖z‖ ^ 2 + (-t) ^ 2 * g ^ 2))
          - Gz * (‖z‖ ^ 2 + (-t) ^ 2 * g ^ 2)) = (-t * g ^ 2) * ((-t * g ^ 2) * ((‖B z‖ ^ 2 + 2 * -t * ⟪B z, B y⟫_ℝ
          + (-t) ^ 2 * ‖B y‖ ^ 2) + μ * (‖z‖ ^ 2 + (-t) ^ 2 * g ^ 2))
          - Gz * (‖z‖ ^ 2 + (-t) ^ 2 * g ^ 2)) := by ring
        rw [e]; exact h
      have h' := (mul_nonneg_iff_of_pos_left htg).mp h2
      nlinarith [h']
    have h0 : Gz * ‖z‖ ^ 2 = 0 := by linarith
    rw [hz, mul_zero, add_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · have : z = 0 := by simpa using h
      simp [Gz, this]
  have Gall : ∀ v : F, ⟪r, B v⟫_ℝ + μ * ⟪y, v⟫_ℝ = 0 := by
    intro v
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ⟪y, v⟫_ℝ / g ^ 2 := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z : F, z = v - t • y := ⟨_, rfl⟩
    have hzy : ⟪y, z⟫_ℝ = 0 := by
      rw [hz, inner_sub_right, inner_smul_right, hyy, ht]; field_simp; ring
    have hv : v = z + t • y := by rw [hz]; abel
    have h1 := GZ z hzy
    rw [hv, eR, eA]
    linear_combination h1 + t * hGy
  refine ⟨μ, Gall, ?_⟩
  have QZ : ∀ w : F, ⟪y, w⟫_ℝ = 0 → 0 ≤ ‖B w‖ ^ 2 + μ * ‖w‖ ^ 2 := by
    intro w hw
    have hk : ∀ t : ℝ, 0 < t → 0 ≤ (t * g ^ 2) * ((t * g ^ 2) * ((‖B w‖ ^ 2 + 2 * t * ⟪B w, B y⟫_ℝ
        + t ^ 2 * ‖B y‖ ^ 2) + μ * (‖w‖ ^ 2 + t ^ 2 * g ^ 2))) := by
      intro t _
      have k := key2 (w + t • y)
      rw [Gall, eB, eN, eA, hw] at k
      simpa using k
    have : -(‖B w‖ ^ 2 + μ * ‖w‖ ^ 2) ≤ 0 := by
      apply small _ (2 * ⟪B w, B y⟫_ℝ) (‖B y‖ ^ 2 + μ * g ^ 2) 0
      intro t ht _
      have h := hk t ht
      have htg : 0 < t * g ^ 2 := by positivity
      have h1 := (mul_nonneg_iff_of_pos_left htg).mp h
      have h2 := (mul_nonneg_iff_of_pos_left htg).mp h1
      nlinarith [h2]
    linarith
  intro v
  by_cases ha : ⟪y, v⟫_ℝ = 0
  · exact QZ v ha
  · have k := key2 v
    rw [Gall, zero_mul, sub_zero] at k
    have : 0 < ⟪y, v⟫_ℝ * ⟪y, v⟫_ℝ := mul_self_pos.mpr ha
    nlinarith

end W287

open W287 in
theorem OMA.solution : type_of% @OMA.S_mo_47025.main := by
  intro E F G _ _ _ _ _ _ _ _ _ A₁ A₂ b g P Q B c
  have hPQ : ∀ z : G, P z + Q z = z := fun z =>
    Submodule.starProjection_add_starProjection_orthogonal z
  have hPy : ∀ z : G, ‖z‖ ^ 2 = ‖P z‖ ^ 2 + ‖Q z‖ ^ 2 := fun z =>
    Submodule.norm_sq_eq_add_norm_sq_starProjection z _
  have hQA : ∀ u : E, Q (A₁ u) = 0 := fun u =>
    Submodule.starProjection_orthogonal_apply_eq_zero (LinearMap.mem_range_self A₁ u)
  have hPA : ∀ u : E, P (A₁ u) = A₁ u := fun u =>
    Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self A₁ u)
  have hPmem : ∀ z : G, ∃ u : E, A₁ u = P z := fun z =>
    LinearMap.mem_range.mp (Submodule.starProjection_apply_mem _ z)
  have hB : ∀ v : F, B v = Q (A₂ v) := fun v => rfl
  have hQr : ∀ (u : E) (v : F), Q (A₁ u + A₂ v - b) = B v - c := by
    intro u v
    rw [map_sub, map_add, hQA, zero_add, hB]
  have L1 : ∀ (u : E) (v : F), ‖B v - c‖ ≤ ‖A₁ u + A₂ v - b‖ := by
    intro u v
    have h := hPy (A₁ u + A₂ v - b)
    rw [hQr] at h
    have : ‖B v - c‖ ^ 2 ≤ ‖A₁ u + A₂ v - b‖ ^ 2 := by nlinarith [sq_nonneg ‖P (A₁ u + A₂ v - b)‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have L2 : ∀ (x : E) (y : F), A₁ x = P (b - A₂ y) → A₁ x + A₂ y - b = B y - c := by
    intro x y hx
    have h := hPQ (b - A₂ y)
    rw [hx, hB, eq_sub_of_add_eq h, map_sub]
    show _ = _ - Q b
    abel
  have L3 : ∀ (x : E) (y : F), ‖A₁ x + A₂ y - b‖ ≤ ‖B y - c‖ → A₁ x = P (b - A₂ y) := by
    intro x y hle
    have h := hPy (A₁ x + A₂ y - b)
    rw [hQr] at h
    have h2 : ‖A₁ x + A₂ y - b‖ ^ 2 ≤ ‖B y - c‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have h3 : ‖P (A₁ x + A₂ y - b)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖P (A₁ x + A₂ y - b)‖]
    have h4 : P (A₁ x + A₂ y - b) = 0 := by simpa using h3
    rw [map_sub, map_add, hPA] at h4
    rw [map_sub, ← sub_eq_zero, ← h4]
    abel
  refine ⟨?_, ?_⟩
  · rintro ⟨y0, hy0⟩
    have hS : IsCompact (Metric.sphere (0 : F) g) := isCompact_sphere 0 g
    have hne : (Metric.sphere (0 : F) g).Nonempty := ⟨y0, by simpa using hy0⟩
    have hcont : Continuous fun v : F => ‖B v - c‖ := by fun_prop
    obtain ⟨y, hyS, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
    obtain ⟨x, hx⟩ := hPmem (b - A₂ y)
    refine ⟨x, y, by simpa using hyS, fun u v hv => ?_⟩
    rw [L2 x y hx]
    have : ‖B y - c‖ ≤ ‖B v - c‖ := hmin (by simpa using hv)
    exact this.trans (L1 u v)
  · intro x y
    constructor
    · rintro ⟨hy, hmin⟩
      have hx : A₁ x = P (b - A₂ y) := by
        apply L3
        obtain ⟨u, hu⟩ := hPmem (b - A₂ y)
        have := hmin u y hy
        rwa [L2 u y hu] at this
      refine ⟨hy, hx, ?_⟩
      rcases (norm_nonneg y).eq_or_lt with h | h
      · left; rw [← hy, ← h]
      · right
        apply nec B c y g (hy ▸ h) hy
        intro v hv
        obtain ⟨u, hu⟩ := hPmem (b - A₂ v)
        have := hmin u v hv
        rwa [L2 u v hu, L2 x y hx] at this
    · rintro ⟨hy, hx, hor⟩
      refine ⟨hy, fun u v hv => ?_⟩
      rw [L2 x y hx]
      refine le_trans ?_ (L1 u v)
      rcases hor with h0 | ⟨μ, h1, h2⟩
      · have hy0 : y = 0 := by rw [← norm_eq_zero, hy, h0]
        have hv0 : v = 0 := by rw [← norm_eq_zero, hv, h0]
        rw [hy0, hv0]
      · exact suff B c y v μ (hv.trans hy.symm) h1 h2
