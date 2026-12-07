import OMAStatements.S_mo_252660
import Mathlib

open MeasureTheory Metric in
theorem OMA.aux269_card_bound {n : ℕ} (d R : ℝ) (hd : 0 < d) (hR0 : 0 < R)
    (F : Finset (EuclideanSpace ℝ (Fin n)))
    (hsep : (F : Set (EuclideanSpace ℝ (Fin n))).Pairwise (fun x y => d ≤ dist x y))
    (hR : ∀ x ∈ F, ‖x‖ < R) :
    (F.card : ENNReal) * ENNReal.ofReal ((d/2)^n) ≤ ENNReal.ofReal ((R + d/2)^n) := by
  by_cases hn : n = 0
  · subst hn
    simp only [pow_zero, ENNReal.ofReal_one, mul_one]
    exact_mod_cast Finset.card_le_one.2 (fun a _ b _ => by ext i; exact i.elim0)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hU : (⋃ x ∈ F, ball x (d/2)) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (R + d/2) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, hx, hy⟩ := hy
    rw [mem_ball] at hy
    rw [mem_ball, dist_zero_right]
    have h1 := dist_triangle y x 0
    simp only [dist_zero_right] at h1
    have := hR x hx
    linarith
  have hdisj : (F : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint (fun x => ball x (d/2)) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by linarith [hsep hx hy hxy])
  have hmeas := measure_biUnion_finset (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    hdisj (fun x _ => measurableSet_ball)
  have hvol : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r →
      volume (ball x r) = ENNReal.ofReal (r^n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x r hr
    rw [Measure.addHaar_ball _ _ hr, finrank_euclideanSpace_fin]
  have h := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hU
  rw [hmeas] at h
  simp_rw [hvol _ _ (le_of_lt (half_pos hd))] at h
  rw [Finset.sum_const, nsmul_eq_mul, hvol 0 (R + d/2) (by linarith), ← mul_assoc] at h
  exact (ENNReal.mul_le_mul_iff_left (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne).1 h

theorem OMA.solution : type_of% @OMA.S_mo_252660.main := by
  intro n d hd f hf hm S h0 hsep
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  let sh : S → ℕ := fun x => ⌊‖(x : EuclideanSpace ℝ (Fin n))‖ / d⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to (g := sh) (t := F.image sh)
    (fun x hx => Finset.mem_image_of_mem sh hx)]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (ENNReal.sum_le_tsum _)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [if_true]
    have hsub : F.filter (fun x => sh x = 0) ⊆ {⟨0, h0⟩} := by
      intro x hx
      simp only [Finset.mem_filter, sh, Nat.floor_eq_zero] at hx
      obtain ⟨-, hx⟩ := hx
      rw [Finset.mem_singleton]
      by_contra hne
      have : d ≤ dist (x : EuclideanSpace ℝ (Fin n)) 0 := hsep x.2 h0 (fun h => hne (Subtype.ext h))
      rw [dist_zero_right] at this
      rw [div_lt_one hd] at hx
      linarith
    calc _ ≤ ∑ x ∈ ({⟨0, h0⟩} : Finset S), ENNReal.ofReal (f ‖(x : EuclideanSpace ℝ (Fin n))‖) :=
          Finset.sum_le_sum_of_subset hsub
      _ = _ := by simp
  · have hk0 : k ≠ 0 := hk.ne'
    simp only [hk0, if_false]
    set G := F.filter (fun x => sh x = k) with hG
    have hmem : ∀ x ∈ G, (k : ℝ) * d ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖ ∧
        ‖(x : EuclideanSpace ℝ (Fin n))‖ < (k + 1) * d := by
      intro x hx
      simp only [hG, Finset.mem_filter, sh] at hx
      obtain ⟨-, hx⟩ := hx
      have h1 := Nat.floor_le (div_nonneg (norm_nonneg (x : EuclideanSpace ℝ (Fin n))) hd.le)
      have h2 := Nat.lt_floor_add_one (‖(x : EuclideanSpace ℝ (Fin n))‖ / d)
      rw [hx] at h1 h2
      constructor
      · rwa [le_div_iff₀ hd] at h1
      · rwa [div_lt_iff₀ hd] at h2
    have hkd : d ≤ (k : ℝ) * d := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hval : ∀ x ∈ G, ENNReal.ofReal (f ‖(x : EuclideanSpace ℝ (Fin n))‖) ≤
        ENNReal.ofReal (f ((k : ℝ) * d)) := by
      intro x hx
      apply ENNReal.ofReal_le_ofReal
      obtain ⟨h1, _⟩ := hmem x hx
      exact hm hkd (le_trans hkd h1) h1
    have hcard : (G.card : ENNReal) ≤ (2 * (k : ENNReal) + 3) ^ n := by
      have hc := OMA.aux269_card_bound d ((k + 1) * d) hd (by positivity)
        (G.map (Function.Embedding.subtype _)) ?_ ?_
      · rw [Finset.card_map] at hc
        have e : (k + 1 : ℝ) * d + d / 2 = (2 * k + 3) * (d / 2) := by ring
        rw [e, mul_pow, ENNReal.ofReal_mul (by positivity)] at hc
        have hc2 := (ENNReal.mul_le_mul_iff_left
          (ENNReal.ofReal_pos.2 (pow_pos (half_pos hd) n)).ne' ENNReal.ofReal_ne_top).1 hc
        refine le_trans hc2 (le_of_eq ?_)
        rw [ENNReal.ofReal_pow (by positivity)]
        have : (2 * (k : ℝ) + 3) = ((2 * k + 3 : ℕ) : ℝ) := by push_cast; ring
        rw [this, ENNReal.ofReal_natCast]
        push_cast
        ring
      · rw [Finset.coe_map]
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hxy
        exact hsep x.2 y.2 hxy
      · intro y hy
        rw [Finset.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact (hmem x hx).2
    calc _ ≤ ∑ x ∈ G, ENNReal.ofReal (f ((k : ℝ) * d)) := Finset.sum_le_sum hval
      _ = G.card * ENNReal.ofReal (f ((k : ℝ) * d)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
