import OMAStatements.S_mo_420394
import Mathlib

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_420394.main := by
  intro n hn C D hC hD hCc hDc hdisj
  set K : Set (Fin n → ℝ) := C - D with hKdef
  have hK : Convex ℝ K := hCc.sub hDc
  have h0 : (0 : Fin n → ℝ) ∉ K := by
    rintro ⟨c, hc, d, hd, h⟩
    rw [sub_eq_zero] at h
    subst h
    exact Set.disjoint_left.1 hdisj hc hd
  suffices ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∀ k ∈ K, 0 ≤ dotProduct a k by
    obtain ⟨a, ha, hk⟩ := this
    refine ⟨a, ha, fun c hc d hd => ?_⟩
    have := hk (c - d) (Set.sub_mem_sub hc hd)
    rw [dotProduct_sub] at this
    linarith
  by_cases hKe : K.Nonempty
  swap
  · refine ⟨Pi.single ⟨0, hn⟩ 1, ?_, fun k hk => (hKe ⟨k, hk⟩).elim⟩
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  have key : ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ k ∈ K, 0 ≤ f k := by
    by_cases hint : (interior K).Nonempty
    · obtain ⟨f, hf, hfK⟩ := geometric_hahn_banach_of_nonempty_interior_point hK
        (fun h => h0 (interior_subset h)) hint
      refine ⟨-(f : (Fin n → ℝ) →ₗ[ℝ] ℝ), ?_, fun k hk => ?_⟩
      · intro h
        apply hf
        ext v
        have := LinearMap.congr_fun h v
        simpa using this
      · have := hfK k hk
        simp only [map_zero] at this
        simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
        linarith
    · have hspan : affineSpan ℝ K ≠ ⊤ := by
        intro h
        apply hint
        rw [← hK.convexHull_eq]
        exact interior_convexHull_nonempty_iff_affineSpan_eq_top.2 h
      obtain ⟨k0, hk0⟩ := hKe
      have hne : ((affineSpan ℝ K : AffineSubspace ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)).Nonempty :=
        ⟨k0, mem_affineSpan ℝ hk0⟩
      have hdir : (affineSpan ℝ K).direction < ⊤ := lt_top_iff_ne_top.2
        (fun h => hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty hne).1 h))
      obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hdir inferInstance
      have hconst : ∀ k ∈ K, f k = f k0 := by
        intro k hk
        have hm : k - k0 ∈ (affineSpan ℝ K).direction :=
          AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hk) (mem_affineSpan ℝ hk0)
        have : f (k - k0) ∈ (affineSpan ℝ K).direction.map f := Submodule.mem_map_of_mem hm
        rw [hmap, Submodule.mem_bot, map_sub, sub_eq_zero] at this
        exact this
      rcases le_total 0 (f k0) with h | h
      · exact ⟨f, hf, fun k hk => (hconst k hk) ▸ h⟩
      · exact ⟨-f, neg_ne_zero.2 hf, fun k hk => by
          rw [LinearMap.neg_apply, hconst k hk]; linarith⟩
  obtain ⟨f, hf, hfK⟩ := key
  refine ⟨fun i => f (fun j => if i = j then 1 else 0), ?_, fun k hk => ?_⟩
  · intro h
    apply hf
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    have h' : ∀ i, f (fun j => if i = j then (1 : ℝ) else 0) = 0 := fun i => congrFun h i
    simp [h']
  · have := hfK k hk
    rw [LinearMap.pi_apply_eq_sum_univ f k] at this
    simpa [dotProduct, mul_comm] using this

