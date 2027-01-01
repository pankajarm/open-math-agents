import OMAStatements.S_mo_444570_c2
import Mathlib

namespace W4a444570

open MeasureTheory Metric OMA.S_mo_444570_c2

/-- A vector at most as long is a multiple `t ∈ [0, 1]` of a rotated or reflected copy. -/
theorem exists_isometry (u v : Plane) (h : ‖u‖ ≤ ‖v‖) :
    ∃ (R : Plane ≃ₗᵢ[ℝ] Plane) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ u = t • R v := by
  by_cases hu : u = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ _, 0, le_rfl, zero_le_one, by simp [hu]⟩
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv' : 0 < ‖v‖ := hu'.trans_le h
  have hn : ‖v‖ = ‖(‖v‖ / ‖u‖) • u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨Submodule.reflection (Submodule.span ℝ {v - (‖v‖ / ‖u‖) • u})ᗮ, ‖u‖ / ‖v‖, by positivity,
    (div_le_one hv').mpr h, ?_⟩
  rw [Submodule.reflection_sub hn, smul_smul, div_mul_div_cancel₀ hv'.ne', div_self hu'.ne', one_smul]

theorem volume_mono {c₁ c₂ d₁ d₂ : Plane} {r : ℝ} (h : dist d₁ d₂ ≤ dist c₁ c₂) :
    volume (Lens c₁ c₂ r) ≤ volume (Lens d₁ d₂ r) := by
  rw [dist_eq_norm, dist_eq_norm] at h
  obtain ⟨R, t, h0, h1, ht⟩ := exists_isometry (d₁ - d₂) (c₁ - c₂) h
  let φ : Plane → Plane := fun x => R (x - (1 / 2 : ℝ) • (c₁ + c₂)) + (1 / 2 : ℝ) • (d₁ + d₂)
  have hφ : MeasurePreserving φ volume volume :=
    (measurePreserving_add_right volume _).comp (R.measurePreserving.comp (measurePreserving_sub_right volume _))
  have hcl : IsClosed (Lens d₁ d₂ r) := isClosed_closedBall.inter isClosed_closedBall
  rw [← hφ.measure_preimage hcl.measurableSet.nullMeasurableSet]
  refine measure_mono ?_
  rintro x ⟨hx1, hx2⟩
  rw [mem_closedBall, dist_eq_norm] at hx1 hx2
  have comb : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → ‖a • (x - c₁) + b • (x - c₂)‖ ≤ r := by
    intro a b ha hb hab
    calc ‖a • (x - c₁) + b • (x - c₂)‖ ≤ a * ‖x - c₁‖ + b * ‖x - c₂‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * r + b * r := by gcongr
      _ = r := by rw [← add_mul, hab, one_mul]
  constructor
  · rw [mem_closedBall, dist_eq_norm]
    have : φ x - d₁ = R (((1 + t) / 2) • (x - c₁) + ((1 - t) / 2) • (x - c₂)) := by
      have e1 : φ x - d₁ = R (x - (1 / 2 : ℝ) • (c₁ + c₂)) - (1 / 2 : ℝ) • (d₁ - d₂) := by
        simp only [φ]; module
      rw [e1, ht, ← map_smul, ← map_smul, ← map_sub]
      congr 1
      module
    rw [this, LinearIsometryEquiv.norm_map]
    exact comb _ _ (by linarith) (by linarith) (by ring)
  · rw [mem_closedBall, dist_eq_norm]
    have : φ x - d₂ = R (((1 - t) / 2) • (x - c₁) + ((1 + t) / 2) • (x - c₂)) := by
      have e1 : φ x - d₂ = R (x - (1 / 2 : ℝ) • (c₁ + c₂)) + (1 / 2 : ℝ) • (d₁ - d₂) := by
        simp only [φ]; module
      rw [e1, ht, ← map_smul, ← map_smul, ← map_add]
      congr 1
      module
    rw [this, LinearIsometryEquiv.norm_map]
    exact comb _ _ (by linarith) (by linarith) (by ring)

theorem centres_eq (S : Finset Plane) (r : ℝ) : Centres S r = ⋂ p ∈ S, closedBall p r := by
  ext c
  simp only [Centres, Set.mem_ofPred_eq, Set.mem_iInter, Set.subset_def, mem_closedBall, Finset.mem_coe]
  exact forall₂_congr fun p _ => by rw [dist_comm]

theorem compact_centres {S : Finset Plane} (hS : S.Nonempty) (r : ℝ) : IsCompact (Centres S r) := by
  obtain ⟨p, hp⟩ := hS
  rw [centres_eq]
  exact (isCompact_closedBall p r).of_isClosed_subset
    (isClosed_biInter fun _ _ => isClosed_closedBall) (Set.biInter_subset_of_mem hp)

end W4a444570

open W4a444570 MeasureTheory Metric OMA.S_mo_444570_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_444570_c2.main := by
  intro S r hS hK
  refine ⟨?_, ?_⟩
  · have hc := compact_centres hS r
    obtain ⟨⟨c₁, c₂⟩, hm, hmax⟩ := (hc.prod hc).exists_isMaxOn (hK.prod hK)
      (f := fun z : Plane × Plane => dist z.1 z.2) continuous_dist.continuousOn
    exact ⟨c₁, c₂, hm.1, hm.2, fun x hx y hy => isMaxOn_iff.mp hmax (x, y) (Set.mk_mem_prod hx hy)⟩
  · rintro c₁ c₂ ⟨h1, h2, hmax⟩
    refine ⟨Set.subset_inter h1 h2, fun d₁ d₂ hd => volume_mono (hmax _ ?_ _ ?_)⟩
    · exact hd.trans Set.inter_subset_left
    · exact hd.trans Set.inter_subset_right
