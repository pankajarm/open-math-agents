import OMAStatements.S_mo_420697
import Mathlib

namespace OMA.P420697
open OMA.S_mo_420697 Metric NormedSpace Set
open scoped InnerProductSpace

theorem unit_norm {n : ℕ} (v : Sphere n) : ‖(v : E n)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp v.2

theorem radial_unit {n : ℕ} (g : SphereDiffeomorph n) (s : ℝ) (hs : 0 < s) (w : Sphere n) :
    radialExtension g (s • (w : E n)) = (g w : E n) := by
  have hw : (w : E n) ≠ 0 := by
    intro h; have := unit_norm w; rw [h] at this; simp at this
  have hx : s • (w : E n) ≠ 0 := smul_ne_zero hs.ne' hw
  unfold radialExtension
  rw [dif_neg hx]
  have e : (⟨normalize (s • (w : E n)), mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩ :
      Sphere n) = w := by
    apply Subtype.ext
    simp only
    rw [normalize_smul_of_pos hs, normalize_eq_self_of_norm_eq_one (unit_norm w)]
  rw [e]

theorem g_id {n : ℕ} (g : SphereDiffeomorph n) (hg : MonotoneRadialExtension g)
    (v : Sphere n) : g v = v := by
  have hgw : g (g.symm v) = v := g.apply_symm_apply v
  have hV := unit_norm v
  have hW := unit_norm (g.symm v)
  have hG := unit_norm (g v)
  have key : ∀ s : ℝ, 0 < s → s < 1 →
      s * ⟪(g v : E n) - v, (g.symm v : E n)⟫_ℝ ≤ ⟪(g v : E n) - v, (v : E n)⟫_ℝ := by
    intro s hs hs1
    have hw0 : (g.symm v : E n) ≠ 0 := by
      intro h; rw [h] at hW; simp at hW
    have hx : s • (g.symm v : E n) ≠ 0 := smul_ne_zero hs.ne' hw0
    have hv : (v : E n) - s • (g.symm v : E n) ≠ 0 := by
      intro h
      have h2 : ‖(v : E n)‖ = ‖s • (g.symm v : E n)‖ := by rw [sub_eq_zero.mp h]
      rw [norm_smul, hW, hV, Real.norm_eq_abs, abs_of_pos hs] at h2
      linarith
    have hm := hg _ hx _ hv
    have h0 : (0:ℝ) ∈ {t : ℝ | s • (g.symm v : E n) + t • ((v : E n) - s • (g.symm v : E n)) ≠ 0} := by
      simp only [Set.mem_ofPred_eq, zero_smul, add_zero]; exact hx
    have h1 : (1:ℝ) ∈ {t : ℝ | s • (g.symm v : E n) + t • ((v : E n) - s • (g.symm v : E n)) ≠ 0} := by
      simp only [Set.mem_ofPred_eq, one_smul, add_sub_cancel]
      intro h; rw [h] at hV; simp at hV
    have := hm h0 h1 zero_le_one
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at this
    rw [radial_unit g s hs (g.symm v), hgw] at this
    have hVrad : radialExtension g (v : E n) = (g v : E n) := by
      have := radial_unit g 1 one_pos v; simpa using this
    rw [hVrad] at this
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at this
    rw [inner_sub_left, inner_sub_left]; linarith
  have hnn : 0 ≤ ⟪(g v : E n) - v, (v : E n)⟫_ℝ := by
    by_contra hneg
    rw [not_le] at hneg
    rcases le_or_gt 0 ⟪(g v : E n) - v, (g.symm v : E n)⟫_ℝ with hb | hb
    · have := key (1/2) (by norm_num) (by norm_num); nlinarith
    · set a := ⟪(g v : E n) - v, (v : E n)⟫_ℝ
      set b := ⟪(g v : E n) - v, (g.symm v : E n)⟫_ℝ
      have hpos : 0 < a / (2*b) := div_pos_of_neg_of_neg hneg (by linarith)
      have hs : 0 < min (1/2) (a/(2*b)) := lt_min (by norm_num) hpos
      have := key _ hs (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
      have hle : min (1/2) (a/(2*b)) ≤ a/(2*b) := min_le_right _ _
      have h3 : a/(2*b) * b ≤ min (1/2) (a/(2*b)) * b := mul_le_mul_of_nonpos_right hle hb.le
      have hb0 : b ≠ 0 := hb.ne
      have h4 : a/(2*b)*b = a/2 := by field_simp
      linarith
  have e1 : ⟪(g v : E n) - v, (v : E n)⟫_ℝ = ⟪(g v : E n), (v : E n)⟫_ℝ - 1 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hV]; ring
  have hle := real_inner_le_norm (g v : E n) (v : E n)
  have hGV : ‖(g v : E n) - v‖^2 = 0 := by
    rw [@norm_sub_sq_real, hG, hV]; rw [hG, hV] at hle; nlinarith
  apply Subtype.ext
  have : ‖(g v : E n) - v‖ = 0 := by nlinarith [norm_nonneg ((g v : E n) - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end OMA.P420697

open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_420697.main := by
  intro n g hg
  refine ⟨closedBall 0 1, isCompact_closedBall _ _, convex_closedBall _ _, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]; simp
  · intro v
    have hv := OMA.P420697.unit_norm v
    refine ⟨v, ?_, ?_⟩
    · rw [frontier_closedBall _ one_ne_zero]
      ext p
      simp only [Set.mem_inter_iff, mem_sphere_zero_iff_norm, OMA.S_mo_420697.positiveRay,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hp, t, ht, rfl⟩
        rw [norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht] at hp
        rw [show t = 1 by linarith, one_smul]
      · rintro rfl
        exact ⟨hv, 1, one_pos, by simp⟩
    · rw [OMA.P420697.g_id g hg v]
      ext u
      have hu := OMA.P420697.unit_norm u
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, mem_closedBall_zero_iff]
      constructor
      · intro h
        have h1 := h u (le_of_eq hu)
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu] at h1
        apply Subtype.ext
        have h2 : ‖(u : _) - (v : OMA.S_mo_420697.E n)‖^2 = 0 := by
          rw [@norm_sub_sq_real, hu, hv]
          have := real_inner_le_norm (u : OMA.S_mo_420697.E n) v
          rw [hu, hv] at this; nlinarith
        have : ‖(u : _) - (v : OMA.S_mo_420697.E n)‖ = 0 := by
          nlinarith [norm_nonneg ((u : OMA.S_mo_420697.E n) - v)]
        exact sub_eq_zero.mp (norm_eq_zero.mp this)
      · rintro rfl z hz
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu]
        have := real_inner_le_norm (u : OMA.S_mo_420697.E n) z
        rw [hu] at this; nlinarith

