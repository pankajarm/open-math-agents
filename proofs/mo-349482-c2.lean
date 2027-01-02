import OMAStatements.S_mo_349482_c2
import Mathlib

open Set

namespace P2_mo_349482

lemma halfGrad_id {x : ℝ} (hx : 0 ≤ x) : OMA.S_mo_349482_c2.halfGrad (fun x => x) x = 1 := by
  unfold OMA.S_mo_349482_c2.halfGrad
  split_ifs with h
  · simp
  · have : x = 0 := by linarith [not_lt.mp h]
    subst this
    rw [derivWithin_id' _ _ (uniqueDiffWithinAt_Ici 0)]
    norm_num

end P2_mo_349482

theorem OMA.solution : type_of% @OMA.S_mo_349482_c2.main := by
  intro p hp
  have hd : ∀ t : ℝ, HasDerivWithinAt (fun s => p + s) 1 (Ici t) t := fun t =>
    ((hasDerivAt_id t).const_add p).hasDerivWithinAt
  refine ⟨?_, ?_, by ring, by ring, P2_mo_349482.halfGrad_id le_rfl, ?_, ?_, ?_⟩
  · exact (LinearMap.id : ℝ →ₗ[ℝ] ℝ).concaveOn (convex_Ici 0)
  · intro t ht
    refine ⟨by linarith [ht.1], ?_⟩
    rw [P2_mo_349482.halfGrad_id (by linarith [ht.1])]
    exact hd t
  · rw [P2_mo_349482.halfGrad_id le_rfl]; norm_num
  · rw [P2_mo_349482.halfGrad_id le_rfl]; exact hd (-p)
  · rintro T hT ⟨c, hc0, hpos, hcont, hder⟩
    set t0 : ℝ := -(T + p) / 2 with ht0
    have ht0T : -T < t0 := by rw [ht0]; linarith
    have ht00 : t0 < 0 := by rw [ht0]; linarith
    have hsub : Icc t0 0 ⊆ Ioc (-T) 0 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have hconst := constant_of_has_deriv_right_zero (f := fun s => c s - s) (a := t0) (b := 0)
      ((hcont.mono hsub).sub continuousOn_id) (fun x hx => by
        have hx' : x ∈ Ioo (-T) 0 := ⟨by linarith [hx.1], hx.2⟩
        have h1 := hder x hx'
        rw [P2_mo_349482.halfGrad_id (hpos x ⟨hx'.1, hx'.2.le⟩)] at h1
        have h2 := h1.sub (hasDerivWithinAt_id x (Ici x))
        rw [sub_self] at h2
        exact h2)
    have := hconst 0 ⟨ht00.le, le_rfl⟩
    simp only [hc0, sub_zero] at this
    have hct0 := hpos t0 ⟨ht0T, ht00.le⟩
    have : c t0 = p + t0 := by linarith
    rw [ht0] at this
    linarith
