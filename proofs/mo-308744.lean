import OMAStatements.S_mo_308744
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_308744

theorem x218_fix_endpoints (f : unitInterval → unitInterval) (hs : StrictMono f)
    (hb : Function.Bijective f) : f 0 = 0 ∧ f 1 = 1 := by
  obtain ⟨a, ha⟩ := hb.2 0
  obtain ⟨c, hc⟩ := hb.2 1
  constructor
  · have h1 : f 0 ≤ f a := hs.monotone (unitInterval.nonneg' (t := a))
    rw [ha] at h1
    exact le_antisymm h1 unitInterval.nonneg'
  · have h1 : f c ≤ f 1 := hs.monotone (unitInterval.le_one' (t := c))
    rw [hc] at h1
    exact le_antisymm unitInterval.le_one' h1

theorem OMA.solution : type_of% @OMA.S_mo_308744.main := by
  refine ⟨x218_fix_endpoints, ⟨strictMono_id, continuous_id, Function.bijective_id⟩, ?_, ?_⟩
  · rintro f g ⟨hf1, hf2, hf3⟩ ⟨hg1, hg2, hg3⟩
    exact ⟨hf1.comp hg1, hf2.comp hg2, hf3.comp hg3⟩
  · rintro f ⟨hs, hc, hb⟩
    let e : unitInterval ≃ unitInterval := Equiv.ofBijective f hb
    let h : unitInterval ≃ₜ unitInterval := hc.homeoOfEquivCompactToT2 (f := e)
    refine ⟨e.symm, ⟨?_, ?_, e.symm.bijective⟩, fun x => e.symm_apply_apply x,
      fun y => e.apply_symm_apply y⟩
    · intro a b hab
      rw [← hs.lt_iff_lt]
      have h1 : f (e.symm a) = a := e.apply_symm_apply a
      have h2 : f (e.symm b) = b := e.apply_symm_apply b
      rw [h1, h2]
      exact hab
    · exact h.symm.continuous
