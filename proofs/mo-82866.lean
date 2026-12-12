import OMAStatements.S_mo_82866
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_82866

theorem r88w2_aux : (∃ s, IsProductStar s) ∧ ∀ s, IsProductStar s → s dy ≠ dx := by
  refine ⟨⟨fun b => (-(b (0,1))) • dx + (b (1,0)) • dy, ?_⟩, ?_⟩
  · intro a b
    simp only [wedge, pairing, dx, dy, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    ring
  · intro s hs h
    have h1 := hs dy dy
    rw [h] at h1
    simp only [wedge, pairing, dx, dy, LinearMap.fst_apply, LinearMap.snd_apply] at h1
    norm_num at h1

end OMA.S_mo_82866

theorem OMA.solution : type_of% @OMA.S_mo_82866.main := OMA.S_mo_82866.r88w2_aux
