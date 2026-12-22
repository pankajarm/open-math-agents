import OMAStatements.S_mo_198774
import Mathlib

namespace OMA.W198774

open OMA.S_mo_198774

/-- rotation by `a` on `ZMod 3` -/
def rot (a : ZMod 3) : Equiv.Perm (ZMod 3) := Equiv.addRight a

theorem rot_cube (a : ZMod 3) : rot a ^ 3 = 1 := by
  revert a; decide

theorem rot_conj (a b : ZMod 3) (h : a ≠ b) :
    ∃ g : Equiv.Perm (ZMod 3), g * (rot a * (rot b)⁻¹) * g⁻¹ = rot 1 := by
  revert a b; decide

theorem rot_one_ne : rot 1 ≠ 1 := by decide

theorem cube_inj (x y : Equiv.Perm (ZMod 3)) (hx : x ^ 3 = 1) (hy : y ^ 3 = 1)
    (h : x 0 = y 0) : x = y := by
  revert x y; decide

theorem main_proof {V : Type*} (G : SimpleGraph V) :
    (∃ col : V → ZMod 3, ∀ u v, G.Adj u v → col u ≠ col v) ↔ IsSolvable G := by
  constructor
  · rintro ⟨col, hcol⟩
    refine ⟨rot 1, fun v => rot (col v), rot_one_ne, rot_cube 1, fun v => rot_cube _, ?_⟩
    intro u v huv
    exact rot_conj _ _ (hcol u v huv)
  · rintro ⟨c, f, hc1, _, hf, hadj⟩
    refine ⟨fun v => f v 0, fun u v huv heq => ?_⟩
    have he : f u = f v := cube_inj _ _ (hf u) (hf v) heq
    obtain ⟨g, hg⟩ := hadj u v huv
    apply hc1
    rw [← hg, he, mul_inv_cancel, mul_one, mul_inv_cancel]

end OMA.W198774

theorem OMA.solution : type_of% @OMA.S_mo_198774.main :=
  fun G => OMA.W198774.main_proof G
