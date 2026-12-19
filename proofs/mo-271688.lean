import OMAStatements.S_mo_271688
import Mathlib
-- Credit: @pankajarm

namespace OMA.X266w1

open OMA.S_mo_271688

theorem zmodNo : ∀ y z : ZMod 3, (1 : ZMod 3) ≠ 2 * y ^ 2 - y * z + 2 * z ^ 2 := by
  decide

theorem v2Irred (e : L3Vec) (h0 : l3Lattice.pair e e = 0) : l3Lattice.pair polV2 e ≠ 1 := by
  intro h1
  simp only [l3Lattice, polV2] at h0 h1
  have hx : ((e.x : ℤ) : ZMod 3) = 1 := by
    have : ((4 * e.x - 3 * e.y - 3 * e.z : ℤ) : ZMod 3) = 1 := by
      rw [show 4 * e.x - 3 * e.y - 3 * e.z = 1 by linarith]; simp
    push_cast at this
    have h3 : (3 : ZMod 3) = 0 := rfl
    have h4 : (4 : ZMod 3) = 1 := rfl
    rw [h3, h4] at this
    simpa using this
  have hq : ((e.x ^ 2 : ℤ) : ZMod 3) = ((2 * e.y ^ 2 - e.y * e.z + 2 * e.z ^ 2 : ℤ) : ZMod 3) := by
    rw [show e.x ^ 2 = 2 * e.y ^ 2 - e.y * e.z + 2 * e.z ^ 2 by linarith]
  push_cast at hq
  rw [hx] at hq
  exact zmodNo _ _ (by simpa using hq)

theorem blockEq : ∀ u v, l3Lattice.pair u v = (block 2 1 2).pair u v := by
  intro u v
  simp only [l3Lattice, block]
  ring

end OMA.X266w1

open OMA.S_mo_271688 in
theorem OMA.solution : type_of% @OMA.S_mo_271688.main := by
  intro Curve Surface K3 Mark jac km marked theta hreal hjac hiso
  obtain ⟨m, A, hm⟩ := hreal l3Lattice 2 1 2 (by norm_num) (by norm_num)
    OMA.X266w1.blockEq l3Embed l3Retract
    (fun u v => by simp only [l3Embed, addL, addU, U3Vec.mk.injEq]; refine ⟨trivial, trivial, trivial, ?_, trivial, ?_⟩ <;> ring)
    (fun u v => rfl)
    (fun u => rfl)
    (fun u v => by simp only [u3Lattice, l3Embed, l3Lattice]; ring)
  obtain ⟨C, hC, hCt⟩ := hjac m A l3Lattice hm polV1 (by decide) (by decide)
    (fun e _ h => by simp only [l3Lattice, polV1] at h; omega)
  obtain ⟨D, hD, hDt⟩ := hjac m A l3Lattice hm polV2 (by decide) (by decide)
    OMA.X266w1.v2Irred
  refine ⟨C, D, ?_, hC.trans hD.symm, by rw [hC, hD]⟩
  rintro rfl
  obtain ⟨g, hg⟩ := hiso m A l3Lattice hm C polV1 polV2 hCt hDt
  have h := g.map_pair polV1 (g.invFun ⟨1, 1, 0⟩)
  rw [hg, g.right_inv] at h
  simp only [l3Lattice, polV1, polV2] at h
  omega
