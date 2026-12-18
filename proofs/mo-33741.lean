import OMAStatements.S_mo_33741
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_33741 in
theorem OMA.solution : type_of% @OMA.S_mo_33741.main := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, ?_, by decide, ?_, by decide⟩
  · rintro ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, ⟨e0, e1, e2⟩⟩
      ⟨⟨⟨f0, f1, f2⟩, ⟨g0, g1, g2⟩, ⟨i0, i1, i2⟩, ⟨j0, j1, j2⟩⟩,
       ⟨⟨k0, k1, k2⟩, ⟨l0, l1, l2⟩, ⟨m0, m1, m2⟩, ⟨n0, n1, n2⟩⟩⟩
    simp only [gysinPush, ptMul, ptLift, htSub, htAdd, htMul, htNeg, htZero, cp2Zero, cp2Add,
      cp2Mul, cp2Neg, c1TCP2, c2TCP2, htFromCP2, chernTCP2, cp2One, cp2H, RingHT.mk.injEq,
      CP2Class.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> ring
  all_goals
    intro d
    simp only [integrateHT, thomA1, thomA2, thomA3, gysinPush, ptMul, ptLift, ptAdd, ptScale,
      ptX, htScale, cp2Scale, htOne, htT, classU, critClass, htSub, htAdd, htMul, htNeg, htZero,
      cp2Zero, cp2Add, cp2Mul, cp2Neg, c1TCP2, c2TCP2, htFromCP2, chernTCP2, cp2One, cp2H]
    ring
