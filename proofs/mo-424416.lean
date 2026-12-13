import OMAStatements.S_mo_424416
import Mathlib
-- Credit: @pankajarm
namespace OMA.X215w6B

theorem jac {L : Type} [LieRing L] (a b c : L × L) :
    OMA.S_mo_424416.cBracket a (OMA.S_mo_424416.cBracket b c) +
      OMA.S_mo_424416.cBracket b (OMA.S_mo_424416.cBracket c a) +
      OMA.S_mo_424416.cBracket c (OMA.S_mo_424416.cBracket a b) = 0 := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  simp only [OMA.S_mo_424416.cBracket, lie_add, lie_sub, Prod.mk_add_mk, Prod.mk_eq_zero]
  constructor
  · have h1 := lie_jacobi a1 b1 c1
    have h2 := lie_jacobi a1 b2 c2
    have h3 := lie_jacobi a2 b1 c2
    have h4 := lie_jacobi a2 b2 c1
    calc _ = (⁅a1, ⁅b1, c1⁆⁆ + ⁅b1, ⁅c1, a1⁆⁆ + ⁅c1, ⁅a1, b1⁆⁆)
          - (⁅a1, ⁅b2, c2⁆⁆ + ⁅b2, ⁅c2, a1⁆⁆ + ⁅c2, ⁅a1, b2⁆⁆)
          - (⁅a2, ⁅b1, c2⁆⁆ + ⁅b1, ⁅c2, a2⁆⁆ + ⁅c2, ⁅a2, b1⁆⁆)
          - (⁅a2, ⁅b2, c1⁆⁆ + ⁅b2, ⁅c1, a2⁆⁆ + ⁅c1, ⁅a2, b2⁆⁆) := by abel
      _ = 0 := by rw [h1, h2, h3, h4]; simp
  · have h1 := lie_jacobi a2 b2 c2
    have h2 := lie_jacobi a1 b1 c2
    have h3 := lie_jacobi a1 b2 c1
    have h4 := lie_jacobi a2 b1 c1
    calc _ = (⁅a1, ⁅b1, c2⁆⁆ + ⁅b1, ⁅c2, a1⁆⁆ + ⁅c2, ⁅a1, b1⁆⁆)
          + (⁅a1, ⁅b2, c1⁆⁆ + ⁅b2, ⁅c1, a1⁆⁆ + ⁅c1, ⁅a1, b2⁆⁆)
          + (⁅a2, ⁅b1, c1⁆⁆ + ⁅b1, ⁅c1, a2⁆⁆ + ⁅c1, ⁅a2, b1⁆⁆)
          - (⁅a2, ⁅b2, c2⁆⁆ + ⁅b2, ⁅c2, a2⁆⁆ + ⁅c2, ⁅a2, b2⁆⁆) := by abel
      _ = 0 := by rw [h1, h2, h3, h4]; simp

end OMA.X215w6B

theorem OMA.solution : type_of% @OMA.S_mo_424416.main := by
  intro L _ _ K P hKK hKP hPP
  refine ⟨?_, ?_, ?_, ?_, ?_, OMA.X215w6B.jac, ?_⟩
  · intro a b c
    simp only [OMA.S_mo_424416.cBracket, Prod.fst_add, Prod.snd_add, add_lie, Prod.mk_add_mk,
      Prod.mk.injEq]
    constructor <;> abel
  · intro a b c
    simp only [OMA.S_mo_424416.cBracket, Prod.fst_add, Prod.snd_add, lie_add, Prod.mk_add_mk,
      Prod.mk.injEq]
    constructor <;> abel
  · intro r a b
    simp only [OMA.S_mo_424416.cBracket, Prod.smul_fst, Prod.smul_snd, smul_lie, Prod.smul_mk,
      smul_sub, smul_add]
  · intro r a b
    simp only [OMA.S_mo_424416.cBracket, Prod.smul_fst, Prod.smul_snd, lie_smul, Prod.smul_mk,
      smul_sub, smul_add]
  · intro a
    simp only [OMA.S_mo_424416.cBracket, lie_self, sub_zero, Prod.mk_eq_zero, true_and]
    rw [← lie_skew a.2 a.1, add_neg_cancel]
  · intro a b ha1 ha2 hb1 hb2
    refine ⟨K.sub_mem (hKK _ ha1 _ hb1) (hPP _ ha2 _ hb2), P.add_mem (hKP _ ha1 _ hb2) ?_⟩
    rw [← lie_skew]
    exact P.neg_mem (hKP _ hb1 _ ha2)
