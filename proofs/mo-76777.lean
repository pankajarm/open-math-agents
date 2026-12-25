import OMAStatements.S_mo_76777
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76777.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A X _ _ x₀
    refine ⟨Equiv.vaddConst x₀, ?_, ?_, ?_⟩
    · intro a b
      simp [add_vadd]
    · simp
    · exact (Nat.card_congr (Equiv.vaddConst x₀)).symm
  · intro A X Y _ _ _ x₀ y₀
    refine ⟨(Equiv.vaddConst x₀).symm.trans (Equiv.vaddConst y₀), ?_, ?_⟩
    · intro a x
      simp [vadd_vsub_assoc, add_vadd]
    · simp
  · intro G A X _ _ _ actA actX h x₀ c hc g k
    have e : c (g * k) +ᵥ x₀ = (actA g (c k) + c g) +ᵥ x₀ := by
      rw [← hc, map_mul, Equiv.Perm.mul_apply, hc k, h, hc g, add_vadd]
    exact vadd_right_cancel x₀ e
  · intro a b
    constructor <;> intro h <;> omega
