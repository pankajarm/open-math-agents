import OMAStatements.S_mo_291168_c2
import Mathlib

namespace W4M291168

open OMA.S_mo_291168_c2

/-- The quarter-turn of the lattice as an equivalence. -/
def sigma : ℤ × ℤ ≃ ℤ × ℤ where
  toFun n := (n.2, -n.1)
  invFun n := (-n.2, n.1)
  left_inv n := by simp
  right_inv n := by simp

lemma rot_eq (ψ : ℤ × ℤ → ℂ) : rot ψ = ψ ∘ sigma := by
  funext n; rfl

lemma dual (α : ℝ) (lam : ℂ) (h : lam ≠ 0) (ψ : ℤ × ℤ → ℂ) :
    rot (magLap α lam ψ) = lam • magLap α lam⁻¹ (rot ψ) := by
  funext n
  obtain ⟨a, b⟩ := n
  simp only [rot, magLap, Pi.smul_apply, smul_eq_mul, Int.cast_neg, mul_neg, neg_neg,
    neg_add', neg_sub']
  field_simp
  ring_nf

end W4M291168

open W4M291168 OMA.S_mo_291168_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_291168_c2.main := by
  refine ⟨fun α lam h ψ => dual α lam h ψ, fun ψ => ⟨?_, ?_⟩, fun ψ => ?_⟩
  · funext n; simp [rot, rotInv]
  · funext n; simp [rot, rotInv]
  · rw [rot_eq]
    exact ⟨sigma.summable_iff (f := fun n => ‖ψ n‖ ^ 2),
      sigma.tsum_eq (fun n => ‖ψ n‖ ^ 2)⟩
