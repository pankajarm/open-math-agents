import OMAStatements.S_mo_356622
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_356622

theorem OMA.shift_norm_356622 {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℂ) (s : G) :
    ‖WithLp.toLp 2 (fun x => f (x + s))‖ = ‖WithLp.toLp 2 f‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight s) (fun x => ‖f x‖ ^ 2)

theorem OMA.hecke_eq_356622 {G : Type} [AddCommGroup G] [Fintype G] (ρ f : G → ℂ) :
    WithLp.toLp 2 (heckeOp ρ f) = ∑ s : G, ρ s • WithLp.toLp 2 (fun x => f (x + s)) := by
  ext x
  simp [heckeOp, WithLp.ofLp_sum, Finset.sum_apply]

theorem OMA.solution : type_of% @OMA.S_mo_356622.main := by
  intro G _ _
  refine ⟨?_, ?_, ?_⟩
  · intro g ρ f
    funext x
    simp only [heckeOp, OMA.S_mo_356622.trans]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    congr 2
    abel
  · intro ρ₁ ρ₂ f
    funext x
    simp only [heckeOp, conv, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft s)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [Equiv.coe_addLeft]
    rw [show x + s + t = x + (s + t) by abel, show s + t - s = t by abel]
    ring
  · intro ρ f
    rw [OMA.hecke_eq_356622, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
    rw [norm_smul, OMA.shift_norm_356622]
