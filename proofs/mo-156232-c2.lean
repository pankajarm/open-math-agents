import OMAStatements.S_mo_156232_c2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_156232_c2 Metric Set Function

theorem OMA.solution : type_of% @OMA.S_mo_156232_c2.main := by
  intro a b c d ha hd y
  constructor
  · dsimp [y, absolute]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp <;> field_simp <;> ring
  intro F L t₀ r k hr hk lip residual
  let g := step F L y
  let B := closedBall t₀ r
  have center : t₀ ∈ B := mem_closedBall_self hr.le
  have maps : MapsTo g B B := by
    intro u hu
    apply mem_closedBall.mpr
    calc
      dist (g u) t₀ ≤ dist (g u) (g t₀) + dist (g t₀) t₀ := dist_triangle _ _ _
      _ ≤ (k : ℝ) * dist u t₀ + (1 - (k : ℝ)) * r :=
        add_le_add (lip.dist_le_mul u hu t₀ center) residual
      _ ≤ (k : ℝ) * r + (1 - (k : ℝ)) * r :=
        add_le_add_left (mul_le_mul_of_nonneg_left (mem_closedBall.mp hu) k.2) _
      _ = r := by ring
  have contract : ContractingWith k (maps.restrict g B B) :=
    ⟨hk, fun u v => lip u.property v.property⟩
  obtain ⟨t, ht, fixed, lim, _⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete maps contract center
      (edist_ne_top _ _)
  have matchF (x : Triple) : IsFixedPt g x ↔ F x = y := by
    change x + L (y - F x) = x ↔ _
    rw [add_eq_left, map_eq_zero_iff L L.injective, sub_eq_zero, eq_comm]
  refine ⟨t, ht, (matchF t).mp fixed, ?_, lim⟩
  intro u hu h
  have a₁ : IsFixedPt (maps.restrict g B B) ⟨u,hu⟩ := Subtype.ext ((matchF u).mpr h)
  have a₂ : IsFixedPt (maps.restrict g B B) ⟨t,ht⟩ := Subtype.ext fixed
  exact congrArg Subtype.val (contract.fixedPoint_unique' a₁ a₂)
