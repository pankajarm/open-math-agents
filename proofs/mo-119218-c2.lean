import OMAStatements.S_mo_119218_c2
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Tactic.Abel

open OMA.S_mo_119218_c2

theorem OMA.solution : type_of% @OMA.S_mo_119218_c2.main := by
  intro G A B _ _ _ _ _ c a hl hr ha
  refine ⟨⟨?_,?_⟩,?_,?_,fun g h => (ha g h).2.1,?_⟩
  · intro e g h k
    have hh := congrArg Prod.snd (e.2.1 (g,0) (h,0) (k,0))
    simpa [obj] using hh
  · intro hc
    have unit (x) : obj c (1,0) x = x ∧ obj c x (1,0) = x := by
      simp [obj,hl,hr]
    have assoc (x y z) : obj c (obj c x y) z = obj c x (obj c y z) := by
      apply Prod.ext
      · exact mul_assoc _ _ _
      · simp only [obj, smul_add, mul_smul]
        rw [show x.2 + x.1 • y.2 + c x.1 y.1 + x.1 • y.1 • z.2 + c (x.1*y.1) z.1 =
          x.2 + x.1 • y.2 + x.1 • y.1 • z.2 + (c x.1 y.1 + c (x.1*y.1) z.1) by abel,
          hc]
        abel
    have leftInv (x) : ∃ y, obj c y x = (1,0) := by
      refine ⟨(x.1⁻¹, -(x.1⁻¹ • x.2 + c x.1⁻¹ x.1)), ?_⟩
      apply Prod.ext
      · exact inv_mul_cancel _
      · simp only [obj]
        abel
    refine ⟨unit,assoc,?_,fun _ _ => rfl,?_,?_,?_⟩
    · intro x
      obtain ⟨y,hy⟩ := leftInv x
      obtain ⟨z,hz⟩ := leftInv y
      have hz' : z = x := by
        calc
          z = obj c z (1,0) := (unit z).2.symm
          _ = x := by rw [← hy, ← assoc, hz, (unit x).1]
      exact ⟨y,hz' ▸ hz,hy⟩
    · rintro ⟨g,x⟩
      simp
    · intro u v
      simp [obj,hl]
    · intro x u
      simp [obj,hl,hr,add_comm]
  · intro g u v x y
    simp only [arr,smul_add]
    abel
  · intro g h k u v w
    simp only [arr,smul_add,mul_smul]
    abel
  · unfold pentagon
    apply forall_congr'
    intro g
    apply forall_congr'
    intro h
    apply forall_congr'
    intro k
    apply forall_congr'
    intro l
    simp only [arr, smul_zero,add_zero,zero_add]
    have hcalc : a g h k + a g (h*k) l + g • a h k l -
        (a (g*h) k l + a g h (k*l)) =
        g • a h k l - a (g*h) k l + a g (h*k) l - a g h (k*l) + a g h k := by abel
    rw [eq_comm, ← sub_eq_zero,hcalc]
