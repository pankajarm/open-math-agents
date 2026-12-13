import OMAStatements.S_mo_359689
import Mathlib
-- Credit: @pankajarm

namespace X215w2C

open Polynomial

theorem unit_const {k : Type} [Field k] (u : (Polynomial k)ˣ) :
    u.1 = C (u.1.eval 0) ∧ u.1.eval 0 ≠ 0 := by
  obtain ⟨r, hr, hp⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hp, eval_C]
  exact ⟨rfl, hr.ne_zero⟩

theorem eval_one_eq {k : Type} [Field k] (u : (Polynomial k)ˣ) :
    u.1.eval 1 = u.1.eval 0 := by
  have h := (unit_const u).1
  rw [h, eval_C, eval_C]

theorem part1 (k : Type) [Field k] (c : Fin 4 → kˣ) :
    (∃ u : Fin 4 → (Polynomial k)ˣ,
        (u 0).1.eval 1 = (c 0 : k) * (u 1).1.eval 0 ∧
        (u 1).1.eval 1 = (c 1 : k) * (u 2).1.eval 0 ∧
        (u 2).1.eval 1 = (c 2 : k) * (u 3).1.eval 0 ∧
        (u 3).1.eval 1 = (c 3 : k) * (u 0).1.eval 0) ↔
      c 0 * c 1 * c 2 * c 3 = 1 := by
  constructor
  · rintro ⟨u, h0, h1, h2, h3⟩
    rw [eval_one_eq] at h0 h1 h2 h3
    have hne := (unit_const (u 0)).2
    apply Units.ext
    simp only [Units.val_mul, Units.val_one]
    have key : (u 0).1.eval 0 = ((c 0 : k) * c 1 * c 2 * c 3) * (u 0).1.eval 0 := by
      linear_combination h0 + (c 0 : k) * h1 + (c 0 : k) * c 1 * h2 + (c 0 : k) * c 1 * c 2 * h3
    have := mul_right_cancel₀ hne (key.symm.trans (one_mul _).symm)
    exact this
  · intro h
    let v : Fin 4 → kˣ := ![1, c 1 * c 2 * c 3, c 2 * c 3, c 3]
    refine ⟨fun i => Units.map (C : k →+* Polynomial k).toMonoidHom (v i), ?_⟩
    have hval : ∀ i, ((Units.map (C : k →+* Polynomial k).toMonoidHom (v i)) : Polynomial k)
        = C ((v i : kˣ) : k) := fun i => rfl
    simp only [hval, eval_C]
    have h' : ((c 0 : k) * c 1 * c 2 * c 3) = 1 := by
      have := congrArg Units.val h
      simpa using this
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Units.val_mul, Units.val_one, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals first | ring1 | exact mul_assoc _ _ _ | (rw [← h']; ring1) | simp [mul_assoc]

end X215w2C

open X215w2C in
theorem OMA.solution : type_of% @OMA.S_mo_359689.main := by
  refine ⟨fun k _ c => part1 k c, ?_⟩
  refine ⟨![Units.mk0 (2 : ℚ) two_ne_zero, 1, 1, 1], ?_⟩
  rw [part1]
  intro h
  have := congrArg Units.val h
  simp [Matrix.cons_val] at this
