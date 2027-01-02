import OMAStatements.S_mo_182756_c2
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_182756_c2

namespace FramedPlane

private lemma first (p : V) (u : ℝ) :
    deriv (slice p u) = fun y => 3*y^2 + (u - p.2) := by
  have form : slice p u = fun y => y^3 + (u - p.2)*y := by
    funext y
    simp [slice, chart, eval]
  rw [form]
  funext y
  have h := ((hasDerivAt_pow 3 y).add
    ((hasDerivAt_id' y).const_mul (u - p.2))).deriv
  exact h.trans (by norm_num)

private lemma second (p : V) (u : ℝ) :
    deriv (deriv (slice p u)) = fun y => 6*y := by
  rw [first]
  funext y
  have h := (((hasDerivAt_pow 2 y).const_mul (3:ℝ)).add_const (u - p.2)).deriv
  exact h.trans (by norm_num <;> ring)

end FramedPlane

open FramedPlane

theorem OMA.solution : type_of% @OMA.S_mo_182756_c2.main := by
  refine ⟨⟨fun t p => (1-t) • p, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold Function.uncurry
    fun_prop
  · simp
  · simp
  · intro p q h
    have a := congrFun h (0,1)
    simp [eval] at a
    exact Prod.ext a.1 (by linarith [a.1,a.2])
  · unfold Function.uncurry eval
    fun_prop
  intro p u y
  refine ⟨(hasDerivAt_id' u).add_const (p.1*y^2), ?_, ?_, ?_, hasDerivAt_id' y, ?_, ?_, ?_, ?_⟩
  · intro z
    simp [eval, chart, Prod.ext_iff]
    constructor <;> intro h <;> linarith
  · unfold chart
    fun_prop
  · simpa [frame, chart] using (((hasDerivAt_pow 2 y).const_mul p.1).const_sub u)
  · intro v
    constructor
    · intro h
      refine ⟨v.2, ?_, ?_⟩
      · apply Prod.ext
        · change v.2 * -(p.1 * (2*y)) = v.1
          linarith
        · exact mul_one _
      · intro c hc
        have hc' := congrArg Prod.snd hc
        simpa [frame] using hc'
    · rintro ⟨c,rfl,_⟩
      change c * -(p.1 * (2*y)) + p.1*(2*y)*(c*1) = 0
      ring
  · rw [first]
    constructor <;> intro h <;> linarith
  · rw [second]
  · rw [second]
    simp
