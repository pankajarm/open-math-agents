import OMAStatements.S_mo_438325_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_438325_c2

private theorem diffSq (x y : ℝ) :
    |x^2-y^2| ≤ |x-y| * (|x|+|y|) := by
  rw [show x^2-y^2 = (x-y)*(x+y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_add_le x y) (abs_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_438325_c2.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro t r
    unfold potential
    refine ⟨le_max_left _ _,max_le (sq_nonneg _) ?_⟩
    rcases max_choice t 0 with h|h <;> rw [h] <;> nlinarith [sq_nonneg r]
  · intro t r s q
    unfold potential
    rw [max_comm 0,max_comm 0]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [show (max t 0)^2-r^2-((max s 0)^2-q^2) =
        ((max t 0)^2-(max s 0)^2)-(r^2-q^2) by ring]
    apply (abs_sub _ _).trans
    refine add_le_add ((diffSq _ _).trans ?_) (diffSq r q)
    have a (z : ℝ) : |max z 0| ≤ |z| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    exact mul_le_mul (abs_max_sub_max_le_abs _ _ _) (add_le_add (a t) (a s))
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  · intro u v hu hv
    unfold potential
    rw [max_eq_left (show 0 ≤ (u+v)/2 by linarith),
      show ((u+v)/2)^2-((v-u)/2)^2 = u*v by ring,max_eq_right (mul_nonneg hu hv)]
  intro D I S linear closed boundary product F K odd regular sx sy kx ky fubini
  have add (f g : Profile) : I (fun x => f x + g x) = I f + I g := by
    simpa using linear 1 1 f g
  have neg (f : Profile) : I (fun x => - f x) = - I f := by
    simpa using linear (-1) 0 f f
  have ibp (f : Profile) (h : S f) : I (timesX (D f)) = - I f := by
    have t := boundary _ (closed _ h).2
    rw [product f h] at t
    change I (fun x => f x + timesX (D f) x) = -(0 * f 0) at t
    rw [add] at t
    linarith
  have one (f : Profile) (h : S f) : I (fun x => x * D (D f) x) = f 0 := by
    change I (timesX (D (D f))) = _
    rw [ibp (D f) (closed _ h).1,boundary _ h,neg_neg]
  have two (f : Profile) (h : S f) : I (fun x => x^2 * D (D f) x) = 2 * I f := by
    have t := ibp _ (closed _ (closed _ h).1).2
    rw [product _ (closed _ h).1,ibp f h] at t
    have e : timesX (fun x => D f x + x * D (D f) x) =
        fun x => timesX (D f) x + x^2 * D (D f) x := by
      funext x
      unfold timesX
      ring
    rw [e,add (timesX (D f)) (fun x => x^2 * D (D f) x),ibp f h] at t
    linarith
  have first : I (fun v => v^2 * I (fun u => u*K u v)) = 2 * I (F 0) := by
    have row (v : ℝ) : I (fun u => u*K u v) = D (D (F 0)) v := by
      simp_rw [kx]
      exact one _ (sx v)
    simp_rw [row]
    exact two _ (regular 0).1
  have second : I (fun v => v * I (fun u => u^2*K u v)) = -(2 * I (F 0)) := by
    rw [fubini]
    have col (u : ℝ) : I (fun v => v*K u v) = D (D (fun s => F s 0)) u := by
      simp_rw [ky]
      exact one _ (sy u)
    simp_rw [col]
    rw [two _ (regular 0).2,show (fun s => F s 0) = (fun s => -F 0 s) from
      funext (fun s => odd s 0),neg]
    ring
  have expand (v : ℝ) : I (fun u => u*v*(v-u)*K u v) =
      1 * (v^2 * I (fun u => u*K u v)) + (-1) * (v * I (fun u => u^2*K u v)) := by
    rw [show (fun u => u*v*(v-u)*K u v) =
        (fun u => v^2 * (u*K u v) + (-v) * (u^2 * K u v)) from
          funext (fun u => by ring)]
    rw [linear (v^2) (-v) (fun u => u*K u v) (fun u => u^2*K u v)]
    ring
  unfold wavePair conePair
  simp_rw [expand]
  rw [linear 1 (-1) (fun v => v^2 * I (fun u => u*K u v))
    (fun v => v * I (fun u => u^2*K u v)),first,second]
  ring
