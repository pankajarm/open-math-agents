import OMAStatements.S_arxiv_1804_00679_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_arxiv_1804_00679_c2

private theorem factor {R : Type} [CommRing R] (n : ℕ) (e c t : R) :
    wall n e c t t = proj t (n+1) * quotient e c t := by
  have correction : t * proj t (n+3) + t^2 * proj t n * (1+t) =
      proj t (n+1) * (t+t^2+t^3) := by
    simp only [proj]
    ring
  unfold wall quotient
  linear_combination -correction

private theorem reciprocal {R : Type} [CommRing R] (e c t u : R) (h : t*u = 1) :
    t^4 * quotient e c u = quotient e c t := by
  have eq : t^4 * quotient e c u =
      t^4+(e-2)*t^3*(t*u)+(c-2*e+7)*t^2*(t*u)^2+
        (e-2)*t*(t*u)^3+(t*u)^4 := by unfold quotient; ring
  rw [eq,h]
  unfold quotient
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_00679_c2.main := by
  constructor
  · intro R _ n e c t
    refine ⟨factor n e c t,reciprocal e c t,?_⟩
    intro z
    rw [← factor,← sub_eq_zero]
    have diff : wall n e c t z - wall n e c t t = (t-z)*proj t (n+3) := by
      unfold wall
      ring
    rw [diff]
  · intro n e c
    have h : ∀ i : ℕ, proj (1:ℤ) i = i := by
      intro i
      induction i with
      | zero => simp [proj]
      | succ i ih => simp [proj,ih,add_comm]
    have eq : wall n e c 1 1 = (n+1 : ℤ)*(c+5) := by
      rw [factor,h,Nat.cast_add,Nat.cast_one]
      unfold quotient
      ring
    exact ⟨eq,⟨(-1)^n*(c+5),by rw [eq]; ring⟩⟩
