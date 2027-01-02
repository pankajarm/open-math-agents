import OMAStatements.S_arxiv_2007_00606_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_arxiv_2007_00606_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_00606_c2.main := by
  intro ε hε
  have pos (x y) : 0 < g ε x y := by
    unfold g
    nlinarith [sq_nonneg x, sq_nonneg y, mul_pos hε hε]
  constructor
  · intro x y
    let c := g ε x y
    have hc : 0 < c := pos x y
    have nz := hc.ne'
    refine ⟨2*x*y/c^2,(-c+2*y^2)/c^2,(c-2*x^2)/c^2,-2*x*y/c^2,
      x/c^2,y/c^2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine ⟨-y,0,c,2*x,hc,?_,?_⟩
      · intro t; unfold u c g; ring
      · field_simp; ring
    · refine ⟨-y,-1,c,2*y,hc,?_,?_⟩
      · intro t; unfold u c g; ring
      · field_simp; ring
    · refine ⟨x,1,c,2*x,hc,?_,?_⟩
      · intro t; unfold v c g; ring
      · field_simp
    · refine ⟨x,0,c,2*y,hc,?_,?_⟩
      · intro t; unfold v c g; ring
      · field_simp; ring
    · refine ⟨-1/2,0,c,2*x,hc,?_,?_⟩
      · intro t; unfold p c g; ring
      · field_simp; ring
    · refine ⟨-1/2,0,c,2*y,hc,?_,?_⟩
      · intro t; unfold p c g; ring
      · field_simp; ring
    · ring
    · unfold u v
      change -y/c * _ + x/c * _ + _ = 0
      field_simp
      ring
    · unfold u v
      change -y/c * _ + x/c * _ + _ = 0
      field_simp
      ring
    · change _ = 2*ε^2/c^2
      field_simp
      unfold c g
      ring
  · intro x y r hr circle
    have hg := pos x y
    have e : 1 - (x*v ε x y - y*u ε x y) = ε^2 / g ε x y := by
      unfold u v
      field_simp
      unfold g
      ring
    rw [e]
    refine ⟨div_nonneg (sq_nonneg ε) hg.le,?_⟩
    apply div_le_div_of_nonneg_left (sq_nonneg ε) (pow_pos hr 2)
    unfold g
    rw [circle]
    exact le_add_of_nonneg_right (sq_nonneg ε)
