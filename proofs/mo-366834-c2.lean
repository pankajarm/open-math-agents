import OMAStatements.S_mo_366834_c2
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_366834_c2

theorem OMA.solution : type_of% @OMA.S_mo_366834_c2.main := by
  intro A P _ _ C B e m hdeg chain prodRule leib i j x x' y y'
  rintro ⟨hx, dx⟩ _ ⟨hy, dy⟩ ⟨hy', dy'⟩ ⟨u, hu, du⟩ ⟨v, hv, dv⟩
  have ex := hdeg i x hx
  have ey := hdeg j y hy
  have ey' := hdeg j y' hy'
  have eu := hdeg _ u hu
  have ev := hdeg _ v hv
  constructor
  · refine ⟨prodRule _ _ _ ex _ ey, ?_⟩
    rw [leib i _ ex, chain, chain, dx, dy]
    simp
  · let a := m (e u) (e y')
    let b := m (e x) (e v)
    have ha : a ∈ C.deg (i+j-1) := by
      rw [show i+j-1 = i-1+j by omega]
      exact prodRule _ _ _ eu _ ey'
    have hb : b ∈ C.deg (i+j-1) := by
      rw [show i+j-1 = i+(j-1) by omega]
      exact prodRule _ _ _ ex _ ev
    have da : C.d a = m (e x') (e y') - m (e x) (e y') := by
      dsimp [a]
      rw [leib _ _ eu, chain, chain, du, dy']
      simp
    have db : C.d b = if i % 2 = 0 then
        m (e x) (e y') - m (e x) (e y) else -(m (e x) (e y') - m (e x) (e y)) := by
      dsimp [b]
      rw [leib _ _ ex, chain, chain, dx, dv]
      simp
    by_cases h : i % 2 = 0
    · refine ⟨a+b, (C.deg _).add_mem ha hb, ?_⟩
      rw [map_add, da, db, if_pos h]
      abel
    · refine ⟨a-b, (C.deg _).sub_mem ha hb, ?_⟩
      rw [map_sub, da, db, if_neg h]
      abel
