import OMAStatements.S_mo_337656_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_337656_c2

theorem OMA.solution : type_of% @OMA.S_mo_337656_c2.main := by
  intro a b ha hb circ root hroot L
  have anti (x y : V) : Q a b (-x) (-y) = Q a b x y := by
    rcases x with ⟨_,_,_⟩
    rcases y with ⟨_,_,_⟩
    simp [Q]
  have det : Q a b Y Y * Q a b X X - Q a b X Y ^ 2 = 4 := by
    apply Complex.ext <;> simp [X,Y,Q,pow_two] <;> nlinarith
  have neg : Q a b X (-Y) = -Q a b X Y := by simp [X,Y,Q]; ring
  have pos : L X Y = (1+b)/a := by
    dsimp only [L,F]
    rw [det,hroot]
    simp [X,Y,Q,Complex.div_re,Complex.normSq_apply]
    field_simp
    ring
  have rev : L X (-Y) = (1-b)/a := by
    dsimp only [L,F]
    rw [anti,neg,neg_sq,det,hroot]
    simp [X,Y,Q,Complex.div_re,Complex.normSq_apply]
    field_simp
    ring
  refine ⟨?_,?_,pos,rev,?_,?_,?_⟩
  · rintro ⟨x,y,z⟩ h
    have n : 0 < x^2+z^2 ∨ 0 < y^2 := by
      by_contra! m
      have hx : x = 0 := by nlinarith [m.1,sq_nonneg z]
      have hz : z = 0 := by nlinarith [m.1,sq_nonneg x]
      have hy : y = 0 := by nlinarith [m.2]
      exact h (by rw [hx,hy,hz]; rfl)
    simp [Q]
    rcases n with n|n
    · nlinarith [mul_pos ha n, sq_nonneg y]
    · nlinarith [mul_nonneg ha.le (sq_nonneg x),mul_nonneg ha.le (sq_nonneg z)]
  · intro x y
    simp only [L,F,anti]
  · rw [pos,rev]
    field_simp
    nlinarith
  · rw [pos,rev]
    exact div_lt_div_of_pos_right (by linarith) ha
  · intro R h
    rw [h Y, pos, rev]
    have diff : (1+b)/a - (1-b)/a = 2*(b/a) := by ring
    rcases le_total (b/a) ((1+b)/a-R Y) with l|l
    · exact Or.inl (l.trans (le_abs_self _))
    exact Or.inr (le_trans (by linarith) (neg_le_abs _))
