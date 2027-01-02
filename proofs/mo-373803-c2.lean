import OMAStatements.S_mo_373803_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_373803_c2

theorem OMA.solution : type_of% @OMA.S_mo_373803_c2.main := by
  have sq (x : Mat ℝ) (a : Bool) : mul (mul x (j a)) (j a) = x := by
    cases a <;> simp [mul,j]
  have neg (x : Mat ℝ) : det (mul x (j true)) = -det x := by
    simp [det,mul,j]
    ring
  have id (x : Mat ℝ) : mul x (j false) = x := by simp [j,mul]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x r hr
    rw [show det (scale r x) = r^2 * det x by unfold det scale; dsimp; ring]
    constructor
    · intro h
      by_contra! g
      exact h.not_ge (mul_nonneg (sq_nonneg r) g)
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr)
  · intro x y
    simp only [mul,det]
    ring
  · intro a b
    cases a <;> cases b <;> norm_num [mul,j,det]
  · intro x hx
    rcases lt_or_gt_of_ne hx with h|h
    · refine ⟨(true,mul x (j true)),⟨?_,(sq x true).symm⟩,?_⟩
      · exact (neg x).symm ▸ neg_pos.mpr h
      rintro ⟨b,y⟩ ⟨hy,eq⟩
      change x = mul y (j b) at eq
      subst x
      cases b
      · rw [id] at h
        exact (lt_asymm h hy).elim
      rw [sq]
    refine ⟨(false,x),⟨h,(id x).symm⟩,?_⟩
    rintro ⟨b,y⟩ ⟨hy,eq⟩
    change x = mul y (j b) at eq
    subst x
    cases b
    · rw [id]
    rw [neg] at h
    exact (lt_asymm (neg_pos.mp h) hy).elim
  · intro a b c
    simp [j,mul,sl]
  · rintro ⟨r,e⟩
    simp [j,scale,det] at e
    nlinarith [sq_nonneg r]
  exact ⟨Complex.I,by simp [j,scale,det,Complex.I_mul_I]⟩
