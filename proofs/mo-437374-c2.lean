import OMAStatements.S_mo_437374_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_437374_c2

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem points (root : ∀ t : K, 0 < t → ∃ s : K, 0 < s ∧ s^2=t)
    (a b : K) : ∃ x y : K, 0 < x ∧
    x^2 = 3*y^2+a*y*6 ∧ x^2 = 3*6^2+b*y*6 := by
  obtain ⟨s,hs,he⟩ := root ((b-a)^2+36) (by nlinarith [sq_nonneg (b-a)])
  have hi : 0 < b-a+s := by
    apply lt_of_not_ge
    intro h
    have h₁ : 0 ≤ -(b-a+s) := by linarith
    have h₂ : 0 ≤ s-(b-a) := by linarith
    nlinarith [mul_nonneg h₁ h₂]
  have lo : b-a-s < 0 := by
    apply lt_of_not_ge
    intro h
    have h₂ : 0 ≤ s+(b-a) := by linarith
    nlinarith [mul_nonneg h h₂]
  have choice : ∃ y : K, 0 ≤ b*y ∧ 3*y^2+a*y*6 = 3*6^2+b*y*6 := by
    rcases le_total 0 b with hb|hb
    · exact ⟨b-a+s,mul_nonneg hb hi.le,by nlinarith⟩
    · exact ⟨b-a-s,mul_nonneg_of_nonpos_of_nonpos hb lo.le,by nlinarith⟩
  obtain ⟨y,hb,hy⟩ := choice
  obtain ⟨x,hx,heq⟩ := root (3*6^2+b*y*6) (by linarith)
  exact ⟨x,y,hx,heq.trans hy.symm,heq⟩

theorem OMA.solution : type_of% @OMA.S_mo_437374_c2.main := by
  intro K _ _ _ root A a b hA inj
  obtain ⟨x,y,hx,h₁,h₂⟩ := points root a b
  have same : cubic A (x,y,6) = cubic A (-x,y,6) := by
    funext j
    calc
      cubic A (x,y,6) j =
          cubic A (-x,y,6) j + 2*x*(A j 1*(3*y^2+a*y*6-x^2)+
            A j 6*(3*6^2+b*y*6-x^2)) := by
              simp only [cubic,hA j]
              ring
      _ = cubic A (-x,y,6) j := by rw [← h₁,← h₂]; ring
  have he : x = -x := congrArg Prod.fst (inj same)
  linarith
