import OMAStatements.S_arxiv_2506_04270_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2506_04270_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_04270_c2.main := by
  intro k S sector V _ _ L vac pos lift
  have bound (a b : ℝ) (eq : sector a = sector b) : wt k b ≤ wt k a := by
    obtain ⟨x,nx,vx⟩ := vac a
    obtain ⟨e,he⟩ := lift a b eq
    have ne : e x ≠ 0 := by
      intro z
      exact nx (e.injective (z.trans (map_zero e).symm))
    have h := he x
    rw [vx,zero_add,map_smul] at h
    have spec : L b (e x) = (wt k a - wt k b) • e x := by
      rw [sub_smul,h,add_sub_cancel_right]
    exact sub_nonneg.mp (pos b (e x) _ ne spec)
  have sep (a b : ℝ) (eq : sector a = sector b) : a = b ∨ a = -b := by
    have h := le_antisymm (bound b a eq.symm) (bound a b eq)
    unfold wt at h
    have t : (a-b)*(a+b) = 0 := by nlinarith
    rcases mul_eq_zero.mp t with t|t
    · exact Or.inl (sub_eq_zero.mp t)
    · exact Or.inr (by linarith)
  refine ⟨sep, ?_⟩
  intro a b h
  apply Subtype.ext
  rcases sep _ _ h with e|e
  · exact e
  · linarith [a.property,b.property]
