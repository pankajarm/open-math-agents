import OMAStatements.S_arxiv_1901_04855_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1901_04855_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855_c2.main := by
  intro d m _ L T
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro h y
      obtain ⟨x,hx⟩ := h (T.symm y)
      exact ⟨x, by simp [hx]⟩
    · intro h y
      obtain ⟨x,hx⟩ := h (T y)
      exact ⟨x,T.injective hx⟩
  · intro a
    constructor
    · rintro ⟨b,rfl⟩
      refine ⟨b.comp T.symm.toLinearMap,?_⟩
      apply LinearMap.ext
      intro x
      simp
    · rintro ⟨b,rfl⟩
      exact ⟨b.comp T.toLinearMap,rfl⟩
  · intro B hb hbox S A Gcls ν Λ base C hc ε hε
    obtain ⟨N₀,hN⟩ := base (B*C) (mul_pos hb hc) ε hε
    refine ⟨N₀,?_⟩
    intro N h F G ha hg v hv f hf
    have bv := hbox _ (mul_nonneg hc.le (Nat.cast_nonneg N)) v hv
    rw [← mul_assoc] at bv
    have e : ∀ k, form (T.toLinearMap.comp L) (S N) N F G v k =
        form L (S N) N F (G ∘ T) (T.symm v) k := by
      intro k
      unfold form
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      simp
    rw [e,e]
    exact hN N h F (G ∘ T) ha ⟨G,hg,rfl⟩ (T.symm v) bv f hf
