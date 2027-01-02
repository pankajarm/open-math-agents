import OMAStatements.S_arxiv_2006_01257_c2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Prod

open OMA.S_arxiv_2006_01257_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_01257_c2.main := by
  intro k
  refine ⟨by unfold radicand; omega, ?_, ?_⟩
  · intro j hj
    unfold radicand at hj
    by_cases hk : k = 0
    · subst k
      rcases le_or_gt j 2 with h|h
      · nlinarith
      · have : 3 ≤ j := by omega
        nlinarith
    · rcases le_or_gt j (1 + 11*k) with h|h
      · nlinarith
      · have : 2 + 11*k ≤ j := by omega
        have : 1 ≤ k := by omega
        nlinarith
  · refine ⟨⟨-4-11*k, -1, 11+33*k, 3⟩, ?_, ?_, rfl, ?_⟩
    · refine ⟨⟨1 + 3*(k : ℤ), ?_⟩, Or.inr ?_⟩ <;> dsimp <;> ring
    · refine ⟨-7-11*k, 1, 2*(11+33*k), by decide, ?_, ?_, ?_, ?_⟩
      · omega
      · intro he
        have hs := congrArg Prod.snd he
        dsimp at hs
        omega
      · dsimp [radicand]
        ring
      · dsimp
        ring
    · rintro ⟨x,y,z⟩
      simp only [boundary, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hx⟩
        subst x
        refine ⟨(y, z + 2*y), ?_, ?_⟩
        · simp [triangle, tau3]
        · rintro ⟨t,n⟩ hn
          simp [triangle, tau3] at hn
          exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      · rintro ⟨⟨t,n⟩, hn, _⟩
        simp [triangle, tau3] at hn
        exact ⟨by omega, hn.1⟩
