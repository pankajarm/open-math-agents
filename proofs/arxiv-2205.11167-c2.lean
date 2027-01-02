import OMAStatements.S_arxiv_2205_11167_c2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2205_11167_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167_c2.main := by
  intro K _ n
  have first : ∀ a b c : K, cusp n a b c ↔ a = (n-3)*b ∧ c = (5-2*n)*b := by
    intro a b c
    constructor
    · rintro ⟨u,v⟩
      constructor
      · linear_combination u - v
      · linear_combination 2*v - u
    · rintro ⟨rfl,rfl⟩
      constructor <;> ring
  refine ⟨first, ?_, ?_⟩
  · intro a b c h
    obtain ⟨rfl,rfl⟩ := (first _ _ _).mp h
    rw [show (n-3)*b + b - 2*((5-2*n)*b) = (5*n-12)*b by ring]
  intro x y z h
  constructor
  · rintro ⟨hx,hy,hz,hs⟩
    have ex : x = 4*(x-y) := by linear_combination hy - hx
    have ey : y = 3*(x-y) := by linear_combination hy - hx
    have eh : h = 12*(x-y) := by linear_combination 3*hy - 4*hx
    have ez : z = 5*(x-y) := by linear_combination hs - ex - ey + eh
    exact ⟨x-y, by linear_combination hz - n*ez + eh, ex, ey, ez, eh⟩
  · rintro ⟨b,hb,rfl,rfl,rfl,rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · linear_combination hb
    · ring
