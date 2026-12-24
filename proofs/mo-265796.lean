import OMAStatements.S_mo_265796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265796.main := by
  intro C t hinj hle hsur
  have hb : ∀ c, -4 ≤ t c ∧ t c ≤ 4 := by
    intro c
    have := hle c
    constructor <;> nlinarith
  have hs : ∀ i : Fin 9, ∃ c, t c = (i.val : ℤ) - 4 := by
    intro i
    apply hsur
    have := i.isLt
    have h1 : (0:ℤ) ≤ (i.val:ℤ) := by positivity
    have h2 : (i.val:ℤ) ≤ 8 := by omega
    nlinarith
  choose f hf using hs
  have hbij : Function.Bijective f := by
    constructor
    · intro i j h
      have h1 := hf i
      rw [h, hf j] at h1
      exact Fin.ext (by omega)
    · intro c
      have := hb c
      refine ⟨⟨(t c + 4).toNat, by omega⟩, hinj ?_⟩
      rw [hf]
      simp only
      omega
  exact ⟨(Equiv.ofBijective f hbij).symm⟩
