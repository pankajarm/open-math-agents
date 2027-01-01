import OMAStatements.S_mo_507226_c2
import Mathlib.Algebra.Group.Equiv.Basic

open OMA.S_mo_507226_c2

theorem OMA.solution : type_of% @OMA.S_mo_507226_c2.main := by
  intro E groups d next criterion
  have vanishes (n : ℕ) (iso : ∀ g, Nonempty (E n g ≃+ E 0 g)) :
      ∀ g x, d n g x = 0 := by
    intro g x
    obtain ⟨a⟩ := iso g
    obtain ⟨b⟩ := iso (dest n g)
    obtain ⟨m, killed, torsionFree⟩ := criterion n g
    have hx : m • x = 0 := by
      apply a.injective
      rw [map_nsmul, killed, map_zero]
    have hy : m • b (d n g x) = 0 := by
      rw [← map_nsmul, ← map_nsmul, hx, map_zero, map_zero]
    apply b.injective
    rw [map_zero]
    exact torsionFree _ hy
  intro n
  induction n with
  | zero =>
    have idIso (g : Gr) : Nonempty (E 0 g ≃+ E 0 g) := ⟨AddEquiv.refl _⟩
    exact ⟨idIso, vanishes 0 idIso⟩
  | succ n ih =>
    have iso (g : Gr) : Nonempty (E (n+1) g ≃+ E 0 g) := by
      obtain ⟨a⟩ := next n ih.2 g
      obtain ⟨b⟩ := ih.1 g
      exact ⟨a.trans b⟩
    exact ⟨iso, vanishes (n+1) iso⟩
