import OMAStatements.S_arxiv_2512_11514_c2
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2512_11514_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_11514_c2.main := by
  intro G C U K I X _ _ _ _ _ _ _ _ _ ρ η ord Δ u a logU logp τ v A test integral l J
    conj inv sep val zeta stable logeq functor coord adm action transport pos formula tr
  have unit : ∀ g : G, g • u = u := by
    intro g
    apply sep
    intro b
    obtain ⟨c,rfl⟩ := (ρ g).surjective b
    rw [← conj g c u,inv,val,val,zeta]
  have translate : ∀ g : G, g • (a • u) = a • u := by
    intro g
    rw [conj,stable,unit]
  have fixed : ∀ g, η g (logU (a • u)) = logU (a • u) := by
    intro g
    rw [logeq,translate]
  have value : ∀ g, η g J = J := by
    intro g
    have pointwise : (η g ∘ (logp ∘ pair τ v)) = (logp ∘ pair τ v) ∘ A g := by
      funext x
      simp only [Function.comp_apply,functor,coord]
    have ne : (l : K) ≠ 0 := by exact_mod_cast pos.ne'
    apply mul_left_cancel₀ ne
    calc
      (l : K) * η g J = η g ((l : K) * J) := by rw [map_mul,map_natCast]
      _ = η g (integral (logp ∘ pair τ v)) := by rw [formula]
      _ = integral (η g ∘ (logp ∘ pair τ v)) := action g _ adm
      _ = integral ((logp ∘ pair τ v) ∘ A g) := by rw [pointwise]
      _ = integral (logp ∘ pair τ v) := transport g _ adm
      _ = (l : K) * J := formula.symm
  refine ⟨translate,fixed,value,?_⟩
  have ne : (Fintype.card G : K) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply mul_left_cancel₀ ne
  simpa [value,fixed,nsmul_eq_mul] using tr
