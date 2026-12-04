import OMAStatements.S_arxiv_2303_15045
import Mathlib

theorem OMA.W286.allMem {A : Type*} (X : Set (OMA.S_arxiv_2303_15045.Formula A))
    (ha : ∀ a, OMA.S_arxiv_2303_15045.Formula.atom a ∈ X)
    (hn : ∀ φ ∈ X, OMA.S_arxiv_2303_15045.Formula.neg φ ∈ X)
    (hc : ∀ φ ∈ X, ∀ ψ ∈ X, OMA.S_arxiv_2303_15045.Formula.conj φ ψ ∈ X)
    (he : ∀ m φ, φ ∈ X → OMA.S_arxiv_2303_15045.Formula.ex m φ ∈ X) :
    ∀ φ, φ ∈ X := by
  intro φ
  induction φ with
  | atom a => exact ha a
  | neg φ ih => exact hn φ ih
  | conj φ ψ ih1 ih2 => exact hc φ ih1 ψ ih2
  | ex m φ ih => exact he m φ ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_15045.main := by
  intro A X hsub ha hn hc he
  apply Set.Subset.antisymm hsub
  intro φ _
  exact OMA.W286.allMem X ha hn hc he φ
