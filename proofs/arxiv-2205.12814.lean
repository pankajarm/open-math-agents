import OMAStatements.S_arxiv_2205_12814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_12814.main := by
  intro m n lam μ
  have rr : ∀ c : Fin m × Fin n, OMA.S_arxiv_2205_12814.rotate (OMA.S_arxiv_2205_12814.rotate c) = c := by
    intro c
    simp [OMA.S_arxiv_2205_12814.rotate]
  have mv : ∀ (a b : YoungDiagram) (c : Fin m × Fin n),
      c ∈ OMA.S_arxiv_2205_12814.poincareDual (OMA.S_arxiv_2205_12814.cells a) \ OMA.S_arxiv_2205_12814.cells b →
      OMA.S_arxiv_2205_12814.rotate c ∈ OMA.S_arxiv_2205_12814.poincareDual (OMA.S_arxiv_2205_12814.cells b) \ OMA.S_arxiv_2205_12814.cells a := by
    intro a b c hc
    refine ⟨?_, hc.1⟩
    show OMA.S_arxiv_2205_12814.rotate (OMA.S_arxiv_2205_12814.rotate c) ∉ OMA.S_arxiv_2205_12814.cells b
    rw [rr]
    exact hc.2
  refine ⟨{ toFun := fun x => ⟨OMA.S_arxiv_2205_12814.rotate (OrderDual.ofDual x).1, mv μ lam _ (OrderDual.ofDual x).2⟩
            invFun := fun y => OrderDual.toDual ⟨OMA.S_arxiv_2205_12814.rotate y.1, mv lam μ _ y.2⟩
            left_inv := ?_
            right_inv := ?_
            map_rel_iff' := ?_ }⟩
  · intro x
    apply OrderDual.ofDual.injective
    apply Subtype.ext
    exact rr _
  · intro y
    apply Subtype.ext
    exact rr _
  · intro x y
    show OMA.S_arxiv_2205_12814.rotate (OrderDual.ofDual x).1 ≤ OMA.S_arxiv_2205_12814.rotate (OrderDual.ofDual y).1 ↔ (OrderDual.ofDual y).1 ≤ (OrderDual.ofDual x).1
    simp [OMA.S_arxiv_2205_12814.rotate, Prod.le_def, Fin.rev_le_rev]
    exact Iff.rfl
