import OMAStatements.S_arxiv_1812_08384_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Abel

open OMA.S_arxiv_1812_08384_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_08384_c2.main := by
  intro J F X Y f ax mx ay my br A B U hA hB T
  constructor
  · constructor
    · intro law i j y
      have h := congrArg Prod.fst (law i j (0,y))
      simpa [T, block] using h
    · intro coc i j z
      apply Prod.ext
      · simp only [T, block, Prod.fst_sub, hA, coc, map_add]
        abel
      · exact hB i j z.2
  · intro g l v D hv nz hu ss
    constructor
    · apply Prod.ext <;> simp [T, block, hv]
    · rintro ⟨S, sec, eq⟩
      have e := congrArg Prod.fst (eq g v)
      rw [hv, map_smul] at e
      change A g (S v).1 + U g (S v).2 = l • (S v).1 at e
      rw [sec] at e
      have he : D (S v).1 = -(U g v) := by
        unfold D
        rw [← e]
        abel
      have kill : D (D (S v).1) = 0 := by
        rw [he]
        unfold D at hu ⊢
        rw [map_neg, smul_neg, neg_sub_neg, ← neg_sub, hu, neg_zero]
      exact nz (neg_eq_zero.mp (he.symm.trans (ss _ kill)))
