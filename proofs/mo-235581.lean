import OMAStatements.S_mo_235581
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w3B

open OMA.S_mo_235581

noncomputable def toS (p : GrPlus22) : S2 × S2 :=
  (⟨(p.1 0 + p.1 5, p.1 1 - p.1 4, p.1 2 + p.1 3), by
      obtain ⟨h1, h2⟩ := p.2
      simp only
      linear_combination h2 + 2 * h1⟩,
   ⟨(p.1 0 - p.1 5, p.1 1 + p.1 4, p.1 2 - p.1 3), by
      obtain ⟨h1, h2⟩ := p.2
      simp only
      linear_combination h2 - 2 * h1⟩)

noncomputable def ofS (q : S2 × S2) : GrPlus22 :=
  ⟨![(q.1.1.1 + q.2.1.1) / 2, (q.1.1.2.1 + q.2.1.2.1) / 2, (q.1.1.2.2 + q.2.1.2.2) / 2,
     (q.1.1.2.2 - q.2.1.2.2) / 2, (q.2.1.2.1 - q.1.1.2.1) / 2, (q.1.1.1 - q.2.1.1) / 2], by
    have h1 := q.1.2
    have h2 := q.2.2
    refine ⟨?_, ?_⟩
    · simp only [Matrix.cons_val]
      linear_combination (h1 - h2) / 4
    · simp only [Matrix.cons_val]
      linear_combination (h1 + h2) / 2⟩

noncomputable def eqv : GrPlus22 ≃ S2 × S2 where
  toFun := toS
  invFun := ofS
  left_inv := by
    intro p
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [toS, ofS]
  right_inv := by
    intro q
    obtain ⟨⟨⟨a, b, c⟩, ha⟩, ⟨⟨d, e, f⟩, hd⟩⟩ := q
    refine Prod.ext ?_ ?_
    · apply Subtype.ext
      simp [toS, ofS]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · apply Subtype.ext
      simp [toS, ofS]
      refine ⟨?_, ?_, ?_⟩ <;> ring

end OMA.X200w3B

theorem OMA.solution : type_of% @OMA.S_mo_235581.main := by
  refine ⟨?_, ⟨OMA.X200w3B.eqv⟩⟩
  intro u v hu hv huv
  simp only [OMA.S_mo_235581.wedge, Matrix.cons_val]
  constructor
  · ring
  · linear_combination v 0 ^ 2 * hu + v 1 ^ 2 * hu + v 2 ^ 2 * hu + v 3 ^ 2 * hu + hv - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) * huv
