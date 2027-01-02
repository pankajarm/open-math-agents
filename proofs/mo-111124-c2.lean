import OMAStatements.S_mo_111124_c2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Rat.Encodable

open OMA.S_mo_111124_c2

theorem OMA.solution : type_of% @OMA.S_mo_111124_c2.main := by
  intro N hu ht hd
  constructor
  · exact fun h => ⟨Set.univ, MeasurableSet.univ, hu, h⟩
  rintro ⟨S, hS, hp, U, hn, hcov⟩
  let T := (⋃ q : ℚ, {y : ℝ | y - (q : ℝ) ∈ S})ᶜ
  have hm : MeasurableSet T := by
    apply MeasurableSet.compl
    apply MeasurableSet.iUnion
    intro q
    exact (continuous_id.sub continuous_const).measurable hS
  have hT : N T := by
    by_contra hnT
    obtain ⟨a,b,hab,h⟩ := hd S T hS hm hp hnT
    obtain ⟨q,h1,h2⟩ := exists_rat_btwn hab
    obtain ⟨x,hx,y,hy,e⟩ := h q ⟨h1,h2⟩
    apply hy
    apply Set.mem_iUnion.mpr
    refine ⟨q, ?_⟩
    change y - (q : ℝ) ∈ S
    rwa [← e, sub_sub_cancel]
  let code := fun i => (Encodable.decode i : Option (ℚ × ℕ)).getD (0,0)
  let cover := fun i => {y : ℝ | y - ((code i).1 : ℝ) ∈ U (code i).2}
  refine ⟨fun i => if i = 0 then T else cover (i-1), ?_, ?_⟩
  · intro i
    cases i with
    | zero => exact hT
    | succ i => exact ht _ (hn (code i).2) (code i).1
  · intro y _
    apply Set.mem_iUnion.mpr
    by_cases hy : y ∈ T
    · exact ⟨0, by simpa using hy⟩
    have hmem : y ∈ ⋃ q : ℚ, {y : ℝ | y - (q : ℝ) ∈ S} := not_not.mp hy
    obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcov hq)
    refine ⟨Encodable.encode (q,i) + 1, ?_⟩
    simpa [cover, code] using hi
