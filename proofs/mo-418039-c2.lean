import OMAStatements.S_mo_418039_c2
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory OMA.S_mo_418039_c2
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_418039_c2.main := by
  intro X Ω _ _ μ P pts T S _ hT action law
  have pre (A : Set X) : S ⁻¹' vacant pts A = vacant pts (T ⁻¹' A) := by
    ext ω
    change Disjoint (pts (S ω)) A ↔ Disjoint (pts ω) (T ⁻¹' A)
    rw [action, Set.disjoint_image_left]
  have inj : Function.Injective prob := by
    intro a b eq
    by_cases ha : a = ∞
    · by_cases hb : b = ∞
      · exact ha.trans hb.symm
      · simp [prob, ha, hb, ne_of_lt (Real.exp_pos _)] at eq
    by_cases hb : b = ∞
    · simp [prob, ha, hb, ne_of_lt (Real.exp_pos _)] at eq
    rw [prob, prob, if_neg ha, if_neg hb, Real.exp_eq_exp, neg_inj] at eq
    exact (ENNReal.toReal_eq_toReal_iff' ha hb).mp eq
  constructor
  · constructor
    · intro h A hA
      have eq := h A hA
      rw [pre, (law _ (hA.preimage hT)).2, (law A hA).2] at eq
      exact inj eq
    · intro h A hA
      rw [pre, (law _ (hA.preimage hT)).2, (law A hA).2, h A hA]
  · intro erg
    have obstruction (A : Set X) (hA : MeasurableSet A) (fix : T ⁻¹' A = A) :
        μ A = 0 ∨ μ A = ∞ := by
      obtain ⟨meas, eq⟩ := law A hA
      rcases erg _ meas (by rw [pre, fix]) with hz | ho
      · right
        apply inj
        rw [← eq, hz]
        simp [prob]
      · left
        apply inj
        rw [← eq, ho]
        simp [prob]
    exact ⟨obstruction, obstruction _ MeasurableSet.univ (Set.preimage_univ)⟩
