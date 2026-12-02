import OMAStatements.S_mo_107876
import Mathlib

namespace OMA.W273

/-- The circle group with the discrete topology. -/
def D : Type := Circle

noncomputable instance : CommGroup D := inferInstanceAs (CommGroup Circle)
instance : TopologicalSpace D := ⊥
instance : DiscreteTopology D := ⟨rfl⟩

def toC (g : D) : Circle := g
noncomputable instance : MulAction D Circle := inferInstanceAs (MulAction Circle Circle)

lemma not_countable_circle : ¬ Countable Circle := by
  intro h
  have hs : Set.Icc (-1 : ℝ) 1 ⊆ Set.range (fun z : Circle => (z : ℂ).re) := by
    intro t ht
    refine ⟨Circle.exp (Real.arccos t), ?_⟩
    simp only [Circle.coe_exp]
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_arccos ht.1 ht.2]
  have hc : (Set.Icc (-1 : ℝ) 1).Countable := (Set.countable_range _).mono hs
  have h0 := hc.measure_zero MeasureTheory.volume
  rw [Real.volume_Icc] at h0
  norm_num at h0

lemma not_sigma : ¬ SigmaCompactSpace D := by
  intro h
  apply not_countable_circle
  have : (Set.univ : Set D).Countable := by
    rw [← iUnion_compactCovering]
    exact Set.countable_iUnion fun n => (isCompact_compactCovering D n).finite_of_discrete.countable
  exact Set.countable_univ_iff.mp this

end OMA.W273

open OMA.W273 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := by
  intro h
  apply not_sigma
  refine h D Circle inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance ⟨1⟩ inferInstance ?_ ?_ ?_
  · refine ⟨?_⟩
    have h1 : Continuous (fun p : Circle × Circle => p.1 * p.2) := continuous_mul
    have h2 : Continuous (fun p : D × Circle => (toC p.1, p.2)) :=
      Continuous.prodMk ((continuous_of_discreteTopology (f := toC)).comp continuous_fst)
        continuous_snd
    exact h1.comp h2
  · refine ⟨fun {g g'} hg => ?_⟩
    have := hg 1
    exact (mul_left_inj (1 : Circle)).mp this
  · intro x y hxy
    refine ⟨dist x y, dist_pos.mpr hxy, fun g => le_of_eq ?_⟩
    change dist x y = dist (toC g * x) (toC g * y)
    change dist x y = dist (toC g * x) (toC g * y)
    have e : ∀ a b : Circle, dist a b = ‖(a : ℂ) - b‖ := fun a b => by
      rw [← Complex.dist_eq]; rfl
    rw [e, e, Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

