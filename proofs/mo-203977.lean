import OMAStatements.S_mo_203977
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.cmpCongrX203 {X E : Type} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f f' : X → X} (hf : MeasurePreserving f μ μ)
    (hf' : MeasurePreserving f' μ μ) (h : f = f') (g : Lp E 2 μ) :
    Lp.compMeasurePreserving f hf g = Lp.compMeasurePreserving f' hf' g := by
  subst h
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_203977.main := by
  intro Γ X E _ _ _ _ μ hmp
  refine ⟨fun g => Lp.compMeasurePreserving (g⁻¹ • · : X → X) (hmp g⁻¹), ?_, ?_, ?_, ?_, ?_⟩
  · intro g f
    exact Lp.coeFn_compMeasurePreserving f (hmp g⁻¹)
  · intro g f
    exact Lp.norm_compMeasurePreserving f (hmp g⁻¹)
  · intro g
    exact AddMonoidHomClass.isometry_of_norm _ (fun f => Lp.norm_compMeasurePreserving f (hmp g⁻¹))
  · intro f
    show Lp.compMeasurePreserving _ (hmp 1⁻¹) f = f
    rw [OMA.cmpCongrX203 (hmp 1⁻¹) (MeasurePreserving.id μ) (by funext x; simp) f]
    exact Lp.compMeasurePreserving_id_apply f
  · intro g h f
    show Lp.compMeasurePreserving _ (hmp (g * h)⁻¹) f =
      Lp.compMeasurePreserving _ (hmp g⁻¹) (Lp.compMeasurePreserving _ (hmp h⁻¹) f)
    rw [OMA.cmpCongrX203 (hmp (g * h)⁻¹) ((hmp h⁻¹).comp (hmp g⁻¹))
      (by funext x; simp [mul_inv_rev, mul_smul]) f]
    exact Lp.compMeasurePreserving_comp_apply f (hmp h⁻¹) (hmp g⁻¹)
