import OMAStatements.S_mo_374196_c2
import Mathlib.Analysis.SpecialFunctions.Complex.Log

open OMA.S_mo_374196_c2

namespace Entanglement

private lemma deform (p : Curves) (hp : p ∈ disjointPairs) :
    JoinedIn disjointPairs normal p := by
  let a := p.1 0
  let d := p.2 0 - a
  have hd : d ≠ 0 := sub_ne_zero.mpr (hp 0 0).symm
  let c (t : unitInterval) := Complex.exp ((t.val : ℂ) * Complex.log d) / d
  have hc (t) : c t ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) hd
  have c1 : c 1 = 1 := by simp [c,Complex.exp_log hd,hd]
  have c0 : c 0 * d = 1 := by simp [c,hd]
  let deformCurve (f : Curve) : C(unitInterval, Curve) :=
    ContinuousMap.curry (⟨fun z : unitInterval × unitInterval =>
      (z.1.val : ℂ) * a + c z.1 * (f (z.1 * z.2) - a), by
        have ht : Continuous (fun z : unitInterval × unitInterval => z.1 * z.2) :=
          Continuous.subtype_mk (continuous_fst.subtype_val.mul continuous_snd.subtype_val) _
        have hu : Continuous (fun t : unitInterval => (t.val : ℂ)) :=
          Complex.continuous_ofReal.comp continuous_subtype_val
        have hv : Continuous c :=
          (Complex.continuous_exp.comp (hu.mul continuous_const)).div_const d
        exact ((hu.comp continuous_fst).mul continuous_const).add
          ((hv.comp continuous_fst).mul ((f.continuous.comp ht).sub continuous_const))⟩)
  have ends (f : Curve) : deformCurve f 1 = f := by
    apply ContinuousMap.ext; intro s
    change ((1 : unitInterval).val : ℂ) * a + c 1 * (f (1 * s) - a) = f s
    simp [c1]
  let γ : Path normal p := {
    toFun := fun t => (deformCurve p.1 t, deformCurve p.2 t)
    continuous_toFun := (deformCurve p.1).continuous.prodMk (deformCurve p.2).continuous
    source' := by
      apply Prod.ext
      · apply ContinuousMap.ext; intro s
        change ((0 : unitInterval).val : ℂ) * a + c 0 * (p.1 (0 * s) - a) = 0
        simp [a]
      · apply ContinuousMap.ext; intro s
        change ((0 : unitInterval).val : ℂ) * a + c 0 * (p.2 (0 * s) - a) = 1
        simpa [d] using c0
    target' := Prod.ext (ends p.1) (ends p.2) }
  refine ⟨γ,fun t s r h => hp (t*s) (t*r) ?_⟩
  change (t.val : ℂ) * a + c t * (p.1 (t*s) - a) =
    (t.val : ℂ) * a + c t * (p.2 (t*r) - a) at h
  simpa using congrArg (fun x => x + a) (mul_left_cancel₀ (hc t) (add_left_cancel h))

end Entanglement

open Entanglement

theorem OMA.solution : type_of% @OMA.S_mo_374196_c2.main := by
  have hm : normal ∈ disjointPairs := fun _ _ => zero_ne_one
  have sub : disjointPairs ⊆ E := fun _ h t =>
    ⟨h 0 t, h 1 t, (h t 0).symm, (h t 1).symm⟩
  refine ⟨hm,⟨normal,hm,fun _ h => deform _ h⟩,deform,fun p => ⟨?_,?_⟩⟩
  · intro h
    exact ⟨normal,hm,h⟩
  · rintro ⟨q,hq,hpq⟩
    exact hpq.trans ((deform q hq).mono sub).symm
