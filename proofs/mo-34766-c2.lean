import OMAStatements.S_mo_34766_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_34766_c2 unitInterval

namespace CylinderRotation

noncomputable section

private def slide (u : I) (t : ℝ) (z : Cyl) : Cyl :=
  (z.1 + angle (t * (1 - (u:ℝ)) * z.2), u * z.2)

private lemma angle_cont : Continuous angle := AddCircle.continuous_mk' (1:ℝ)

private lemma angle_zero : angle 0 = 0 := rfl

private lemma angle_add (s t : ℝ) : angle (s+t) = angle s + angle t := rfl

private lemma slide_glue (u : I) (t : ℝ) (z : Cyl) :
    twist (slide u (t+1) z) = slide u t (twist z) := by
  simp only [twist, slide, Set.Icc.coe_mul]
  rw [add_assoc, add_assoc, ← angle_add, ← angle_add]
  congr 3
  ring

end

end CylinderRotation

open CylinderRotation

theorem OMA.solution : type_of% @OMA.S_mo_34766_c2.main := by
  have ha := angle_cont
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold twist
    fun_prop
  · refine Function.bijective_iff_has_inverse.mpr ⟨fun z => (z.1 - angle z.2,z.2), ?_, ?_⟩
    · intro z
      simp [twist]
    · intro z
      simp [twist]
  · intro s
    have h : angle 1 = 0 := AddCircle.coe_period (1:ℝ)
    simp [twist, angle_zero, h]
  intro P M _ _ f hf
  let g : ℝ × P × Cyl → M := fun x =>
    f (x.2.1, x.2.2.1 + angle (x.1 * x.2.2.2))
  refine ⟨g, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold g
    fun_prop
  · intro t p z
    simp only [g, twist, add_mul, one_mul, angle_add]
    rw [add_comm (angle _), add_assoc]
  · intro t p s
    simp [g, angle_zero]
  · intro t p s
    simp [g]
  rintro k ⟨hk,hgl,hbot⟩
  let H : I × ℝ × P × Cyl → M :=
    fun x => k (x.2.1, x.2.2.1, slide x.1 x.2.1 x.2.2.2)
  have hc : Continuous H := by
    unfold H slide
    apply hk.comp
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop)
      (Continuous.prodMk (by fun_prop) ?_))
    exact Continuous.subtype_mk (f := fun x : I × ℝ × P × Cyl =>
      (x.1:ℝ) * (x.2.2.2.2:ℝ)) (by fun_prop) (fun x => unitInterval.mul_mem x.1.2 x.2.2.2.2.2)
  refine ⟨H,hc,?_,?_,?_⟩
  · intro u
    refine ⟨hc.comp (continuous_const.prodMk continuous_id), ?_, ?_⟩
    · intro t p z
      simp only [H, hgl, slide_glue]
    · intro t p s
      simp [H, slide, angle_zero, hbot]
  · rintro ⟨t,p,s,r⟩
    simp [H, slide, g, hbot]
  · rintro ⟨t,p,s,r⟩
    simp [H, slide, angle_zero]
