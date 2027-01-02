import OMAStatements.S_mo_245503_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_245503_c2

private noncomputable def d1 (a x y : ℝ) := (-16*a^2*x)/den a x y ^ 3

private noncomputable def d2 (a x y : ℝ) :=
  (-16*a^2*den a x y + 96*a^3*x^2)/den a x y ^ 4

private theorem positive {a : ℝ} (ha : 0 < a) (x y : ℝ) : 0 < den a x y := by
  unfold den
  positivity

private theorem dden (a x y : ℝ) : D x (fun z => den a z y) (2*a*x) := by
  have h := (D.const (x := x) 1).add ((D.const a).mul
    ((D.coord.pow 1).add (D.const (y^2))))
  convert h using 1 <;> try rfl
  norm_num
  ring

private theorem first {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    D x (fun z => g a z y) (d1 a x y) := by
  have hp := positive ha x y
  have h := (D.const (4*a)).div ((dden a x y).pow 1) (pow_ne_zero _ hp.ne')
  convert h using 1 <;> try rfl
  unfold d1
  push_cast
  field_simp
  ring

private theorem second {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    D x (fun z => d1 a z y) (d2 a x y) := by
  have hp := positive ha x y
  have h := ((D.const (-16*a^2)).mul D.coord).div ((dden a x y).pow 2) (pow_ne_zero _ hp.ne')
  convert h using 1 <;> try rfl
  unfold d2
  push_cast
  field_simp
  ring

private theorem metric {a : ℝ} (ha : 0 < a) : einstein a := by
  refine ⟨d1 a,fun x y => d1 a y x,d2 a,fun x y => d2 a y x,?_⟩
  intro x y
  have hp := positive ha x y
  refine ⟨by unfold g; positivity,first ha x y,?_,second ha x y,second ha y x,?_⟩
  · have eq : g a x = (fun z => g a z x) := by
      funext z
      simp [g,den,add_comm]
    rw [eq]
    exact first ha y x
  · simp only [g,d1,d2]
    rw [show den a y x = den a x y by simp [den,add_comm]]
    field_simp
    unfold den
    ring

theorem OMA.solution : type_of% @OMA.S_mo_245503_c2.main := by
  intro B scale hs b a
  have ha : 0 < a := hs b
  refine ⟨metric ha,metric (inv_pos.mpr ha),?_⟩
  intro x y r hr
  have eq : den a⁻¹ (x/r) (-y/r) = den a x y / (a*r) := by
    unfold den
    field_simp
    unfold r
    ring
  unfold g
  rw [eq]
  field_simp
