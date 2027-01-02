import OMAStatements.S_mo_334609_c2
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

open OMA.S_mo_334609_c2 MeasureTheory

private lemma square (f g : ℝ → ℝ → ℝ) (b : ℝ)
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry)
    (hf : ∀ x, (∫ y in (0:ℝ)..1, f x y) = 0)
    (hg : ∀ y, (∫ x in (0:ℝ)..1, g x y) = 0)
    (h : ∀ x y, b = f x y - g x y) : b = 0 := by
  have e : (∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, g x y) = 0 := by
    rw [intervalIntegral_intervalIntegral_swap]
    · simp [hg]
    · exact (cg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have p (x : ℝ) : (∫ y in (0:ℝ)..1, g x y) = -b := by
    have r : g x = fun y => f x y - b := funext fun y => by linarith [h x y]
    have q : Continuous (f x) := cf.comp (continuous_const.prodMk continuous_id)
    rw [r,intervalIntegral.integral_sub (q.intervalIntegrable _ _) intervalIntegrable_const,hf]
    simp
  simpa [p] using e

theorem OMA.solution : type_of% @OMA.S_mo_334609_c2.main := by
  intro E F _ _ _ _ _ _ Λ B A span skew anti T
  let Y := LinearMap.inr ℝ E F
  let X := LinearMap.fst ℝ E F
  let H := (LinearMap.inl ℝ E F).comp X
  let Q := Y.comp (LinearMap.snd ℝ E F)
  constructor
  · rintro ⟨α,D,_,per,cont,d,eq⟩
    have vanish (x : E × F) (l : F) (hl : l ∈ Λ) (v : E × F) :
        (∫ t in (0:ℝ)..1, D (x+t • Y l) (Y l) v) = 0 := by
      have c : Continuous fun t : ℝ => D (x + t • Y l) (Y l) v :=
        (cont (Y l) v).comp (continuous_const.add (continuous_id.smul continuous_const))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d x (Y l) v t)
        (c.intervalIntegrable _ _)]
      simp only [one_smul,zero_smul,add_zero]
      change α (x + (0,l)) v - α x v = 0
      rw [per _ _ hl,sub_self]
    have h : T = B.compl₁₂ Y Y := by
      apply LinearMap.ext_on span
      intro u hu
      apply LinearMap.ext_on span
      intro v hv
      let p := Y u
      let q := Y v
      let f := fun x y : ℝ => D (x • p + y • q) q p
      let g := fun x y : ℝ => D (x • p + y • q) p q
      have c : Continuous fun z : ℝ × ℝ => z.1 • p + z.2 • q := by fun_prop
      have z : B q p - T v u = 0 := by
        apply square f g
        · exact (cont q p).comp c
        · exact (cont p q).comp c
        · exact fun x => vanish (x • p) v hv p
        · intro y
          simpa only [g,add_comm (y • q)] using vanish (y • q) u hu q
        · intro x y
          have t := eq (x • p + y • q) q p
          change B q p = A 0 0 + T v u + (f x y - g x y) at t
          rw [map_zero,zero_add] at t
          exact sub_eq_iff_eq_add'.mpr t
      have t := eq 0 p q
      have r := eq 0 q p
      change B p q = A 0 0 + T u v + (D 0 p q - D 0 q p) at t
      change B q p = A 0 0 + T v u + (D 0 q p - D 0 p q) at r
      have a0 : A 0 0 = 0 := by simp
      change T u v = B p q
      linarith
    rw [h]
    exact fun _ _ => rfl
  · intro ht
    let P : Form (E × F) := (1/2:ℝ) • (B.compl₁₂ H H - A.compl₁₂ X X) + B.compl₁₂ H Q
    have e (x v : E × F) : P x v =
        1/2 * (B (x.1,0) (v.1,0) - A x.1 v.1) + B (x.1,0) (0,v.2) := rfl
    refine ⟨fun x => P x, fun _ u v => P u v,?_,?_,fun _ _ => continuous_const,?_,?_⟩
    · intro v
      exact (P.flip v).toContinuousLinearMap.contDiff
    · intro x l _
      apply LinearMap.ext
      intro v
      rw [e,e,Prod.fst_add,add_zero]
    · intro x u v t
      simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,one_mul]
        using (((hasDerivAt_id' t).mul_const (P u v)).const_add (P x v))
    · intro _ u v
      simp only [e,ht]
      have decomp (x : E × F) : (x.1,0) + (0,x.2) = x := by simp
      have exp : B u v = B (u.1,0) (v.1,0) + B (u.1,0) (0,v.2) +
          (B (0,u.2) (v.1,0) + B (0,u.2) (0,v.2)) := by
        rw [← map_add,← map_add,decomp,← LinearMap.add_apply,← map_add,decomp]
      linarith [skew (u.1,0) (v.1,0),skew (0,u.2) (v.1,0),anti u.1 v.1]
