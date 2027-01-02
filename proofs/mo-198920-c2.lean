import OMAStatements.S_mo_198920_c2
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith

open OMA.S_mo_198920_c2

open Metric

namespace BallContraction

lemma trivialMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) (F : unitInterval × X → Y) (hc : Continuous F)
    (h0 : ∀ y, F (0,y) = f y) (h1 : ∀ y, F (1,y) = f x)
    (hx : ∀ t, F (t,x) = f x) : FundamentalGroup.map f x = 1 := by
  apply MonoidHom.ext
  intro g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  change (FundamentalGroup.toPath g).map f = Path.Homotopic.Quotient.mk (Path.refl (f x))
  rw [← hγ, ← Path.Homotopic.Quotient.mk_map]
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{ toFun := fun p => F (p.1, γ p.2)
            continuous_toFun := hc.comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
            map_zero_left := fun t => h0 (γ t)
            map_one_left := fun t => h1 (γ t)
            prop' := ?_ }⟩
  intro t u hu
  change F (t, γ u) = f (γ u)
  rcases hu with rfl | h
  · rw [γ.source, hx]
  · rw [Set.mem_singleton_iff.mp h, γ.target, hx]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shrink (p q : ball (0 : E) 1) (t : unitInterval) : ball (0 : E) 1 :=
  ⟨(1-(t:ℝ)) • q.val + (t:ℝ) • p.val,
   convex_ball (0 : E) 1 q.property p.property (sub_nonneg.mpr t.property.2) t.property.1
      (sub_add_cancel _ _)⟩

lemma shrinkBound (p q : ball (0 : E) 1) (t : unitInterval) :
    dist p (shrink p q t) ≤ dist p q := by
  change dist p.val ((1-(t:ℝ)) • q.val + (t:ℝ) • p.val) ≤ dist p.val q.val
  have he : p.val - ((1-(t:ℝ)) • q.val + (t:ℝ) • p.val) =
      (1-(t:ℝ)) • (p.val-q.val) := by
    rw [smul_sub, sub_smul (1 : ℝ) _ p.val, one_smul]
    abel
  rw [dist_eq_norm, dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr t.property.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.property.1)

lemma shrinkCont (p : ball (0 : E) 1) :
    Continuous (fun v : unitInterval × ball (0 : E) 1 => shrink p v.2 v.1) := by
  unfold shrink
  exact Continuous.subtype_mk (by fun_prop) _

lemma applyBounds {Ω : Set E} (e : ball (0 : E) 1 ≃ₜ Ω) (H : ℝ) (hH : 1 ≤ H)
    (hq : weakQS e H) (a : E) {r C : ℝ} (hr : 0 < r) (hC : 1+2*H ≤ C)
    (x y : slice Ω a r) (t : unitInterval) :
    let p := e.symm (ambient Ω a r x)
    let q := e.symm (ambient Ω a r y)
    (e (shrink p q t)).val ∈ ball a (C*r) := by
  intro p q
  have s := hq p (shrink p q t) q (shrinkBound p q t)
  have ex : e p = ambient Ω a r x := e.apply_symm_apply _
  have ey : e q = ambient Ω a r y := e.apply_symm_apply _
  rw [ex, ey] at s
  change dist x.val (e (shrink p q t)).val ≤ H * dist x.val y.val at s
  have ha := mem_ball.mp x.property.2
  have hb := mem_ball.mp y.property.2
  have hl : dist x.val y.val < 2*r := by
    have hw := dist_triangle x.val a y.val
    rw [dist_comm a] at hw
    linarith
  apply mem_ball.mpr
  refine lt_of_le_of_lt (dist_triangle _ x.val a) ?_
  rw [dist_comm _ x.val]
  have h' := mul_le_mul_of_nonneg_left hl.le (zero_le_one.trans hH)
  have h'' := mul_le_mul_of_nonneg_right hC hr.le
  linarith

end BallContraction

open BallContraction

theorem OMA.solution : type_of% @OMA.S_mo_198920_c2.main := by
  intro V _ _ Ω e H hH hq a r C hr hC h x i j α β
  let toD := fun y : slice Ω a r => e.symm (ambient Ω a r y)
  let p := toD x
  let F : unitInterval × slice Ω a r → slice Ω a (C*r) :=
    fun v => ⟨(e (shrink p (toD v.2) v.1)).val,
      (e (shrink p (toD v.2) v.1)).property,
      applyBounds e H hH hq a hr hC x v.2 v.1⟩
  have cont : Continuous F := by
    have D : Continuous toD := e.symm.continuous.comp (ambient Ω a r).continuous
    exact (continuous_subtype_val.comp (e.continuous.comp ((shrinkCont p).comp
      (continuous_fst.prodMk (D.comp continuous_snd))))).subtype_mk _
  have triv : α = 1 := by
    refine trivialMap i x F cont ?_ ?_ ?_
    · intro y
      have h₀ : shrink p (toD y) 0 = toD y := by
        apply Subtype.ext
        simp [shrink]
      apply Subtype.ext
      change (e (shrink p (toD y) 0)).val = y.val
      rw [h₀, show e (toD y) = ambient Ω a r y from e.apply_symm_apply _]
      rfl
    · intro y
      have h₁ : shrink p (toD y) 1 = p := by
        apply Subtype.ext
        simp [shrink]
      apply Subtype.ext
      change (e (shrink p (toD y) 1)).val = x.val
      rw [h₁, show e p = ambient Ω a r x from e.apply_symm_apply _]
      rfl
    · intro t
      have hp : shrink p p t = p := by
        apply Subtype.ext
        simp [shrink, ← add_smul]
      apply Subtype.ext
      change (e (shrink p p t)).val = x.val
      rw [hp, show e p = ambient Ω a r x from e.apply_symm_apply _]
      rfl
  refine ⟨triv, ?_⟩
  ext g
  simp [triv]
