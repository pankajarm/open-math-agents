import OMAStatements.S_mo_84954
import Mathlib

open OMA.S_mo_84954

theorem OMA.solution : type_of% @OMA.S_mo_84954.main := by
  intro E _ _ Γ x hΓ hsym
  have hvar : ∀ (v : E) (p q : E × E),
      variation Γ x v p q = -(fderiv ℝ Γ x p.1 q.1 v + Γ x q.1 (p.2 - Γ x p.1 v)) := by
    intro v p q
    have h1 : HasDerivAt (fun t : ℝ => x + t • p.1) p.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p.1).const_add x
    have hA : HasDerivAt (fun t : ℝ => Γ (x + t • p.1)) (fderiv ℝ Γ x p.1) 0 := by
      exact HasFDerivAt.hasLineDerivAt (𝕜 := ℝ) (f := Γ) (L := fderiv ℝ Γ x) (x := x)
        hΓ.hasFDerivAt p.1
    have hB : HasDerivAt (fun t : ℝ => Γ (x + t • p.1) q.1) (fderiv ℝ Γ x p.1 q.1) 0 := by
      simpa using hA.clm_apply (hasDerivAt_const (0 : ℝ) q.1)
    have hu : HasDerivAt (fun t : ℝ => v + t • (p.2 - Γ x p.1 v)) (p.2 - Γ x p.1 v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p.2 - Γ x p.1 v)).const_add v
    have hC : HasDerivAt (fun t : ℝ => Γ (x + t • p.1) q.1 (v + t • (p.2 - Γ x p.1 v)))
        (fderiv ℝ Γ x p.1 q.1 v + Γ x q.1 (p.2 - Γ x p.1 v)) 0 := by
      simpa using hB.clm_apply hu
    exact (hC.const_sub q.2).deriv
  have hbr : ∀ (v : E) (a b : E × E), (bracket Γ x v a b).2
      = -(curvature Γ x a.1 b.1 v) - Γ x b.1 a.2 + Γ x a.1 b.2 := by
    intro v a b
    show variation Γ x v a b - variation Γ x v b a = _
    rw [hvar, hvar]
    simp only [curvature, map_sub]
    abel
  have hbr1 : ∀ (v : E) (a b : E × E), (bracket Γ x v a b).1 = 0 := fun _ _ _ => rfl
  have hfst : ∀ (v : E) (p q : E × E), (nij Γ x v p q).1
      = curvature Γ x p.2 q.1 v + curvature Γ x p.1 q.2 v := by
    intro v p q
    show (bracket Γ x v (J p) (J q)).1 - (bracket Γ x v p q).1
        - -(bracket Γ x v (J p) q).2 - -(bracket Γ x v p (J q)).2 = _
    rw [hbr1, hbr1, hbr, hbr]
    simp only [J, curvature, map_neg, ContinuousLinearMap.neg_apply, neg_neg, map_sub]
    rw [hsym q.1 p.1, hsym q.2 p.2]
    abel
  have hsnd : ∀ (v : E) (p q : E × E), (nij Γ x v p q).2
      = curvature Γ x p.1 q.1 v - curvature Γ x p.2 q.2 v := by
    intro v p q
    show (bracket Γ x v (J p) (J q)).2 - (bracket Γ x v p q).2
        - (bracket Γ x v (J p) q).1 - (bracket Γ x v p (J q)).1 = _
    rw [hbr1, hbr1, hbr, hbr]
    simp only [J, curvature, map_neg, ContinuousLinearMap.neg_apply, neg_neg, map_sub]
    rw [hsym q.2 p.1, hsym q.1 p.2]
    abel
  constructor
  · intro h X Y v
    have h1 := congrArg Prod.fst (h v (X, 0) (0, Y))
    rw [hfst] at h1
    simpa [curvature] using h1
  · intro h v p q
    refine Prod.ext_iff.mpr ⟨?_, ?_⟩
    · simp [hfst, h]
    · simp [hsnd, h]
