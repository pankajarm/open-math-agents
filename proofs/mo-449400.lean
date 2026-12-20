import OMAStatements.S_mo_449400
import Mathlib

open Set ContinuousLinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_449400.main := by
  intro n F y hsol huniq hcont hsep t ht
  -- each coordinate of the flow depends only on the matching initial coordinate
  have key : ∀ i x z, x i = z i → y t x i = y t z i := by
    intro i x z hxz
    let u : ℝ → (Fin n → ℝ) := fun s j => if j = i then y s x j else y s z j
    have hus : ∀ s, u s i = y s x i := fun s => by simp [u]
    have husj : ∀ s j, j ≠ i → u s j = y s z j := fun s j hj => by simp [u, hj]
    have hU : OMA.S_mo_449400.Solves F z u := by
      refine ⟨?_, ?_⟩
      · funext j
        have hx0 : y 0 x = x := (hsol x).1
        have hz0 : y 0 z = z := (hsol z).1
        by_cases hj : j = i
        · subst hj; simp [u, hx0, hxz]
        · simp [u, hj, hz0]
      · intro s hs
        rw [hasDerivWithinAt_pi]
        intro j
        by_cases hj : j = i
        · subst hj
          have := (hasDerivWithinAt_pi.1 ((hsol x).2 s hs)) j
          have e : F (y s x) j = F (u s) j := hsep j _ _ (hus s).symm
          rw [← e]
          refine this.congr (fun r _ => hus r) (hus s)
        · have := (hasDerivWithinAt_pi.1 ((hsol z).2 s hs)) j
          have e : F (y s z) j = F (u s) j := hsep j _ _ (husj s j hj).symm
          rw [← e]
          refine this.congr (fun r _ => husj r j hj) (husj s j hj)
    have := congrFun (huniq z u hU t ht) i
    rw [hus t] at this
    exact this
  let g : Fin n → ℝ → ℝ := fun i s => y t (Function.update (0 : Fin n → ℝ) i s) i
  have gc : ∀ i, Continuous (g i) := fun i =>
    (continuous_apply i).comp ((hcont t ht).comp (continuous_const.update i continuous_id))
  have gx : ∀ i x, y t x i = g i (x i) := fun i x => key i x _ (by simp)
  refine ⟨fun x => ∑ i, ∫ s in (0 : ℝ)..x i, g i s, fun x => ?_⟩
  have hs : ∀ i, HasFDerivAt (fun x : Fin n → ℝ => ∫ s in (0 : ℝ)..x i, g i s)
      (y t x i • (proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    intro i
    rw [gx i x]
    exact ((gc i).integral_hasStrictDerivAt 0 (x i)).hasDerivAt.comp_hasFDerivAt x
      (proj i : (Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt
  exact HasFDerivAt.fun_sum (fun i _ => hs i)
