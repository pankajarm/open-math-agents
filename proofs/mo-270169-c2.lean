import OMAStatements.S_mo_270169_c2
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Linarith

open OMA.S_mo_270169_c2

theorem OMA.solution : type_of% @OMA.S_mo_270169_c2.main := by
  intro M D _ _ L R U W σ ret up down eq liftEnt h
  have iso (x y : M) : dist (L x) (L y) = dist x y := by
    exact le_antisymm (up x y) (by simpa only [ret] using down (L x) (L y))
  refine ⟨iso, ?_, ?_⟩
  · intro x y
    obtain ⟨γ,hx,hy,geo,cd⟩ := h (L x) (L y)
    refine ⟨fun t => R (γ t), by simp [hx, ret], by simp [hy, ret], ?_, ?_⟩
    · intro s t hs hst ht
      have le (i j : ℝ) (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ 1) :
          dist (R (γ i)) (R (γ j)) ≤ (j-i)*dist x y := by
        have b := down (γ i) (γ j)
        rwa [geo i j hi hij hj, iso] at b
      refine le_antisymm (le s t hs hst ht) ?_
      have left := le 0 s le_rfl hs (hst.trans ht)
      have right := le t 1 (hs.trans hst) ht le_rfl
      rw [hx,ret] at left
      rw [hy,ret] at right
      linarith only [left, right, dist_triangle x (R (γ s)) y,
        dist_triangle (R (γ s)) (R (γ t)) y]
    · intro t ht hle
      have a := cd t ht hle
      rw [iso, eq, eq] at a
      exact a.trans (liftEnt _)
  · intro V A _ _ p E F hp q u v
    have hq := q (p u) (p v)
    rwa [← map_add, ← map_sub, hp, hp, hp, hp] at hq
