import OMAStatements.S_mo_499780_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_499780_c2

private lemma radius_dilate (t : ℝ) (x : Plane) :
    radiusSq (dilate t x) = t ^ 2 * radiusSq x := by
  simp only [radiusSq, dilate]
  ring

private lemma zero_of_radius {x : Plane} (hx : ¬ 0 < radiusSq x) : x = (0, 0) := by
  unfold radiusSq at hx
  have h₁ : x.1 = 0 := by nlinarith [sq_nonneg x.2]
  have h₂ : x.2 = 0 := by nlinarith [sq_nonneg x.1]
  exact Prod.ext h₁ h₂

private lemma at_vertex {h : Plane → ℝ} {g : Plane → Plane → ℝ}
    (hh : ∀ t : ℝ, 0 < t → ∀ x, h (dilate t x) = h x)
    (hg : VertexExtension h g) (x v : Plane) (hx : 0 < radiusSq x) :
    g (0, 0) v = coneSpeed h x v := by
  apply Classical.byContradiction
  intro ne
  have he := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))
  obtain ⟨δ, hδ, ball⟩ := hg.2 v _ he
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min zero_lt_one (div_pos hδ hx))
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
  have small : radiusSq (dilate t x) < δ := by
    rw [radius_dilate]
    exact lt_trans (mul_lt_mul_of_pos_right (show t ^ 2 < t by nlinarith) hx)
      ((lt_div_iff₀ hx).mp ht₂)
  have pos : 0 < radiusSq (dilate t x) := by
    rw [radius_dilate]
    exact mul_pos (pow_pos ht _) hx
  have stable : coneSpeed h (dilate t x) v = coneSpeed h x v := by
    unfold coneSpeed
    rw [hh t ht, radius_dilate]
    simp only [dilate]
    field_simp
  have bad := ball (dilate t x) small
  rw [hg.1 _ _ pos, stable] at bad
  exact lt_irrefl _ bad

theorem OMA.solution : type_of% @OMA.S_mo_499780_c2.main := by
  intro h g hh
  constructor
  · intro hg
    have radial (v : Plane) : g (0, 0) v = radiusSq v := by
      by_cases hv : 0 < radiusSq v
      · rw [at_vertex hh hg v v hv, coneSpeed, div_eq_iff hv.ne']
        unfold radiusSq
        ring
      · rw [zero_of_radius hv, at_vertex hh hg (1, 0) (0, 0) (by simp [radiusSq])]
        simp [coneSpeed, radiusSq]
    constructor
    · intro x hx
      have eqn := at_vertex hh hg x (-x.2, x.1) hx
      rw [radial, coneSpeed, eq_div_iff hx.ne'] at eqn
      apply mul_right_cancel₀ (pow_pos hx 2).ne'
      unfold radiusSq at eqn ⊢
      simp only at eqn
      linarith only [eqn]
    · intro x v
      by_cases hx : 0 < radiusSq x
      · rw [hg.1 x v hx, ← at_vertex hh hg x v hx, radial]
      · rw [zero_of_radius hx, radial]
  · rintro ⟨h₁, h₂⟩
    constructor
    · intro x v hx
      rw [h₂, coneSpeed, h₁ x hx, eq_div_iff hx.ne']
      unfold radiusSq
      ring
    · intro v ε hε
      refine ⟨1, zero_lt_one, fun x _ => ?_⟩
      simpa only [h₂, sub_self, abs_zero] using hε
