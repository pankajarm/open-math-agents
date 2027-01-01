import OMAStatements.S_mo_458418_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_458418_c2

theorem OMA.solution : type_of% @OMA.S_mo_458418_c2.main := by
  intro V _ _ B hsym u a v hv htail heq herr T Y
  have lag : ∀ i j s h, 0 ≤ h → B (u i (s+h)) (u j s) =
      a i h * (if i = j then v i else 0) := by
    intro i j s h hh
    have e := herr i j s s h le_rfl hh
    simp only [innovation, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, heq, sub_eq_zero] at e
    exact e
  have rev : ∀ i j t s, s ≤ t → B (Y i t) (Y j s) = B (u i t) (u j s) := by
    intro i j t s h
    have h' := sub_nonneg.mpr h
    have f := lag i j s (t-s) h'
    have g := lag j i (T-t) (t-s) h'
    rw [show s+(t-s)=t by ring] at f
    rw [show T-t+(t-s)=T-s by ring] at g
    dsimp only [Y]
    rw [hsym, g, f]
    by_cases e : i = j
    · subst j
      rfl
    · simp [e, Ne.symm e]
  have allRev : ∀ i j t s, B (Y i t) (Y j s) = B (u i t) (u j s) := by
    intro i j t s
    rcases le_total s t with h | h
    · exact rev i j t s h
    · rw [hsym, rev j i s t h, hsym]
  have past : adaptedError B Y a := by
    intro i j t s h hst hh
    have e := herr i j t s h hst hh
    simp only [innovation, map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, allRev] at e ⊢
    exact e
  have cov : ∀ i j t h, 0 ≤ h →
      B (innovation Y a i t h) (innovation Y a j t h) =
        if i = j then (1 - (a i h)^2)*v i else 0 := by
    intro i j t h hh
    calc
      _ = B (innovation Y a i t h) (Y j (t+h)) := by
        change B _ (Y j (t+h) - a j h • Y j t) = _
        rw [map_sub, map_smul, past i j t t h le_rfl hh, smul_zero, sub_zero]
      _ = _ := by
        simp only [innovation, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, allRev, heq]
        rw [hsym (u i t), lag j i t h hh]
        by_cases e : i = j
        · subst j
          simp only [↓reduceIte]
          ring
        · simp [e, Ne.symm e]
  refine ⟨allRev, past, cov, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := htail ε hε
  refine ⟨N, ?_⟩
  intro S hS t h hh
  apply lt_of_le_of_lt _ (hN S hS)
  apply Finset.sum_le_sum
  intro i _
  rw [cov i i t h hh, if_pos rfl]
  nlinarith [mul_nonneg (sq_nonneg (a i h)) (hv i)]
