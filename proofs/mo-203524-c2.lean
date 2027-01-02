import OMAStatements.S_mo_203524_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open OMA.S_mo_203524_c2

theorem OMA.solution : type_of% @OMA.S_mo_203524_c2.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro b e h0 he h
    obtain ⟨δ,hd,u⟩ := h e he
    let t := min 1 (δ/2)
    have ht : 0 < t := lt_min (by norm_num) (by linarith)
    refine ⟨t,ht,min_le_left _ _,?_⟩
    have g := (abs_lt.mp (u t ht (lt_of_le_of_lt (min_le_right _ _) (by linarith)))).2
    linarith
  · intro a
    simp only [test,id_eq]
    ring
  · norm_num [test,cut]
  intro e he
  let t := min (1/4 : ℝ) (e/2)
  have ht : 0 < t := lt_min (by norm_num) (by linarith)
  have small : t ≤ 1/4 := min_le_left _ _
  have close : t ≤ e/2 := min_le_right _ _
  let a := 1/2 + t
  have l : -1 ≤ a := by dsimp [a]; linarith
  have r : a ≤ 1 := by dsimp [a]; linarith
  have bad : ¬ (-1 ≤ -2*a ∧ -2*a ≤ 1) := by dsimp [a]; intro h; linarith [h.1]
  refine ⟨a,?_,?_⟩
  · simp only [test, cut, if_pos (And.intro l r), if_neg bad]
    dsimp [a]
    linarith
  intro f lip
  have h1 := lip a (1/2)
  have h2 := lip (-2*a) (-2*(1/2))
  rw [abs_of_nonneg (show 0 ≤ a-1/2 by dsimp [a]; linarith)] at h1
  rw [abs_of_nonpos (show -2*a - -2*(1/2) ≤ 0 by dsimp [a]; linarith)] at h2
  obtain ⟨u,v⟩ := abs_le.mp h1
  obtain ⟨w,z⟩ := abs_le.mp h2
  apply abs_lt.mpr
  unfold test
  have eq : a = 1/2+t := rfl
  constructor <;> linarith
