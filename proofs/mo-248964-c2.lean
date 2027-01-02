import OMAStatements.S_mo_248964_c2
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

open OMA.S_mo_248964_c2

private theorem word {G : Type} [Group G] {n : ℕ} (f : G → Equiv.Perm (Fin n))
    (hu : f 1 = 1) (w : List G)
    (h : ∀ ab ∈ tests w, ∀ i, f (ab.1 * ab.2) i = f ab.1 (f ab.2 i)) :
    f w.prod = (w.map f).prod := by
  induction w with
  | nil => simpa using hu
  | cons a w ih =>
    have step : f (a*w.prod) = f a * f w.prod := by
      apply Equiv.ext
      intro i
      exact h (a,w.prod) (by simp [tests]) i
    have ht : f w.prod = (w.map f).prod := by
      apply ih
      intro ab hab i
      exact h ab (List.mem_cons_of_mem _ hab) i
    rw [List.prod_cons, List.map_cons, List.prod_cons, step, ht]

theorem OMA.solution : type_of% @OMA.S_mo_248964_c2.main := by
  intro G _ g rels _ hr hp hg n f hu hmove
  by_contra h
  have hex : ∀ w ∈ rels, (w.map f).prod = 1 := by
    intro w hw
    have he : f w.prod = (w.map f).prod := by
      apply word f hu w
      intro ab hab i
      by_contra hn
      exact h ⟨ab, List.mem_flatMap.mpr ⟨w, hw, hab⟩, i, hn⟩
    rw [← he, hr w hw, hu]
  obtain ⟨ρ, hρ⟩ := hp n f hex
  obtain ⟨i, hi⟩ := hmove
  apply hi
  rw [← hρ, hg n ρ]
  rfl
