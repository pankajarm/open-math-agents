import OMAStatements.S_mo_312079_c2
import Mathlib.Algebra.FiveLemma

open OMA.S_mo_312079_c2

theorem OMA.solution : type_of% @OMA.S_mo_312079_c2.main := by
  intro I _ Spin ko _ _ S K
  letI := S.group
  letI := K.group
  intro a f low eight hb hi hp hl n
  have onto (n : ℕ) (d : ℤ) (hd : d ≤ 8) :
      Function.Surjective (onCells (I n) (a d)) := by
    have h : Function.Surjective (a d) := by
      by_cases he : d = 8
      · subst d
        exact eight
      exact (low d (by omega)).2
    intro y
    exact ⟨fun i => (h (y i)).choose, funext fun i => (h (y i)).choose_spec⟩
  have iso (n : ℕ) (d : ℤ) (hd : d ≤ 7) :
      Function.Bijective (onCells (I n) (a d)) := by
    refine ⟨?_, onto n d (by omega)⟩
    intro x y h
    exact funext fun i => (low d hd).1 (congrFun h i)
  induction n with
  | zero =>
    have h (d : ℤ) : Function.Bijective (f 0 d) :=
      ⟨fun {_ _} _ => (S.empty d).elim _ _, fun _ => ⟨0, (K.empty d).elim _ _⟩⟩
    exact ⟨fun d _ => h d, (h 8).2⟩
  | succ n ih =>
    constructor
    · intro d hd
      exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
        _ _ _ _ _ _ _ _ _ _ _ _ _ (hb n d) (hi n d) (hp n d) (hl n d)
        (S.ex₁ n d) (S.ex₂ n d) (S.ex₃ n d) (K.ex₁ n d) (K.ex₂ n d) (K.ex₃ n d)
        (onto n _ (by omega)) (ih.1 d hd) (iso n _ (by omega)) (ih.1 (d-1) (by omega)).1
    · exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
        _ _ _ _ _ _ _ _ _ _ (hi n 8) (hp n 8) (hl n 8)
        (S.ex₃ n 8) (K.ex₂ n 8) (K.ex₃ n 8) ih.2 (onto n _ (by omega))
        (ih.1 (8-1) (by omega)).1
