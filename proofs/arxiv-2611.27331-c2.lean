import OMAStatements.S_arxiv_2611_27331_c2
import Mathlib.Algebra.Module.Equiv.Defs

open OMA.S_arxiv_2611_27331_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_27331_c2.main := by
  classical
  intro R I B P Q N _ _ _ _ _ _ _ e γ ch u v p₀ a b ha hb su sv du dv
  constructor
  · intro corner
    have ker (p : P) : u p = 0 ↔ v p = 0 := by
      constructor
      · intro hp
        apply dv
        intro r
        rw [← v.map_smul]
        apply (corner _).mp
        rw [u.map_smul, hp, smul_zero, smul_zero]
      · intro hp
        apply du
        intro r
        rw [← u.map_smul]
        apply (corner _).mpr
        rw [v.map_smul, hp, smul_zero, smul_zero]
    have congr (p q : P) : u p = u q ↔ v p = v q := by
      simpa only [map_sub, sub_eq_zero] using ker (p - q)
    let f (x : Q) := v (Classical.choose (su x))
    let g (y : N) := u (Classical.choose (sv y))
    have fu (p) : f (u p) = v p := (congr _ _).mp (Classical.choose_spec (su (u p)))
    have gv (p) : g (v p) = u p := (congr _ _).mpr (Classical.choose_spec (sv (v p)))
    let F : Q ≃ₗ[R] N :=
      { toFun := f
        invFun := g
        left_inv := by
          intro x
          obtain ⟨p, rfl⟩ := su x
          rw [fu, gv]
        right_inv := by
          intro y
          obtain ⟨p, rfl⟩ := sv y
          rw [gv, fu]
        map_add' := by
          intro x y
          obtain ⟨p, rfl⟩ := su x
          obtain ⟨q, rfl⟩ := su y
          rw [← u.map_add, fu, fu, fu, v.map_add]
        map_smul' := by
          intro r x
          obtain ⟨p, rfl⟩ := su x
          change f (r • u p) = r • f (u p)
          rw [← u.map_smul, fu, fu, v.map_smul] }
    refine ⟨F, ⟨fu, ?_, ?_⟩, ?_⟩
    · rw [← ha, ← hb]
      exact fu p₀
    · intro x β
      unfold Charged
      simp only [← F.map_smul, F.map_eq_zero_iff]
    · intro H h
      apply LinearEquiv.ext
      intro x
      obtain ⟨p, rfl⟩ := su x
      exact (h.1 p).trans (fu p).symm
  · rintro ⟨F, ⟨h, _, _⟩, _⟩ p
    rw [← h, ← F.map_smul, F.map_eq_zero_iff]
