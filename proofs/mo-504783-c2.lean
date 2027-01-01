import OMAStatements.S_mo_504783_c2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith

open OMA.S_mo_504783_c2

theorem OMA.solution : type_of% @OMA.S_mo_504783_c2.main := by
  have equal {a b X Y Z W : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : Y ≤ W)
      (h : a * Z + b * W ≤ a * X + b * Y) : Z ≤ X := by
    by_contra! hn
    exact (not_lt_of_ge h) (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hn ha)
      (mul_le_mul_of_nonneg_left hy hb.le))
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨hx,hab,hcd⟩
      let σ := Tuple.sort x
      have ord (i j) (h : σ.symm i ≤ σ.symm j) : x i ≤ x j := by
        simpa [σ] using Tuple.monotone_sort x h
      have stable (i j : Fin 4) (ij : i < j) (h : x i ≤ x j) : σ.symm i < σ.symm j := by
        by_contra! hn
        have neq : σ.symm j ≠ σ.symm i := σ.symm.injective.ne ij.ne'
        have hh : x (σ (σ.symm j)) = x (σ (σ.symm i)) := by
          simpa using le_antisymm (ord j i hn) h
        have bad := (Tuple.eq_sort_iff.mp (show σ = Tuple.sort x from rfl)).2 _ _ (lt_of_le_of_ne hn neq) hh
        exact (not_lt_of_ge ij.le) (by simpa using bad)
      exact ⟨σ.symm,⟨stable 0 1 (by decide) hab, stable 2 3 (by decide) hcd⟩,hx,ord⟩
    · rintro ⟨p,⟨ab,cd⟩,boxx,hx⟩
      exact ⟨boxx,hx _ _ ab.le,hx _ _ cd.le⟩
  · rintro p x ⟨bx,hx⟩ y ⟨by',hy⟩ a b ha hb hab
    constructor
    · intro i
      change 0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1
      exact ⟨add_nonneg (mul_nonneg ha (bx i).1) (mul_nonneg hb (by' i).1),
        (add_le_add (mul_le_of_le_one_right ha (bx i).2)
          (mul_le_of_le_one_right hb (by' i).2)).trans hab.le⟩
    · intro i j h
      exact add_le_add (mul_le_mul_of_nonneg_left (hx _ _ h) ha)
        (mul_le_mul_of_nonneg_left (hy _ _ h) hb)
  · intro p q
    refine ⟨Set.inter_subset_left,?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,_,rfl⟩
    refine ⟨hx,hx.1,?_⟩
    intro i j h
    rcases le_total (p i) (p j) with h'|h'
    · exact hx.2 _ _ h'
    · exact equal ha hb (hy.2 _ _ h') (hz.2.2 _ _ h)
  · intro p i j hij
    refine ⟨⟨Set.inter_subset_left,?_⟩,⟨Set.inter_subset_left,?_⟩,⟨Set.inter_subset_left,?_⟩⟩
    · rintro x hx y hy z hz ⟨a,b,ha,hb,_,rfl⟩
      have h : a * x i + b * y i = 0 := hz.2
      exact ⟨hx,le_antisymm (equal ha hb (hy.1 i).1 (by simpa using h.le)) (hx.1 i).1⟩
    · rintro x hx y hy z hz ⟨a,b,ha,hb,_,rfl⟩
      have h : a * x i + b * y i = a * x j + b * y j := hz.2
      exact ⟨hx,le_antisymm (hx.2 _ _ hij) (equal ha hb (hy.2 _ _ hij) h.ge)⟩
    · rintro x hx y hy z hz ⟨a,b,ha,hb,hab,rfl⟩
      have h : a * x j + b * y j = 1 := hz.2
      exact ⟨hx,le_antisymm (hx.1 j).2 (equal ha hb (hy.1 j).2 (by simp [h,hab]))⟩
