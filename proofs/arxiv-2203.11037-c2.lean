import OMAStatements.S_arxiv_2203_11037_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2203_11037_c2

private theorem vertex (a b t : ℝ) (ht : 0 < t) (hu : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : t*a+(1-t)*b = 0) : a = 0 ∧ b = 0 := by
  have hp := sub_pos.mpr hu
  have h₁ := mul_nonneg ht.le ha
  have h₂ := mul_nonneg hp.le hb
  exact ⟨(mul_eq_zero.mp (show t*a = 0 by linarith)).resolve_left ht.ne',
    (mul_eq_zero.mp (show (1-t)*b = 0 by linarith)).resolve_left hp.ne'⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_11037_c2.main := by
  intro J M μ
  have unique (v) (hv : v ≤ 0) (x) (hs : M.S x) (hd : drift M.cut x (-v)) : x = M.H v := by
    funext i
    apply Classical.byContradiction
    intro h
    obtain ⟨N,hn⟩ := M.attracts v hv x hd i _ (abs_pos.mpr (sub_ne_zero.mpr h))
    have bad := hn N le_rfl
    rw [M.fixed x hs N] at bad
    exact (lt_irrefl _) bad
  constructor
  · rintro ⟨hs,ext⟩
    let A : Set ℝ := {q | 0 < μ (M.cut q)}
    have ne : A.Nonempty := M.finite μ hs
    have lower : 0 ∈ lowerBounds A := by
      intro q hq
      exact le_of_not_gt (fun h => (M.support μ hs q h).not_gt hq)
    have bd : BddBelow A := ⟨0,lower⟩
    have nonneg : 0 ≤ sInf A := le_csInf ne lower
    refine ⟨-sInf A, neg_nonpos.mpr nonneg, unique _ (neg_nonpos.mpr nonneg) _ hs ?_⟩
    rw [neg_neg]
    constructor
    · intro q h
      apply le_antisymm _ (M.bounds μ hs q).1
      exact le_of_not_gt (fun pos => (not_le.mpr h) (csInf_le bd (show q ∈ A from pos)))
    · intro q h
      obtain ⟨r,hr,lt⟩ := exists_lt_of_csInf_lt ne h
      have pos := lt_of_lt_of_le (show 0 < μ (M.cut r) from hr) (M.mono μ hs _ _ lt.le)
      apply le_antisymm (M.bounds μ hs q).2
      apply le_of_not_gt
      intro below
      obtain ⟨x,y,hx,hy,one,zero,e⟩ := M.split μ hs q pos below
      rw [ext x y _ hx hy pos below e,zero] at one
      exact zero_ne_one one
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨s,d⟩ := M.family v hv
    refine ⟨s,?_⟩
    intro x y t hx hy ht hu m
    have low (q) (h : q < -v) : x (M.cut q) = 0 ∧ y (M.cut q) = 0 :=
      vertex _ _ t ht hu (M.bounds x hx q).1 (M.bounds y hy q).1
        ((m _).symm.trans (d.1 q h))
    have high (q) (h : -v < q) : x (M.cut q) = 1 ∧ y (M.cut q) = 1 := by
      have z := vertex _ _ t ht hu (sub_nonneg.mpr (M.bounds x hx q).2)
        (sub_nonneg.mpr (M.bounds y hy q).2) (by linarith only [m (M.cut q), d.2 q h])
      constructor <;> linarith only [z.1,z.2]
    exact (unique v hv x hx ⟨fun q h => (low q h).1, fun q h => (high q h).1⟩).trans
      (unique v hv y hy ⟨fun q h => (low q h).2, fun q h => (high q h).2⟩).symm
