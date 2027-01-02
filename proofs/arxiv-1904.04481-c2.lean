import OMAStatements.S_arxiv_1904_04481_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1904_04481_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04481_c2.main := by
  intro A _ _ S T x y hx reg sx sy tx ty
  constructor
  · rintro a b ⟨sa,sb,ta,tb⟩
    constructor <;> simp only [map_add, map_mul, sx, sy, tx, ty, sa, sb, ta, tb] <;> ring
  intro a b
  constructor
  · rintro ⟨⟨sa,sb,ta,tb⟩,h⟩
    have hdiv : x ∣ y*b := by
      refine ⟨-a, ?_⟩
      linear_combination h
    obtain ⟨c,hc⟩ := reg b hdiv
    have ha : a = -(y*c) := by
      apply mul_left_cancel₀ hx
      rw [hc] at h
      linear_combination h
    have hsc : S c = -c := by
      rw [hc,map_mul,sx] at sb
      apply mul_left_cancel₀ hx
      linear_combination -sb
    have htc : T c = -c := by
      rw [ha,hc,map_neg,map_mul,ty] at ta
      apply mul_left_cancel₀ hx
      linear_combination -ta
    refine ⟨c, ⟨⟨hsc,htc⟩,ha,hc⟩, ?_⟩
    intro d hd
    exact mul_left_cancel₀ hx (hd.2.2.symm.trans hc)
  · rintro ⟨c,⟨⟨cs,ct⟩,rfl,rfl⟩,_⟩
    constructor
    · unfold invPair
      simp only [map_mul, map_neg, sx, sy, tx, ty, cs, ct]
      simp
    · ring
