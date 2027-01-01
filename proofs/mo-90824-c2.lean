import OMAStatements.S_mo_90824_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_90824_c2

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem estimate (M x y : K) (hM : 0 < M) (hy : 0 < y)
    (h : y ≤ x) (hb : x*(M+y) ≤ M^2) : (x+M+y)^2 ≤ 5*M^2 := by
  have hx : 0 < x := lt_of_lt_of_le hy h
  have hle : x ≤ M := by
    apply le_of_not_gt
    intro ht
    nlinarith [mul_pos (sub_pos.mpr ht) hM,mul_pos hx hy]
  have ht : 0 ≤ 2*M-(x-y) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) ht]

private theorem detIdentity (a b c d e : K × K) :
    tri a c e * tri b d a = tri a b c * (tri a c e + tri c d e) +
      (tri a c e - tri c e b) * tri d a c := by
  unfold tri
  ring

private theorem otherIdentity (a b c d e : K × K) :
    tri a c e * tri e b d = tri c d e * (tri a c e + tri a b c) +
      (tri a c e - tri d a c) * tri c e b := by
  unfold tri
  ring

private theorem peak {a b c d e : K × K} {M : K} (h : controls a b c d e M)
    (he : tri a c e = M) : area a b c d e ^ 2 ≤ 5*M^2 := by
  subst M
  obtain ⟨hx,_,hy,_,_,hm,h₁,h₂,h₃,h₄,_⟩ := h
  unfold area
  rcases le_total (tri c d e) (tri a b c) with hl|hl
  · apply estimate _ _ _ hm.1 hy hl
    have ha := mul_nonneg (sub_nonneg.mpr h₂.2) h₃.1.le
    have hb := mul_le_mul_of_nonneg_left h₁.2 hm.1.le
    nlinarith only [detIdentity a b c d e,ha,hb]
  · rw [show tri a b c + tri a c e + tri c d e =
        tri c d e + tri a c e + tri a b c by ring]
    apply estimate _ _ _ hm.1 hx hl
    have ha := mul_nonneg (sub_nonneg.mpr h₃.2) h₂.1.le
    have hb := mul_le_mul_of_nonneg_left h₄.2 hm.1.le
    nlinarith only [otherIdentity a b c d e,ha,hb]

private theorem rotate {a b c d e : K × K} {M : K} (h : controls a b c d e M) :
    controls b c d e a M := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,k₁,k₂,k₃,k₄,k₅,hg⟩ := h
  refine ⟨h₂,h₃,h₄,h₅,h₁,k₂,k₃,k₄,k₅,k₁,?_⟩
  grind

private theorem cycleArea (a b c d e : K × K) : area a b c d e = area b c d e a := by
  unfold area tri
  ring

theorem OMA.solution : type_of% @OMA.S_mo_90824_c2.main := by
  intro K _ _ _
  constructor
  · intro a b c d e M h
    have hh := h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hc⟩ := hh
    rcases hc with h₁|h₂|h₃|h₄|h₅
    · exact peak h h₁
    · rw [cycleArea]; exact peak (rotate h) h₂
    · rw [cycleArea,cycleArea b c d e a]; exact peak (rotate (rotate h)) h₃
    · rw [← cycleArea e a b c d,← cycleArea d e a b c]
      exact peak (rotate (rotate (rotate h))) h₄
    · rw [← cycleArea e a b c d]; exact peak (rotate (rotate (rotate (rotate h)))) h₅
  · intro u hu he
    have hl : u < 1 := by nlinarith [mul_pos hu hu]
    refine ⟨(0,0),(u,-u),(1,0),(u,1),(0,1),?_⟩
    simp only [controls,within,area,tri]
    refine ⟨⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,Or.inl ?_⟩,
      ?_,?_,?_,?_,?_,?_⟩ <;> nlinarith
