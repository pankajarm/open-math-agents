import OMAStatements.S_mo_510007_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_510007_c2

private theorem nz (t : ℝ) : X t ≠ 0 ∨ Y t ≠ 0 := by
  by_cases h : X t = 0
  · unfold X at h
    have e : t = 1/2 := by linarith
    right
    norm_num [e,Y]
  exact Or.inl h

private theorem lineEq {t u : ℝ} (ht : unitSeg t) (hu : unitSeg u) :
    X t*Y u - X u*Y t = 0 ↔ loopEq t u := by
  constructor
  · intro h
    have p : (u-t) * ((1-u)*(1-t)+u*t) = 0 := by
      unfold X Y at h
      linarith
    rcases mul_eq_zero.mp p with h₁ | h₁
    · left
      linarith
    have a := mul_nonneg hu.1 ht.1
    have b := mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ht.2)
    have e : u*t = 0 := by linarith
    right
    rcases mul_eq_zero.mp e with rfl | rfl
    · right
      simp only [sub_zero,one_mul,zero_mul,add_zero] at h₁
      exact ⟨by linarith,rfl⟩
    left
    simp only [sub_zero,mul_one,mul_zero,add_zero] at h₁
    exact ⟨rfl,by linarith⟩
  rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [X,Y]

private theorem straight (t : ℝ) {s v : ℝ} (hs : unitSeg s) (hv : unitSeg v) :
    same t s t v ↔ loopEq s v := by
  rw [← lineEq hs hv]
  unfold same A B
  constructor
  · rintro ⟨_,_,a,b⟩
    have hx : X t*(X s*Y v-X v*Y s) = 0 := by linarith
    have hy : Y t*(X s*Y v-X v*Y s) = 0 := by linarith
    rcases nz t with h | h
    · exact (mul_eq_zero.mp hx).resolve_left h
    exact (mul_eq_zero.mp hy).resolve_left h
  intro e
  refine ⟨by ring,by ring,?_,?_⟩
  · linarith [congrArg (fun u => Y t*u) e]
  linarith [congrArg (fun u => X t*u) e]

private theorem twisted {t u s v : ℝ} (h : ends t u)
    (hs : unitSeg s) (hv : unitSeg v) : same t s u v ↔ loopEq (1-s) v := by
  have hs' : unitSeg (1-s) := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  rw [← lineEq hs' hv]
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [same,A,B,X,Y] <;> constructor <;> intro e <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_510007_c2.main := by
  constructor
  · intro t s
    refine ⟨nz t,?_,by unfold A B; ring⟩
    rcases nz s with h | h
    · exact Or.inr (Or.inr h)
    rcases nz t with x|y
    · exact Or.inr (Or.inl (mul_ne_zero x h))
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr y) h)
  intro t s u v ht hs hu hv
  constructor
  · intro h
    rcases (lineEq ht hu).mp h.1 with rfl|e
    · exact Or.inl ⟨rfl,(straight _ hs hv).mp h⟩
    exact Or.inr ⟨e,(twisted e hs hv).mp h⟩
  rintro (⟨rfl,h⟩|⟨e,h⟩)
  · exact (straight _ hs hv).mpr h
  exact (twisted e hs hv).mpr h
