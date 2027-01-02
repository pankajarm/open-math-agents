import OMAStatements.S_arxiv_2510_08384_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2510_08384_c2

private theorem fixed {n : ℕ} {d : ℂ} {F : Value} (h : low n d F)
    (v : F (List.replicate n 0) = d) :
    ∀ x, x.length = n → F x = d := by
  have aux (s x : List ℂ) (l : s.length + x.length = n)
      (e : F (s ++ List.replicate x.length 0) = d) : F (s ++ x) = d := by
    induction x generalizing s with
    | nil => exact e
    | cons u x ih =>
      have m : s.length + 1 + x.length = n := by simp at l; omega
      obtain ⟨a,b,p⟩ := h.2 s x m
      have one : F (s ++ 1 :: x) = d :=
        h.1 _ (by simp; omega) (by simp)
      have zero : F (s ++ 0 :: x) = d := by
        have r := ih (s ++ [0]) (by simp; omega)
        simp only [List.length_cons, List.replicate_succ] at e
        simpa using r (by simpa using e)
      rw [p] at one zero ⊢
      linear_combination u * one + (1-u) * zero
  intro x l
  exact aux [] x (by simp [l]) (by simpa [l] using v)

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08384_c2.main := by
  intro n t A B C hn ht d ha hb hc
  have nd : d ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr ht)
  constructor
  · intro h
    let x : List ℂ := List.replicate (n-1) 0
    have len : ([] : List ℂ).length + 1 + x.length = n := by simp [x]; omega
    obtain ⟨a,a',pa⟩ := ha.2 [] x len
    obtain ⟨b,b',pb⟩ := hb.2 [] x len
    obtain ⟨c,c',pc⟩ := hc.2 [] x len
    have eq (z : ℂ) : d*(c*z+c') = (a*z+a')*(b*z+b') := by
      rw [← pc, ← pa, ← pb]
      apply h
      simp at len ⊢
      omega
    have ab : a * b = 0 := by
      apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
      linear_combination -(eq 2) + 2 * eq 1 - eq 0
    have r : List.replicate n (0:ℂ) = (0:ℂ) :: x := by
      change _ = List.replicate (n-1+1) 0
      rw [show n-1+1=n by omega]
    have m : (1 :: x).length = n := by simp at len ⊢; omega
    rcases mul_eq_zero.mp ab with e|e
    · have a0 := ha.1 _ m (by simp)
      have j : A (List.replicate n 0) = d := by
        rw [r]
        exact (pa 0).trans ((show a*0+a' = a*1+a' by simp [e]).trans ((pa 1).symm.trans a0))
      have k := fixed ha j
      left
      refine ⟨k, fun y l => mul_left_cancel₀ nd ?_⟩
      rw [h y l,k y l]
    · have b0 := hb.1 _ m (by simp)
      have j : B (List.replicate n 0) = d := by
        rw [r]
        exact (pb 0).trans ((show b*0+b' = b*1+b' by simp [e]).trans ((pb 1).symm.trans b0))
      have k := fixed hb j
      right
      refine ⟨k, fun y l => mul_left_cancel₀ nd ?_⟩
      rw [h y l,k y l,mul_comm]
  · rintro (⟨a,c⟩ | ⟨b,c⟩) y l
    · rw [a y l,c y l]
    · rw [b y l,c y l,mul_comm]
