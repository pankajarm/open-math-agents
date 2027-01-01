import OMAStatements.S_oeis_a007478_c2
import Mathlib.Init

open OMA.S_oeis_a007478_c2

private theorem stage1 (p b : Nat → Nat) (v : Nat) (h : equations p b v)

    : b 1 = 1 ∧ p 1 = 1 := by
  have hc := h ⟨0,by decide⟩
  simp [divisors,conv,total,List.getD] at hc
  omega

private theorem stage2 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    : b 2 = 3 ∧ p 2 = 1 := by
  have hc := h ⟨1,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2] at hc
  omega

private theorem stage3 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    : b 3 = 4 ∧ p 3 = 1 := by
  have hc := h ⟨2,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2] at hc
  omega

private theorem stage4 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    : b 4 = 11 ∧ p 4 = 2 := by
  have hc := h ⟨3,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2] at hc
  omega

private theorem stage5 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    (h4 : b 4 = 11 ∧ p 4 = 2)
    : b 5 = 16 ∧ p 5 = 3 := by
  have hc := h ⟨4,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2] at hc
  omega

private theorem stage6 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    (h4 : b 4 = 11 ∧ p 4 = 2)
    (h5 : b 5 = 16 ∧ p 5 = 3)
    : b 6 = 36 ∧ p 6 = 5 := by
  have hc := h ⟨5,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2] at hc
  omega

private theorem stage7 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    (h4 : b 4 = 11 ∧ p 4 = 2)
    (h5 : b 5 = 16 ∧ p 5 = 3)
    (h6 : b 6 = 36 ∧ p 6 = 5)
    : b 7 = 57 ∧ p 7 = 8 := by
  have hc := h ⟨6,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2] at hc
  omega

private theorem stage8 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    (h4 : b 4 = 11 ∧ p 4 = 2)
    (h5 : b 5 = 16 ∧ p 5 = 3)
    (h6 : b 6 = 36 ∧ p 6 = 5)
    (h7 : b 7 = 57 ∧ p 7 = 8)
    : b 8 = 107 ∧ p 8 = 12 := by
  have hc := h ⟨7,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2] at hc
  omega

private theorem stage9 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    (h4 : b 4 = 11 ∧ p 4 = 2)
    (h5 : b 5 = 16 ∧ p 5 = 3)
    (h6 : b 6 = 36 ∧ p 6 = 5)
    (h7 : b 7 = 57 ∧ p 7 = 8)
    (h8 : b 8 = 107 ∧ p 8 = 12)
    : b 9 = 166 ∧ p 9 = 18 := by
  have hc := h ⟨8,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2] at hc
  omega

private theorem stage10 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    (h4 : b 4 = 11 ∧ p 4 = 2)
    (h5 : b 5 = 16 ∧ p 5 = 3)
    (h6 : b 6 = 36 ∧ p 6 = 5)
    (h7 : b 7 = 57 ∧ p 7 = 8)
    (h8 : b 8 = 107 ∧ p 8 = 12)
    (h9 : b 9 = 166 ∧ p 9 = 18)
    : b 10 = 288 ∧ p 10 = 27 := by
  have hc := h ⟨9,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2] at hc
  omega

private theorem stage11 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    (h4 : b 4 = 11 ∧ p 4 = 2)
    (h5 : b 5 = 16 ∧ p 5 = 3)
    (h6 : b 6 = 36 ∧ p 6 = 5)
    (h7 : b 7 = 57 ∧ p 7 = 8)
    (h8 : b 8 = 107 ∧ p 8 = 12)
    (h9 : b 9 = 166 ∧ p 9 = 18)
    (h10 : b 10 = 288 ∧ p 10 = 27)
    : b 11 = 430 ∧ p 11 = 39 := by
  have hc := h ⟨10,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2] at hc
  omega

private theorem stage12 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    (h4 : b 4 = 11 ∧ p 4 = 2)
    (h5 : b 5 = 16 ∧ p 5 = 3)
    (h6 : b 6 = 36 ∧ p 6 = 5)
    (h7 : b 7 = 57 ∧ p 7 = 8)
    (h8 : b 8 = 107 ∧ p 8 = 12)
    (h9 : b 9 = 166 ∧ p 9 = 18)
    (h10 : b 10 = 288 ∧ p 10 = 27)
    (h11 : b 11 = 430 ∧ p 11 = 39)
    : b 12 = 704 ∧ p 12 = 55 := by
  have hc := h ⟨11,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2] at hc
  omega

private theorem stage13 (p b : Nat → Nat) (v : Nat) (h : equations p b v)
    (h1 : b 1 = 1 ∧ p 1 = 1)
    (h2 : b 2 = 3 ∧ p 2 = 1)
    (h3 : b 3 = 4 ∧ p 3 = 1)
    (h4 : b 4 = 11 ∧ p 4 = 2)
    (h5 : b 5 = 16 ∧ p 5 = 3)
    (h6 : b 6 = 36 ∧ p 6 = 5)
    (h7 : b 7 = 57 ∧ p 7 = 8)
    (h8 : b 8 = 107 ∧ p 8 = 12)
    (h9 : b 9 = 166 ∧ p 9 = 18)
    (h10 : b 10 = 288 ∧ p 10 = 27)
    (h11 : b 11 = 430 ∧ p 11 = 39)
    (h12 : b 12 = 704 ∧ p 12 = 55)
    : v = 854 + p 13 := by
  have hc := h ⟨12,by decide⟩
  simp [divisors,conv,total,List.getD,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2,h12.1,h12.2] at hc
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a007478_c2.main := by
  constructor
  · refine ⟨fun j => [0,1,1,1,2,3,5,8,12,18,27,39,55,78].getD j 0,
      fun j => [0,1,3,4,11,16,36,57,107,166,288,430,704,1015].getD j 0,
      ?_,rfl⟩
    unfold equations
    decide +kernel
  intro p b v h
  have h1 := stage1 p b v h 
  have h2 := stage2 p b v h h1
  have h3 := stage3 p b v h h1 h2
  have h4 := stage4 p b v h h1 h2 h3
  have h5 := stage5 p b v h h1 h2 h3 h4
  have h6 := stage6 p b v h h1 h2 h3 h4 h5
  have h7 := stage7 p b v h h1 h2 h3 h4 h5 h6
  have h8 := stage8 p b v h h1 h2 h3 h4 h5 h6 h7
  have h9 := stage9 p b v h h1 h2 h3 h4 h5 h6 h7 h8
  have h10 := stage10 p b v h h1 h2 h3 h4 h5 h6 h7 h8 h9
  have h11 := stage11 p b v h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h12 := stage12 p b v h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have h13 := stage13 p b v h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨?_,by omega,by omega⟩
  simp only [List.map_cons,List.map_nil,h1.2,h2.2,h3.2,h4.2,h5.2,h6.2,h7.2,h8.2,
    h9.2,h10.2,h11.2,h12.2]
