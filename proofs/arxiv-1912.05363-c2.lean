import OMAStatements.S_arxiv_1912_05363_c2
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_1912_05363_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05363_c2.main := by
  have coord {u v : Vec} (h : congruent u v) : u.e = v.e := by
    obtain ⟨a,b,c,d,f,rfl⟩ := h
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv
    constructor
    · intro h
      have e := coord h
      unfold test
      omega
    · intro h
      obtain ⟨a,b,c,d,e,f,k,rfl⟩ := hu
      obtain ⟨A,B,C,D,E,F,L,rfl⟩ := hv
      dsimp [test] at h
      refine ⟨a-A+E-e, b-B+E-e, c-C+E-e, d-D+E-e, f-F+E-e, ?_⟩
      simp only [Vec.mk.injEq]
      omega
  · rintro v ⟨a,b,c,d,e,f,k,rfl⟩
    refine ⟨2*e+k, ⟨a-e, b-e, c-e, d-e, f-e, ?_⟩, ?_⟩
    · simp [halfSum]
      omega
    · intro j hj
      exact (coord hj).symm
  · intro n hn
    constructor
    · rintro ⟨v, _, h⟩
      have e : n*v.e = 2 := coord h
      have pos : 1 ≤ v.e := by
        by_contra hle
        nlinarith [show v.e ≤ 0 by omega]
      have : n ≤ 2 := by nlinarith
      omega
    · rintro (rfl|rfl)
      · exact ⟨diagonal, ⟨0,0,0,0,1,0,0,rfl⟩, ⟨0,0,0,0,0,rfl⟩⟩
      · exact ⟨halfSum 1, ⟨0,0,0,0,0,0,1,rfl⟩, ⟨1,1,1,1,1,rfl⟩⟩
