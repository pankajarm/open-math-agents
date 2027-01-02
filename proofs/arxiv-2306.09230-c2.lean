import OMAStatements.S_arxiv_2306_09230_c2
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2306_09230_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09230_c2.main := by
  intro b _
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨a,l,_,e⟩
      have hb : 10 ∣ b := ⟨18*a+3*(b*l)-7151*b, by linarith⟩
      obtain ⟨k,rfl⟩ := hb
      refine ⟨3*a+5*(k*l)-11918*k, ?_⟩
      linarith
    · rintro ⟨k,rfl⟩
      exact ⟨9*k,2381,by decide,by ring⟩
  · constructor
    · rintro ⟨a,l,_,e⟩
      have hb : 31 ∣ b := ⟨72*a+12*(b*l)-81641*b, by linarith⟩
      exact hb
    · rintro ⟨k,rfl⟩
      exact ⟨28*k,6798,by decide,by ring⟩
  · constructor
    · rintro ⟨a,l,_,e⟩
      have hb : 8 ∣ b := ⟨6*a+1*(b*l)-19013*b, by linarith⟩
      obtain ⟨k,rfl⟩ := hb
      refine ⟨3*a+4*(k*l)-76052*k, ?_⟩
      linarith
    · rintro ⟨k,rfl⟩
      exact ⟨3*k,19012,by decide,by ring⟩
  · constructor
    · rintro ⟨a,l,_,e⟩
      have hb : 11 ∣ b := ⟨36*a+6*(b*l)-276313*b, by linarith⟩
      exact hb
    · rintro ⟨k,rfl⟩
      exact ⟨4*k,46050,by decide,by ring⟩

