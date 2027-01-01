import OMAStatements.S_mo_499494_c2
import Mathlib.Tactic.Ring

open OMA.S_mo_499494_c2

theorem OMA.solution : type_of% @OMA.S_mo_499494_c2.main := by
  intro p R _ u
  have lin (z : R × R) : linF p u (linV p u z) = p • z ∧ linV p u (linF p u z) = p • z := by
    rcases z with ⟨x,y⟩
    simp [linF,linV,nsmul_eq_mul]
    <;> ring
  refine ⟨lin,?_,?_⟩
  · intro σ F V
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro ⟨x,y⟩ ⟨a,b⟩
      simp [F,V,frob,versch,linF,linV]
      <;> ring_nf <;> simp
    · rintro a ⟨x,y⟩
      simp [F,V,frob,versch,linF,linV]
      <;> ring_nf <;> simp
    · intro z
      constructor
      · simpa [F,V,frob,versch] using (lin z).1
      · simp only [V,F,versch,frob,(lin (σ z.1,σ z.2)).2]
        rcases z with ⟨x,y⟩
        simp [nsmul_eq_mul]
    · rintro ⟨x,y⟩
      constructor
      · rintro ⟨⟨a,b⟩,h⟩
        simp only [F,frob,linF,Prod.mk.injEq] at h
        refine ⟨σ b,?_⟩
        rw [← h.1,← h.2]
        ring
      · rintro ⟨a,ha⟩
        refine ⟨(σ.symm y,σ.symm a),?_⟩
        simp [F,frob,linF,← ha]
    · intro hu
      rintro ⟨x,y⟩
      simp [F,frob,linF,hu,nsmul_eq_mul]
  · intro hp
    refine ⟨?_,?_,?_⟩
    · rintro ⟨x,y⟩
      refine ⟨?_,⟨?_,?_⟩⟩
      · simp [linF,hp]
        exact fun h => by simp [h]
      · rintro ⟨z,h⟩
        simpa [linV,hp] using (congrArg Prod.fst h).symm
      · intro h
        exact ⟨(y,0),by simpa [linV,hp] using h.symm⟩
    · rintro ⟨x,y⟩
      refine ⟨by simp [linV,hp,sub_eq_zero],⟨?_,?_⟩⟩
      · rintro ⟨⟨a,b⟩,h⟩
        simp [linF,hp] at h
        rw [← h.1,← h.2]
      · intro h
        exact ⟨(y,0),by simpa [linF] using h.symm⟩
    · constructor
      · intro h
        simpa [linF] using congrArg Prod.snd (h (1,0))
      · intro hu z
        simp [linF,hu,hp]
