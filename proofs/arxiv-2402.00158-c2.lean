import OMAStatements.S_arxiv_2402_00158_c2
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2402_00158_c2

variable {K : Type} [Field K]

private lemma irr : irreducibleXY K := by
  intro P add mul xp yp h
  obtain ⟨⟨a,b,c⟩,hne,hv⟩ := h
  have bottom : ∃ d : K, d ≠ 0 ∧ P (0,0,d) := by
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        exact ⟨c, fun hc => hne (by rw [hc]; rfl), hv⟩
      exact ⟨b,hb,xp _ hv⟩
    exact ⟨a,ha,xp _ (xp _ hv)⟩
  obtain ⟨d,hd,hp⟩ := bottom
  have e₂ : P (0,0,1) := by simpa [scale,hd] using mul d⁻¹ _ hp
  have e₁ : P (0,1,0) := by simpa [Y] using yp _ e₂
  have e₀ : P (1,0,0) := by simpa [scale,Y] using mul (-1) _ (yp _ e₁)
  rintro ⟨x,y,z⟩
  simpa [scale] using add _ _ (add _ _ (mul x _ e₀) (mul y _ e₁)) (mul z _ e₂)

private lemma negfix (h : (2 : K) ≠ 0) (x : K) : -x = x ↔ x = 0 := by
  constructor
  · intro hx
    exact (mul_eq_zero.mp (show 2*x = 0 by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp hx)).resolve_left h
  · intro hx
    simp [hx]

private lemma orbitVal (p : V K) : orbit p = (-p.2.2,p.1,p.2.1) := by
  simp [orbit,X,Y,scale]

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_00158_c2.main := by
  intro K _ h
  refine ⟨?_, ?_, ?_, ?_, irr, ?_, ⟨?_, ?_⟩, ?_⟩
  · constructor <;> intros <;> simp [X,scale]
  · constructor <;> intros <;> simp [Y,scale,add_comm]
  · constructor <;> intros <;> simp [S,scale,add_comm]
  · rintro ⟨a,b,c⟩
    simp [X,Y,S,fixedPart,scale,negfix h]
    <;> ring
  · constructor <;> intros <;> simp [orbitVal,scale,add_comm]
  · rintro ⟨a,b,c⟩ ⟨x,y,z⟩ he
    simp [orbitVal] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    rfl
  · rintro ⟨a,b,c⟩
    exact ⟨(b,c,-a), by simp [orbitVal]⟩
  · intro p
    simp [orbitVal,grX,grY,xMul,yMul,involution,S,X,Y,fixedPart]
