import OMAStatements.S_mo_152588_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_152588_c2

variable {K : Type} [Field K]

private theorem doubleTurn (i : K) (hi : i^2 = -1) (p : Point K) :
    turn i (turn i p) = negP p := by
  rcases p with _|⟨x,y⟩
  · rfl
  · simp only [turn,negP,neg_neg,← mul_assoc,← pow_two,hi,neg_one_mul]

private theorem preserves (i : K) (hi : i^2 = -1) (a : K) (P Q R : Point K)
    (h : adds a P Q R) : adds a (turn i P) (turn i Q) (turn i R) := by
  rcases P with _|⟨x,y⟩
  · exact congrArg (turn i) h
  rcases Q with _|⟨u,v⟩
  · exact congrArg (turn i) h
  rcases R with _|⟨z,w⟩
  · change u = x ∧ v = -y at h
    change -u = -x ∧ i*v = -(i*y)
    rw [h.1,h.2,mul_neg]
    exact ⟨rfl,rfl⟩
  · obtain ⟨m,hline,hz,hw⟩ := h
    refine ⟨-i*m,?_,?_,?_⟩
    · rcases hline with ⟨hne,hv⟩|⟨hu,hv,hy,ht⟩
      · left
        refine ⟨fun e => hne (neg_injective e),?_⟩
        rw [← mul_sub,hv]
        ring
      · right
        have hne : i ≠ 0 := by
          intro e
          rw [e] at hi
          simp at hi
        refine ⟨congrArg Neg.neg hu,congrArg (i*·) hv,mul_ne_zero hne hy,?_⟩
        calc
          2*(i*y)*(-i*m) = -(i^2)*((2*y)*m) := by ring
          _ = 3*(-x)^2+a := by rw [hi,ht]; ring
    · rw [hz,mul_pow,neg_sq,hi]
      ring
    · rw [hw]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_152588_c2.main := by
  intro K _ _ i hi
  refine ⟨rfl,?_,preserves i hi,?_,?_⟩
  · intro a P h
    rcases P with _|⟨x,y⟩
    · exact True.intro
    · change y^2 = x^3+a*x at h
      change (i*y)^2 = (-x)^3+a*(-x)
      rw [mul_pow,hi,h]
      ring
  · intro P
    refine ⟨doubleTurn i hi P,?_⟩
    rw [doubleTurn i hi,doubleTurn i hi]
    rcases P with _|⟨x,y⟩ <;> simp [negP]
  · refine ⟨some (2,4),?_,?_⟩
    · change (4:K)^2 = 2^3+4*2
      ring
    · rw [doubleTurn i hi]
      intro he
      have h : -(4:K) = 4 := congrArg Prod.snd (Option.some.inj he)
      have h8 : (8:K) = 0 := by
        calc
          (8:K) = 4+4 := by ring
          _ = 0 := by exact (neg_eq_iff_add_eq_zero.mp h)
      exact (show (8:K) ≠ 0 by norm_num) h8
