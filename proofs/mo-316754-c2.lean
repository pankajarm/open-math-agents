import OMAStatements.S_mo_316754_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_316754_c2

namespace SpinPair

private noncomputable def third (q : Q) : V :=
  let (a,b,c,d) := q
  (2*(b*d+a*c), 2*(c*d-a*b), a^2-b^2-c^2+d^2)

private noncomputable def cross (x y : V) : V :=
  (x.2.1*y.2.2-x.2.2*y.2.1, x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)

private lemma norm (p : Q) (h : inner p p = 1) :
    dot (point p) (point p) = 1 ∧ dot (axis p) (axis p) = 1 ∧ dot (third p) (third p) = 1 := by
  have hn : inner p p ^ 2 = 1 := by rw [h,one_pow]
  refine ⟨Eq.trans ?_ hn,Eq.trans ?_ hn,Eq.trans ?_ hn⟩ <;>
    simp only [inner,dot,point,axis,third] <;> ring

private lemma oriented (p : Q) (h : inner p p = 1) : cross (point p) (axis p) = third p := by
  have s (x : ℝ) : inner p p * x = x := by rw [h,one_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> apply Eq.trans _ (s _) <;>
    simp only [inner,point,axis,cross,third] <;> ring

set_option maxHeartbeats 1400000 in
private lemma traceEq (p q : Q) :
    dot (point q) (point p) + dot (axis q) (axis p) + dot (third q) (third p) =
      4 * inner q p ^ 2 - inner p p * inner q q := by
  simp only [inner,dot,point,axis,third]
  ring

private lemma same (p q : Q) (hp : inner p p = 1) (hq : inner q q = 1)
    (h : inner q p = 1) : q = p := by
  have hs : (q.1-p.1)^2 + (q.2.1-p.2.1)^2 + (q.2.2.1-p.2.2.1)^2 +
      (q.2.2.2-p.2.2.2)^2 = 0 := by
    unfold inner at hp hq h
    linear_combination hp + hq - 2*h
  have ha := sq_nonneg (q.1-p.1)
  have hb := sq_nonneg (q.2.1-p.2.1)
  have hc := sq_nonneg (q.2.2.1-p.2.2.1)
  have hd := sq_nonneg (q.2.2.2-p.2.2.2)
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith

end SpinPair

open SpinPair

theorem OMA.solution : type_of% @OMA.S_mo_316754_c2.main := by
  intro p hp
  obtain ⟨hx,hv,hz⟩ := norm p hp
  have neg (q) : inner q (anti p) = - inner q p := by unfold inner anti;dsimp;ring
  have ha : inner (anti p) (anti p) = 1 := by
    simpa [inner,anti] using hp
  refine ⟨hx,hv,?_,?_,ha,?_⟩
  · simp only [axis,point,dot]
    ring
  · intro h
    have h1 := neg p
    rw [h,hp] at h1
    linarith
  intro q hq
  constructor
  · rintro ⟨ex,ev⟩
    have ez : third q = third p := by rw [← oriented p hp,← oriented q hq,ex,ev]
    have ht := traceEq p q
    rw [ex,ev,ez,hx,hv,hz,hp,hq] at ht
    have hb : (inner q p - 1) * (inner q p + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hb with h|h
    · exact Or.inl (same p q hp hq (sub_eq_zero.mp h))
    · exact Or.inr (same (anti p) q ha hq (by rw [neg]; linarith))
  · rintro (rfl|rfl)
    · exact ⟨rfl,rfl⟩
    · simp [point,axis,anti]
