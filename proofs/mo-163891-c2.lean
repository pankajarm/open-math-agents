import OMAStatements.S_mo_163891_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open OMA.S_mo_163891_c2

variable {n : ℕ} {R : Type} [CommRing R]

private lemma tensor (A : Mat n R) (h : linearCut A (minors A))
    (v : Vec n R) (i j k : Fin n) :
    A i k * act A v j = A j k * act A v i := by
  simp only [act, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, ← mul_assoc, sub_eq_zero.mp (h.2 i j k l)]

private lemma squareKills (A : Mat n R) (h : linearCut A (minors A)) (v : Vec n R) (i : Fin n) :
    act A (act A v) i = 0 := by
  change ∑ j, A i j * act A v j = 0
  simp_rw [fun j => tensor A h v i j j]
  rw [← Finset.sum_mul, h.1, zero_mul]

private lemma invLoop (A : Mat n R) (h : linearCut A (minors A)) (s : R) :
    Function.LeftInverse (loopMat A (-s)) (loopMat A s) := by
  intro v
  funext i
  have hact : act A (loopMat A s v) i = act A v i + s * act A (act A v) i := by
    change ∑ k, A i k * (v k + s * act A v k) =
      (∑ k, A i k * v k) + s * (∑ k, A i k * act A v k)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  change v i + s * act A v i + -s * act A (loopMat A s v) i = v i
  rw [hact, squareKills A h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_163891_c2.main := by
  intro n R _ A
  constructor
  · constructor
    · intro h
      refine ⟨h.1, ?_, ?_⟩
      · rintro u v x y (rfl : u = act A v) (rfl : x = act A y) i j
        change (∑ k, A i k * v k) * act A y j = (∑ k, A j k * v k) * act A y i
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_right_comm, tensor A h y, mul_right_comm]
      · intro u v hu
        change u = act A v at hu
        change 0 = act A u
        rw [hu]
        exact funext fun i => (squareKills A h v i).symm
    · rintro ⟨tr, hb, _⟩
      refine ⟨tr, ?_⟩
      intro i j k l
      let b (s : Fin n) : Vec n R := fun r => if r = s then 1 else 0
      have e (s : Fin n) : graph A (fun r => A r s) (b s) := by
        unfold graph
        funext r
        simp [act, b]
      exact sub_eq_zero.mpr (hb _ _ _ _ (e k) (e l) i j)
  · intro h s
    exact ⟨invLoop A h s, by simpa [Function.RightInverse] using invLoop A h (-s)⟩
