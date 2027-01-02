import OMAStatements.S_arxiv_2212_10781_c2
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2212_10781_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_10781_c2.main := by
  intro R _ _ x y L xy hL
  have hx : ∀ r : R, x * (y * r) = r := by
    intro r
    rw [← mul_assoc,xy,one_mul]
  have hy : ∀ r : R, y * (x * r) = r := by
    intro r
    rw [← mul_assoc,mul_comm y x,xy,one_mul]
  constructor
  · intro b f k
    cases b <;> apply Prod.ext <;>
      simp [act,hx,hy,mul_add,mul_sub]
  have support : ∀ (v : R × R) (n : ℕ) (b : Bool),
      (∀ k, L < k → word L x y v b n k = (0,0)) ∧
      (∀ k, 0 < k → (if b then (word L x y v b n k).2 else
        (word L x y v b n k).1) = 0) := by
    intro v n
    induction n with
    | zero =>
      intro b
      constructor <;> intro k h <;> simp [word,show k ≠ 0 by omega]
    | succ n ih =>
      intro b
      cases b with
      | false =>
        obtain ⟨bound,thin⟩ := ih true
        constructor
        · intro k h
          have a : (word L x y v true n (k-L)).2 = 0 := thin _ (by omega)
          have c : (word L x y v true n (k+L)).2 = 0 := thin _ (by omega)
          simp [word,act,bound k h,a,c]
        · intro k h
          simpa [word,act] using thin k h
      | true =>
        obtain ⟨bound,thin⟩ := ih false
        constructor
        · intro k h
          have a : (word L x y v false n (k-L)).1 = 0 := thin _ (by omega)
          have c : (word L x y v false n (k+L)).1 = 0 := thin _ (by omega)
          simp [word,act,bound k h,a,c]
        · intro k h
          have a : (word L x y v false n k).1 = 0 := thin k h
          simp [word,act,a]
  intro D
  constructor
  · intro h
    by_contra! e
    have a := h false 1 (0,1) L e
    simp [word,act,show L ≠ 0 by omega,show L+L ≠ 0 by omega] at a
  · intro e b n v k h
    exact (support v n b).1 k (by omega)
