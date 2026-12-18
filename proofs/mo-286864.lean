import OMAStatements.S_mo_286864
import Mathlib
-- Credit: @pankajarm

namespace OMA.X241w3B
open OMA.S_mo_286864

theorem mul_zero' (A : F2Alg) (x : A.carrier) : A.mul x A.zero = A.zero := by
  have h := A.left_distrib x A.zero A.zero
  rw [A.zero_add, A.add_self] at h
  exact h

theorem part1 (A : F2Alg) (g : Auto A) : A.mul (entry A g) (entry A g) = A.zero := by
  have hg : times A (gen A) (gen A) = (A.zero, A.zero) := by
    show (A.mul A.zero A.zero, A.add (A.mul A.zero A.one) (A.mul A.one A.zero)) = _
    rw [mul_zero', A.mul_comm A.zero A.one, mul_zero', A.zero_add]
  have h := g.mul (gen A) (gen A)
  rw [hg, g.scalar] at h
  have h1 := congrArg Prod.fst h
  unfold times at h1
  exact h1.symm

theorem part2 (A B : F2Alg) (u : Map₂ A B) (g : Auto A) (h : Auto B)
    (H : ∀ x : D A, h.f (u.f x.1, u.f x.2) = (u.f (g.f x).1, u.f (g.f x).2)) :
    u.f (entry A g) = entry B h := by
  have := H (gen A)
  unfold gen at this
  rw [u.zero, u.one] at this
  unfold entry gen
  rw [this]

def fF (x : D dualF2Alg) : D dualF2Alg :=
  (dualF2Alg.add x.1 (dualF2Alg.mul x.2 dualEps), x.2)

def autE : Auto dualF2Alg where
  f := fF
  inv := fF
  left := by
    intro x
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  right := by
    intro x
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  scalar := by
    intro x
    obtain ⟨a, b⟩ := x
    cases a <;> cases b <;> rfl
  add := by
    intro x y
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
    obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases a' <;> cases b' <;> cases c' <;> cases d' <;> rfl
  mul := by
    intro x y
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
    obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
    cases a <;> cases b <;> cases c <;> cases d <;>
      cases a' <;> cases b' <;> cases c' <;> cases d' <;> rfl

theorem part3 : entry dualF2Alg autE ≠ dualF2Alg.zero := by
  intro h
  have := congrArg DualF2.c1 h
  exact Bool.noConfusion this

end OMA.X241w3B

theorem OMA.solution : type_of% @OMA.S_mo_286864.main :=
  ⟨OMA.X241w3B.part1, OMA.X241w3B.part2, ⟨OMA.X241w3B.autE, OMA.X241w3B.part3⟩⟩
