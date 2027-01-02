import OMAStatements.S_mo_424658_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

open OMA.S_mo_424658_c2

private theorem square_sum {A : Type} [CommRing A] (h : (1:A) + 1 = 0)
    {n : Nat} (f : Fin n → A) (s : Finset (Fin n)) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = ∑ i ∈ s, f i * f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have z := congrArg (fun x : A => x * f a * (∑ i ∈ s, f i)) h
    simp only [add_mul, one_mul, zero_mul] at z
    calc
      _ = f a * f a + (∑ i ∈ s, f i) * (∑ i ∈ s, f i) +
        (f a * (∑ i ∈ s, f i) + f a * (∑ i ∈ s, f i)) := by ring
      _ = _ := by rw [z, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_424658_c2.main := by
  intro A _ h n M
  have coeff : restricted M → ∀ i j, M i j * M i j = M i j := by
    intro r i j
    have u := r (fun k => if k = j then 1 else 0) i
    simpa [act, mul_ite, ite_mul] using u.symm
  constructor
  · refine ⟨coeff, ?_⟩
    intro c v i
    unfold act
    rw [square_sum h]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (M i j * M i j) * (v j * v j) := by rw [c i j]
      _ = _ := by ring
  · intro r conn K _ _ ev e v
    have entry : ∀ i j, M i j = if i = j then 1 else 0 := by
      intro i j
      have y := e i j
      rcases conn (M i j) (coeff r i j) with z | z <;>
        rw [z] at y ⊢ <;> by_cases hij : i = j <;> simp [hij] at y ⊢
    funext i
    simp [act, entry, ite_mul]
