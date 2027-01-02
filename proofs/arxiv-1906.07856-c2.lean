import OMAStatements.S_arxiv_1906_07856_c2
import Mathlib.Tactic.Convert
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_1906_07856_c2

open Finset

private theorem prodCong {R V : Type} [CommRing R] (Q : R)
    (f g : V → R) (s : Finset V) (h : ∀ i ∈ s, Q ∣ f i - g i) :
    Q ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have tail := ih (fun i hi => h i (mem_insert_of_mem hi))
    have head := h a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha]
    have e := dvd_add (dvd_mul_of_dvd_left head (∏ i ∈ s, f i))
      (dvd_mul_of_dvd_right tail (g a))
    convert e using 1
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_07856_c2.main := by
  intro R C V inst Q states vertices edge D P H localEq A B E
  have h : Q ∣ A - B*E := by
    unfold A B glue E
    rw [sum_mul, ← sum_sub_distrib]
    apply Finset.dvd_sum
    intro c hc
    have eq := prodCong Q (D c) (fun i => P c i * H i) vertices (localEq c hc)
    rw [prod_mul_distrib] at eq
    rw [mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right eq _
  refine ⟨h, ?_⟩
  rintro ⟨u,hu⟩ Z
  constructor
  · intro hz
    have d := dvd_sub hz h
    have e := dvd_sub (dvd_mul_of_dvd_left d u) (dvd_mul_of_dvd_left hu (B-Z))
    convert e using 1
    ring
  · intro hz
    have e := dvd_add h (dvd_mul_of_dvd_left hz E)
    convert e using 1
    ring
