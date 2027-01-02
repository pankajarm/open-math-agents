import OMAStatements.S_mo_280568_c2
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_280568_c2

variable {K : Type} [Field K]

private theorem test (O : Subring K) (w : V K) (h : ∀ i, w i ≠ 0)
    (M : I → I → K) :
    keeps O w M ↔ ∀ i j, M i j * w j / w i ∈ O := by
  classical
  constructor
  · intro hk i j
    let x : V K := fun a => if a=j then w j else 0
    have hx : lattice O w x := by
      intro a
      by_cases eq : a=j
      · subst a; simp [x,h j]
      simp [x,eq]
    simpa [x,act, mul_ite] using hk x hx i
  intro hm x hx i
  unfold act
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply O.sum_mem
  intro j _
  have eq : M i j*x j*(w i)⁻¹ = (M i j * w j / w i) * (x j / w j) := by
    have h' := h j
    have hi := h i
    field_simp
  rw [eq]
  exact O.mul_mem (hm _ _) (hx _)

private theorem acts (a b : I) (r : K) (x : V K) (i : I) :
    act (shear a b r) x i = x i + if i=a then r*x b else 0 := by
  by_cases eq : i=a
  · subst i; simp [act,shear, add_mul, ite_mul, Finset.sum_add_distrib, eq_comm]
  simp [act,shear,eq,ite_mul]

theorem OMA.solution : type_of% @OMA.S_mo_280568_c2.main := by
  intro K _ O t ht nt
  constructor
  · intro M
    have left : ∀ i, L t i ≠ 0 := by intro i; unfold L; split <;> simp [nt]
    have right : ∀ i, R t i ≠ 0 := by intro i; unfold R; split <;> simp [nt]
    rw [test O _ left,test O _ right]
    unfold param
    rw [← forall_and]
    apply forall_congr'
    intro i
    rw [← forall_and]
    apply forall_congr'
    intro j
    have a (x : K) (hx : x / t ∈ O) : x ∈ O := by
      simpa [nt] using O.mul_mem hx ht
    have b (x : K) (hx : x ∈ O) : x*t ∈ O := O.mul_mem hx ht
    specialize a (M i j)
    specialize b (M i j)
    by_cases i0 : i=0 <;> by_cases i3 : i=3 <;>
      by_cases j0 : j=0 <;> by_cases j3 : j=3 <;>
      simp only [L,R,i0,i3,j0,j3, if_true, if_false,
        true_and,and_true,false_and,and_false,false_or,or_false,true_or,or_true,
        div_one, mul_one, mul_div_cancel_right₀ _ nt, and_self] <;>
      grind
  intro p _ np ip U D
  have ne : (0:I) ≠ 3 := by decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y
    simp [Ω,U,D,acts,ne,Ne.symm ne]
    constructor <;> ring
  · intro i j
    by_cases d : i=j
    · subst j
      simp [U,shear, show ¬ (i=0 ∧ i=3) from fun h => ne (h.1.symm.trans h.2)]
    by_cases m : i=0 ∧ j=3
    · obtain ⟨rfl,rfl⟩ := m
      simp [U,shear,ne, mul_assoc,nt,np]
    simp [U,shear,d,m]
  · intro h
    apply ip
    have eq : (t*p)⁻¹*t = p⁻¹ := by field_simp
    simpa [U,shear,ne,eq,mul_assoc,nt] using h 0 3
  · intro i j
    by_cases d : i=j
    · subst j
      simp [D,shear, show ¬ (i=3 ∧ i=0) from fun h => ne (h.2.symm.trans h.1),
        show ¬ (i=0 ∧ i=3) from fun h => ne (h.1.symm.trans h.2)]
    by_cases m : i=3 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := m
      simp [D,shear,ne,Ne.symm ne,nt]
    simp [D,shear,d,m]
  intro h
  apply ip
  have eq : t/(t*p) = p⁻¹ := by field_simp
  simpa [D,shear,ne,Ne.symm ne,eq] using h 3 0
