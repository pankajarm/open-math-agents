import OMAStatements.S_mo_293570
import Mathlib

namespace OMA_H_S
open OMA.S_mo_293570
open scoped TensorProduct
open Coalgebra

variable {k A I : Type} [Field k] [Ring A] [Bialgebra k A] [Fintype I] [DecidableEq I]

def mat (g h x : I → A) (a b : Idx I) : A :=
  if a.1 = b.1 then
    (match a.2, b.2 with
     | false, false => g a.1.2
     | false, true => x a.1.2
     | true, false => 0
     | true, true => h a.1.2)
  else 0

lemma mat_comm (g h x : I → A) (i j l n : Idx I) :
    mat g h x (braid i j).1 l * mat g h x (braid i j).2 n =
    mat g h x i (braid l n).1 * mat g h x j (braid l n).2 := by
  obtain ⟨⟨a, i1⟩, i2⟩ := i
  obtain ⟨⟨b, j1⟩, j2⟩ := j
  obtain ⟨⟨c, l1⟩, l2⟩ := l
  obtain ⟨⟨d, n1⟩, n2⟩ := n
  have key : ∀ (s t u v : Bool × I) (p q r w : Bool), s = u → t = v →
      mat g h x (s,p) (u,q) * mat g h x (t,r) (v,w) = mat g h x (s,p) (u,q) * mat g h x (t,r) (v,w) :=
    fun _ _ _ _ _ _ _ _ _ _ => rfl
  simp only [braid, mat, Prod.mk.injEq]
  by_cases h1 : b = c <;> by_cases h2 : i1 = l1 <;> by_cases h3 : a = d <;> by_cases h4 : j1 = n1 <;>
    simp [h1, h2, h3, h4]

lemma mat_comul (g h x : I → A)
    (hg : ∀ i, comul (R := k) (g i) = g i ⊗ₜ[k] g i ∧ counit (R := k) (g i) = 1)
    (hh : ∀ i, comul (R := k) (h i) = h i ⊗ₜ[k] h i ∧ counit (R := k) (h i) = 1)
    (hx : ∀ i, comul (R := k) (x i) = g i ⊗ₜ[k] x i + x i ⊗ₜ[k] h i ∧
        counit (R := k) (x i) = 0) (i j : Idx I) :
    comul (R := k) (mat g h x i j) =
      ∑ l : Idx I, mat g h x i l ⊗ₜ[k] mat g h x l j ∧
    counit (R := k) (mat g h x i j) = if i = j then 1 else 0 := by
  obtain ⟨a, p⟩ := i
  obtain ⟨b, q⟩ := j
  have hs : ∑ l : Idx I, mat g h x (a,p) l ⊗ₜ[k] mat g h x l (b,q) =
      mat g h x (a,p) (a,false) ⊗ₜ[k] mat g h x (a,false) (b,q) +
      mat g h x (a,p) (a,true) ⊗ₜ[k] mat g h x (a,true) (b,q) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · rw [Fintype.sum_bool, add_comm]
    · intro c _ hc
      apply Finset.sum_eq_zero
      intro r _
      have : mat g h x (a,p) (c,r) = 0 := by
        simp [mat, Ne.symm hc]
      rw [this, TensorProduct.zero_tmul]
    · simp
  rw [hs]
  by_cases hab : a = b
  · subst hab
    cases p <;> cases q <;> simp [mat, (hg _).1, (hg _).2, (hh _).1, (hh _).2, (hx _).1, (hx _).2]
  · simp [mat, hab]

end OMA_H_S

open OMA.S_mo_293570 OMA_H_S in
open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_293570.main := by
  intro k A I _ _ _ _ _ g h x hg hh hx hgen
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rfl
  · intro t
    rfl
  · let f : FreeAlgebra k (Idx I × Idx I) →ₐ[k] A :=
      FreeAlgebra.lift k (fun z => mat g h x z.1 z.2)
    have hf : ∀ ⦃p q⦄, rtt k I p q → f p = f q := by
      rintro p q ⟨i, j, l, n, rfl, rfl⟩
      simp only [f, map_mul, FreeAlgebra.lift_ι_apply]
      exact mat_comm g h x i j l n
    let φ : RingQuot (rtt k I) →ₐ[k] A := RingQuot.liftAlgHom k ⟨f, hf⟩
    have he : ∀ i j, φ (entry k i j) = mat g h x i j := by
      intro i j
      simp only [φ, entry, RingQuot.liftAlgHom_mkAlgHom_apply, f, FreeAlgebra.lift_ι_apply]
    refine ⟨φ, ?_, ?_⟩
    · have : Algebra.adjoin k (Set.range g ∪ Set.range h ∪ Set.range x) ≤ φ.range := by
        apply Algebra.adjoin_le
        rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact ⟨entry k ((true,i),false) ((true,i),false), (he _ _).trans (by simp [mat])⟩
        · exact ⟨entry k ((true,i),true) ((true,i),true), (he _ _).trans (by simp [mat])⟩
        · exact ⟨entry k ((true,i),false) ((true,i),true), (he _ _).trans (by simp [mat])⟩
      rw [hgen] at this
      intro a
      exact this (Algebra.mem_top : a ∈ ⊤)
    · intro i j
      simp only [he]
      exact mat_comul g h x hg hh hx i j
