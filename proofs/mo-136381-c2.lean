import OMAStatements.S_mo_136381_c2
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_mo_136381_c2

theorem OMA.solution : type_of% @OMA.S_mo_136381_c2.main := by
  intro m hm K _
  have char (V : Type) [AddCommGroup V] [Module K V] [Nontrivial V]
      (P : W m → V →ₗ[K] V) (h : coacts P) :
      simple P ↔ (∃! i, pureWt P i) ∧
        ∀ v : V, v ≠ 0 → ∀ u, ∃ a : K, a • v = u := by
    constructor
    · intro hs
      obtain ⟨x,hx⟩ := exists_ne (0 : V)
      have somei : ∃ i, P i x ≠ 0 := by
        by_contra! he
        apply hx
        rw [← h.1 x]
        simp [he]
      obtain ⟨i,hi⟩ := somei
      have top : LinearMap.range (P i) = ⊤ := by
        rcases hs (LinearMap.range (P i)) (by
          intro j v hv
          obtain ⟨u,rfl⟩ := hv
          rw [h.2]
          split
          · exact ⟨u,rfl⟩
          · exact Submodule.zero_mem _) with z|z
        · have hx' : P i x ∈ LinearMap.range (P i) := ⟨x,rfl⟩
          rw [z, Submodule.mem_bot] at hx'
          contradiction
        · exact z
      have hw : pureWt P i := by
        intro j v
        have hv : v ∈ LinearMap.range (P i) := by rw [top]; trivial
        obtain ⟨u,rfl⟩ := hv
        exact h.2 j i u
      constructor
      · refine ⟨i,hw,?_⟩
        intro j hj
        by_contra ne
        have h1 := hw j x
        rw [hj j x,if_pos rfl,if_neg ne] at h1
        exact hx h1
      · intro v hv u
        let L := Submodule.span K ({v} : Set V)
        have vl : v ∈ L := Submodule.subset_span (by simp)
        rcases hs L (by
          intro j w z
          rw [hw]
          split
          · exact z
          · exact L.zero_mem) with z|z
        · rw [z,Submodule.mem_bot] at vl
          contradiction
        · have ul : u ∈ L := by rw [z]; trivial
          exact Submodule.mem_span_singleton.mp ul
    · rintro ⟨_,gen⟩ U _
      by_cases z : ∃ u ∈ U, u ≠ (0:V)
      · obtain ⟨u,hu,ne⟩ := z
        right
        apply top_unique
        intro v _
        obtain ⟨a,rfl⟩ := gen u ne v
        exact U.smul_mem a hu
      · left
        apply bot_unique
        intro v hv
        rw [Submodule.mem_bot]
        by_contra he
        exact z ⟨v,hv,he⟩
  refine ⟨char,?_⟩
  intro i
  constructor
  · let P : W m → K →ₗ[K] K := fun j => if j=i then LinearMap.id else 0
    have hw : pureWt P i := by
      intro j x
      by_cases e : j=i <;> simp [P,e]
    unfold pureWt at hw
    have hc : coacts P := by
      constructor
      · intro x
        simp [hw, Finset.sum_ite_eq']
      · intro j k x
        by_cases e : k=i
        · subst k; simp [hw]
        · simp [hw,e]
    refine ⟨P,hc,(char K P hc).mpr ⟨⟨i,hw,?_⟩,?_⟩,hw⟩
    · intro j hj
      by_contra ne
      have h1 := hw j 1
      rw [hj j 1,if_pos rfl, if_neg ne] at h1
      exact one_ne_zero h1
    · intro v hv u
      exact ⟨u/v,div_mul_cancel₀ _ hv⟩
  · have cp : m.Coprime (m+1) := by
      rw [Nat.add_comm,Nat.coprime_add_self_right]
      exact Nat.coprime_one_right _
    let n := Nat.chineseRemainder cp i.1.val i.2.val
    exact ⟨n.val,Nat.chineseRemainder_lt_mul cp _ _ hm.ne' (Nat.succ_ne_zero m),
      Eq.trans n.property.1 (Nat.mod_eq_of_lt i.1.isLt),
      Eq.trans n.property.2 (Nat.mod_eq_of_lt i.2.isLt)⟩
