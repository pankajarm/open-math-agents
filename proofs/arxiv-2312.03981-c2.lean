import OMAStatements.S_arxiv_2312_03981_c2
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

open OMA.S_arxiv_2312_03981_c2

open Subgroup

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_03981_c2.main := by
  intro G W _ _ n t σ a commute acts faith gens H
  have inj : Function.Injective a := by
    intro v w h
    apply faith
    intro i
    rw [acts,acts,h]
  letI : Fintype W := Fintype.ofInjective a inj
  have card : Nat.card W ≤ (4*n)^(2*n) := by
    have count := Fintype.card_le_of_injective a inj
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_bool,Fintype.card_fin,← Nat.mul_assoc] using count
  have gen (K : Subgroup G) (ht : ∀ i, t i ∈ K) (hs : ∀ w, σ w ∈ K) : K = ⊤ := by
    apply top_unique
    rw [←gens]
    apply (Subgroup.closure_le _).mpr
    rintro x (⟨i,rfl⟩|⟨w,rfl⟩)
    · exact ht i
    · exact hs w
  have ht (i) : t i ∈ H := subset_closure ⟨i,rfl⟩
  have sym : σ.range ≤ normalizer (H : Set G) := by
    apply (Subgroup.le_normalizer_closure_iff).mpr
    rintro x ⟨w,rfl⟩ y ⟨i,rfl⟩
    rw [acts]
    split
    · exact H.inv_mem (ht _)
    · exact ht _
  have normal : H.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    exact gen _ (fun i => H.le_normalizer (ht i)) (fun w => sym ⟨w,rfl⟩)
  have abelian : IsMulCommutative H := by
    apply Subgroup.isMulCommutative_closure
    rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩
    exact commute i j
  let q := QuotientGroup.mk' H
  let f := q.comp σ
  have covers : f.range.comap q = ⊤ := by
    apply gen
    · intro i
      change q (t i) ∈ f.range
      have eq : q (t i) = 1 := (QuotientGroup.eq_one_iff _).mpr (ht i)
      rw [eq]
      exact f.range.one_mem
    · intro w
      exact ⟨w,rfl⟩
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H y
    have : x ∈ f.range.comap q := by rw [covers]; trivial
    exact this
  letI : Finite (G ⧸ H) := Finite.of_surjective f onto
  exact ⟨normal,abelian,Subgroup.finiteIndex_of_finite_quotient,
    (Nat.card_le_card_of_surjective f onto).trans card⟩
