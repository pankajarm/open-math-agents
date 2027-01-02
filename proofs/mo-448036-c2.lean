import OMAStatements.S_mo_448036_c2
import Mathlib

namespace P448036
open OMA.S_mo_448036_c2 Polynomial

lemma top_dichotomy (K : Type) [Field K] [Countable K] [TopologicalSpace K] [IsTopologicalRing K]
    [LocallyCompactSpace K] : DiscreteTopology K ∨ IndiscreteTopology K := by
  have hcl (x : K) : closure ({x} : Set K) = (fun y => x + y) '' closure {0} := by
    have := (Homeomorph.addLeft x).image_closure {0}
    simpa using this.symm
  rcases Ideal.eq_bot_or_top (Ideal.closure (⊥ : Ideal K)) with h | h
  · left
    have h0 : closure ({0} : Set K) = {0} := by
      have := congrArg (fun I : Ideal K => (I : Set K)) h
      simpa [Ideal.coe_closure] using this
    have : T1Space K := ⟨fun x => by
      rw [← closure_eq_iff_isClosed, hcl, h0]; simp⟩
    have hU : ⋃ x : K, ({x} : Set K) = Set.univ := Set.iUnion_of_singleton K
    obtain ⟨x, hx⟩ := nonempty_interior_of_iUnion_of_closed (fun x : K => isClosed_singleton) hU
    have hxo : IsOpen ({x} : Set K) := by
      obtain ⟨y, hy⟩ := hx
      have : y = x := Set.mem_singleton_iff.1 (interior_subset hy)
      subst this
      have e : interior ({y} : Set K) = {y} :=
        Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.2 hy)
      rw [← e]; exact isOpen_interior
    refine discreteTopology_of_isOpen_singleton_zero ?_
    have := (Homeomorph.addLeft (-x)).isOpenMap _ hxo
    simpa using this
  · right
    have h0 : closure ({0} : Set K) = Set.univ := by
      have := congrArg (fun I : Ideal K => (I : Set K)) h
      simpa [Ideal.coe_closure] using this
    refine ⟨TopologicalSpace.ext_iff.2 fun U => ?_⟩
    refine ⟨fun hU => ?_, fun hU => ?_⟩
    · rw [TopologicalSpace.isOpen_top_iff]
      rcases U.eq_empty_or_nonempty with h1 | ⟨y, hy⟩
      · exact Or.inl h1
      · refine Or.inr (Set.eq_univ_of_forall fun x => ?_)
        have : y ∈ closure ({x} : Set K) := by rw [hcl, h0]; exact ⟨y - x, trivial, by ring⟩
        obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 this U hU hy
        rw [Set.mem_singleton_iff.1 hz'] at hz; exact hz
    · rw [TopologicalSpace.isOpen_top_iff] at hU
      rcases hU with rfl | rfl
      · exact isOpen_empty
      · exact isOpen_univ

lemma count_ext (F K : Type) [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [Countable F] : Countable K :=
  (Module.finBasis F K).equivFun.injective.countable

lemma count_rat (Fq : Type) [Field Fq] [Finite Fq] : Countable (RatFunc Fq) := by
  have h1 : Countable Fq[X] := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Polynomial.cardinalMk_le_max).trans (max_le (Cardinal.mk_le_aleph0_iff.2 inferInstance) le_rfl)
  have : Function.Surjective (fun q : Fq[X] × Fq[X] =>
      algebraMap Fq[X] (RatFunc Fq) q.1 / algebraMap Fq[X] (RatFunc Fq) q.2) := fun z => by
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := Fq[X]) z
    exact ⟨(a, b), h⟩
  exact this.countable

lemma dedekind (A F K : Type) [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field K] [Algebra F K] [FiniteDimensional F K] [Algebra.IsSeparable F K] (hft : Algebra.FiniteType ℤ A)
    (hA : ¬ IsField A) : ∃ (D : Type) (_ : CommRing D) (_ : IsDedekindDomain D) (_ : Algebra D K),
        IsFractionRing D K ∧ Algebra.FiniteType ℤ D ∧ ¬ IsField D := by
  let _ : Algebra A K := ((algebraMap F K).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap A K) :=
    (algebraMap F K).injective.comp (IsFractionRing.injective A F)
  have h1 : IsDedekindDomain (integralClosure A K) := IsIntegralClosure.isDedekindDomain A F K _
  have h2 : Module.Finite A (integralClosure A K) := IsIntegralClosure.finite A F K _
  refine ⟨integralClosure A K, inferInstance, h1, inferInstance,
    integralClosure.isFractionRing_of_finite_extension F K, ?_, fun h => hA ?_⟩
  · exact Algebra.FiniteType.trans hft inferInstance
  · refine isField_of_isIntegral_of_isField (S := integralClosure A K) (fun a b hab => hinj ?_) h
    exact congrArg Subtype.val hab

end P448036

open P448036 in
theorem OMA.solution : type_of% @OMA.S_mo_448036_c2.main := by
  intro K _ hK
  rcases hK with hK | ⟨Fq, _, _, _, hfd, hsep⟩
  · have := count_ext ℚ K
    exact ⟨fun {_ _ _} => top_dichotomy K, dedekind ℤ ℚ K inferInstance Int.not_isField⟩
  · have := count_rat Fq
    have := count_ext (RatFunc Fq) K
    refine ⟨fun {_ _ _} => top_dichotomy K, dedekind (Polynomial Fq) (RatFunc Fq) K ?_ (Polynomial.not_isField Fq)⟩
    have : Module.Finite ℤ Fq := inferInstance
    exact Algebra.FiniteType.trans (S := Fq) inferInstance inferInstance
