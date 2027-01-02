import OMAStatements.S_mo_224652_c2
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.MvPolynomial.Basic

open PrimeSpectrum OMA.S_mo_224652_c2

theorem OMA.solution : type_of% @OMA.S_mo_224652_c2.main := by
  intro k _ n d U ou nu W
  have om : IsOpen (marked k n d) := by
    exact isOpen_iInter_of_finite fun _ => isOpen_basicOpen
  have nm : (marked k n d).Nonempty := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, Set.mem_iInter.mpr ?_⟩
    intro ij
    apply (mem_basicOpen _ _).mpr
    change _ ∉ (⊥ : Ideal (Coeff k n d))
    rw [Submodule.mem_bot, sub_eq_zero]
    exact fun eq => ij.property (Sum.inr.inj (MvPolynomial.X_injective eq))
  have ir : IsIrreducible W :=
    ⟨nonempty_preirreducible_inter ou om nu nm,
      (IrreducibleSpace.isIrreducible_univ _).2.open_subset
        (ou.inter om) (Set.subset_univ _)⟩
  refine ⟨ir, ?_⟩
  intro M _ π hπ
  have im := ir.image π hπ
  refine ⟨im, ?_⟩
  intro fam
  have den : Dense (π '' W) := by
    intro x
    by_cases hx : x ∈ π '' W
    · exact subset_closure hx
    obtain ⟨D,inst,dom,f,V,hf,⟨t,rfl⟩,ov,nv,maps⟩ := fam x hx
    have incl : V ⊆ f ⁻¹' closure (π '' W) :=
      fun _ h => subset_closure (maps h)
    exact closure_minimal incl (isClosed_closure.preimage hf) (ov.dense nv t)
  refine ⟨den, (irreducibleSpace_def M).mpr ?_⟩
  change IsIrreducible (Set.univ : Set M)
  rw [← den.closure_eq]
  exact im.closure
