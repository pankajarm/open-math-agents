import OMAStatements.S_mo_479371_c2
import Mathlib.RingTheory.Etale.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

open OMA.S_mo_479371_c2
open scoped TensorProduct

private lemma normalized_boundaries {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (P : Algebra.Extension.{0} R S) :
    (LinearMap.ker (face₁ P)).map (face₀ P) = LinearMap.range P.cotangentComplex := by
  have diff (w : P.Ring →₀ S) :
      face₀ P w - face₁ P w ∈ LinearMap.range P.cotangentComplex := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add,map_add,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | single f a =>
      rw [face₀,face₁,Finsupp.linearCombination_single,Finsupp.linearCombination_single,
        ← smul_sub]
      apply Submodule.smul_mem
      have h : f - P.σ (algebraMap P.Ring S f) ∈ P.ker := by
        rw [RingHom.mem_ker,map_sub,P.algebraMap_σ,sub_self]
      refine ⟨Algebra.Extension.Cotangent.mk ⟨_,h⟩,?_⟩
      rw [Algebra.Extension.cotangentComplex_mk]
      dsimp only
      rw [map_sub,TensorProduct.tmul_sub]
  apply le_antisymm
  · rintro y ⟨w,hw,rfl⟩
    simpa only [LinearMap.mem_ker.mp hw,sub_zero] using diff w
  · rintro y ⟨x,rfl⟩
    obtain ⟨f,rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
    have hf : algebraMap P.Ring S f.val = 0 := f.property
    refine ⟨Finsupp.single f.val 1 - Finsupp.single 0 1, ?_, ?_⟩
    · apply LinearMap.mem_ker.mpr
      simp [face₁,hf]
    · rw [Algebra.Extension.cotangentComplex_mk]
      simp [face₀]

theorem OMA.solution : type_of% @OMA.S_mo_479371_c2.main := by
  intro R S _ _ _ P
  have bd := normalized_boundaries P
  have k := bd.trans P.exact_cotangentComplex_toKaehler.linearMap_ker_eq.symm
  have surj : Function.Surjective P.cotangentComplex ↔
      Subsingleton (KaehlerDifferential R S) := by
    rw [LinearMap.surjective_iff_eq_zero_of_exact P.exact_cotangentComplex_toKaehler]
    constructor
    · intro h
      refine ⟨?_⟩
      intro a b
      obtain ⟨x,rfl⟩ := P.toKaehler_surjective a
      obtain ⟨y,rfl⟩ := P.toKaehler_surjective b
      rw [h]
      rfl
    · intro h
      exact LinearMap.ext fun _ => h.elim _ _
  have et : Function.Bijective P.cotangentComplex ↔ Algebra.FormallyEtale R S := by
    rw [Function.Bijective,← P.subsingleton_h1Cotangent,surj,Algebra.formallyEtale_iff]
    exact and_comm
  exact ⟨bd,⟨(Submodule.quotEquivOfEq _ _ k).trans
    (P.toKaehler.quotKerEquivOfSurjective P.toKaehler_surjective)⟩,
    et.trans Algebra.FormallyEtale.iff_comp_bijective,
    (Algebra.etale_iff R S).trans (and_congr_left' et.symm)⟩
