import OMAStatements.S_mo_288764_c2
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_288764_c2 LinearMap
variable {U : Type} [Ring U] [Algebra ℂ U] {B : Subalgebra ℂ U}
  (χ ψ : B →ₐ[ℂ] ℂ)

private lemma qrule (u : U) (b : B) :
    (rel χ).mkQ (u*b.val) = χ b • (rel χ).mkQ u := by
  have h : u*b.val - χ b • u ∈ rel χ := Submodule.subset_span ⟨u,b,rfl⟩
  have h' : u*b.val - χ b • u ∈ (rel χ).mkQ.ker := by
    rw [Submodule.ker_mkQ]
    exact h
  simpa [map_sub, sub_eq_zero] using LinearMap.mem_ker.mp h'

private noncomputable def liftMap : Forms χ ψ →ₗ[ℂ] coind χ ψ where
  toFun h := ⟨h.compl₁₂ (rel χ).mkQ (rel ψ).mkQ, by
    intro u v b
    simp only [compl₁₂_apply, qrule, map_smul, LinearMap.smul_apply, smul_eq_mul, and_self]⟩
  map_add' := by intro f g; rfl
  map_smul' := by intro c f; rfl

private lemma desc (f : U →ₗ[ℂ] U →ₗ[ℂ] ℂ)
    (hf : ∀ u v (b : B), f (u*b.val) v = χ b * f u v) : rel χ ≤ f.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,b,rfl⟩
  apply LinearMap.mem_ker.mpr
  ext v
  simp [hf, smul_eq_mul]

private lemma bij : Function.Bijective (liftMap χ ψ) := by
  constructor
  · intro f g h
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨u,rfl⟩ := (rel χ).mkQ_surjective x
    obtain ⟨v,rfl⟩ := (rel ψ).mkQ_surjective y
    exact congrArg (fun F : coind χ ψ => F.val u v) h
  · rintro ⟨f,hf⟩
    have h₁ := desc χ f (fun u v b => (hf u v b).1)
    have h₂ := desc ψ f.flip (fun u v b => (hf v u b).2)
    refine ⟨f.liftQ₂ _ _ h₁ h₂, ?_⟩
    ext u v
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_288764_c2.main := by
  intro U hU alg B χ ψ X τ
  let e := LinearEquiv.ofBijective (liftMap χ ψ) (bij χ ψ)
  refine ⟨e, fun h => ⟨fun u v => rfl, ?_, ?_⟩⟩
  · constructor
    · rintro ⟨n,T,p,D,hp,hd⟩
      exact ⟨n,e.toLinearMap.comp T,p,D, congrArg e hp,hd⟩
    · rintro ⟨n,T,p,D,hp,hd⟩
      refine ⟨n,e.symm.toLinearMap.comp T,p,D, ?_, ?_⟩
      · exact e.symm_apply_eq.mpr hp
      have H (y : Fin n → ℂ) (u v : U) :
          values χ ψ (e.symm (T y)) u v = (T y).val u v :=
        congrArg (fun F : coind χ ψ => F.val u v) (e.apply_symm_apply (T y))
      intro x hx y u v
      simp only [comp_apply, LinearEquiv.coe_coe, H]
      exact hd x hx y u v
  · rintro ⟨n,T,p,D,rfl,hd⟩ t ht hτ
    let A := (D t).dualMap
    refine ⟨_, Module.End.finite_hasEigenvalue A, ?_⟩
    intro u v a b hu hv hne
    let L : Module.Dual ℂ (Fin n → ℂ) :=
      { toFun := fun y => values χ ψ (T y) u v
        map_add' := by intro x y; simp [values]
        map_smul' := by intro c x; simp [values] }
    have hL : L ≠ 0 := by
      intro h0
      exact hne (congrArg (fun f : Module.Dual ℂ (Fin n → ℂ) => f p) h0)
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := L)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hL⟩
    apply LinearMap.ext
    intro y
    change values χ ψ (T (D t y)) u v = (b-a) * values χ ψ (T y) u v
    rw [hd t ht, hτ]
    simp only [values, hu, hv, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
