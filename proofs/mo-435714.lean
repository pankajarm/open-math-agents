import OMAStatements.S_mo_435714
import Mathlib

universe u w

open CategoryTheory CategoryTheory.Abelian in
theorem OMA.W297.pd {R : Type u} [Ring R] [IsArtinianRing R] [HasExt.{w} (ModuleCat.{u} R)]
    (n : ℕ) : ∀ M : ModuleCat.{u} R, Module.Finite R M →
      (∀ N : ModuleCat.{u} R, Module.Finite R N → ∀ i : ℕ, n + 1 ≤ i →
        Subsingleton (Ext.{w} M N i)) →
      HasProjectiveDimensionLT M (n + 1) := by
  induction n with
  | zero =>
    intro M hM H
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R M
    have hS := LinearMap.shortExact_shortComplexKer hg
    have hsub := H (ModuleCat.of R (LinearMap.ker g)) inferInstance 1 le_rfl
    obtain ⟨φ, hφ⟩ := Ext.covariant_sequence_exact₃ (X := M) hS
      (Ext.mk₀ (𝟙 M)) (zero_add 1) (Subsingleton.elim _ _)
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 φ
    rw [Ext.mk₀_comp_mk₀] at hφ
    have hs := (Ext.mk₀_bijective _ _).1 hφ
    have r : Retract M (ModuleCat.of R (Fin m → R)) := ⟨s, ModuleCat.ofHom g, hs⟩
    have : Projective M := r.projective
    infer_instance
  | succ n ih =>
    intro M hM H
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R M
    have hS := LinearMap.shortExact_shortComplexKer hg
    have hK : HasProjectiveDimensionLT (ModuleCat.of R (LinearMap.ker g)) (n + 1) := by
      apply ih _ inferInstance
      intro N hN i hi
      have key : ∀ x₁ : Ext.{w} (ModuleCat.of R (LinearMap.ker g)) N i, x₁ = 0 := by
        intro x₁
        have := H N hN (1 + i) (by omega)
        obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS N x₁ rfl
          (Subsingleton.elim _ _)
        rw [← hx₂, x₂.eq_zero_of_hasProjectiveDimensionLT 1 (by omega), Ext.comp_zero]
      exact ⟨fun a b => by rw [key a, key b]⟩
    have hF : HasProjectiveDimensionLT (ModuleCat.of R (Fin m → R)) (n + 1 + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 _ (by omega)
    exact hS.hasProjectiveDimensionLT_X₃ (n + 1) hK hF

open CategoryTheory CategoryTheory.Abelian in
theorem OMA.W297.retr {R : Type u} [Ring R] [HasExt.{w} (ModuleCat.{u} R)]
    {M : ModuleCat.{u} R} {S V : Type u} [AddCommGroup S] [Module R S] [AddCommGroup V]
    [Module R V] (s : S →ₗ[R] V) (p : V →ₗ[R] S) (hps : p ∘ₗ s = LinearMap.id) (i : ℕ)
    (hV : Subsingleton (Ext.{w} M (ModuleCat.of R V) i)) :
    Subsingleton (Ext.{w} M (ModuleCat.of R S) i) := by
  have key : ∀ e : Ext.{w} M (ModuleCat.of R S) i, e = 0 := by
    intro e
    have h1 : ModuleCat.ofHom s ≫ ModuleCat.ofHom p = 𝟙 (ModuleCat.of R S) := by
      rw [← ModuleCat.ofHom_comp, hps]; rfl
    have h2 : e = (e.comp (Ext.mk₀ (ModuleCat.ofHom s)) (add_zero i)).comp
        (Ext.mk₀ (ModuleCat.ofHom p)) (add_zero i) := by
      rw [Ext.comp_assoc _ _ _ (add_zero i) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀, h1,
        Ext.comp_mk₀_id]
    rw [h2, Subsingleton.elim (e.comp (Ext.mk₀ (ModuleCat.ofHom s)) (add_zero i)) 0,
      Ext.zero_comp]
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem OMA.W297.section {R : Type u} [Ring R] [IsArtinianRing R] (S : Type u)
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] :
    ∃ (s : S →ₗ[R] R ⧸ Module.jacobson R R) (p : R ⧸ Module.jacobson R R →ₗ[R] S),
      p ∘ₗ s = LinearMap.id := by
  have hV : IsSemisimpleModule R (R ⧸ Module.jacobson R R) :=
    (IsArtinian.isSemisimpleModule_iff_jacobson R _).mpr (Module.jacobson_quotient_jacobson R R)
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  have hsurj : Function.Surjective (LinearMap.toSpanSingleton R S x) :=
    IsSimpleModule.toSpanSingleton_surjective R hx
  have hle : Module.jacobson R R ≤ LinearMap.ker (LinearMap.toSpanSingleton R S x) :=
    sInf_le (LinearMap.isCoatom_ker_of_surjective hsurj)
  let p := (Module.jacobson R R).liftQ (LinearMap.toSpanSingleton R S x) hle
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨r, rfl⟩ := hsurj y
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  obtain ⟨q, hq⟩ := ComplementedLattice.exists_isCompl (LinearMap.ker p)
  let e1 := p.quotKerEquivOfSurjective hp
  let e2 := Submodule.quotientEquivOfIsCompl (LinearMap.ker p) q hq
  refine ⟨q.subtype ∘ₗ e2.toLinearMap ∘ₗ e1.symm.toLinearMap, p, ?_⟩
  ext y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq,
    Submodule.coe_subtype, LinearEquiv.coe_coe]
  have h3 := Submodule.mk_quotientEquivOfIsCompl_apply hq (e1.symm y)
  calc p (e2 (e1.symm y) : R ⧸ Module.jacobson R R)
      = e1 (Submodule.Quotient.mk (e2 (e1.symm y) : R ⧸ Module.jacobson R R)) := by
        rw [LinearMap.quotKerEquivOfSurjective_apply_mk]
    _ = y := by rw [h3]; simp

open CategoryTheory CategoryTheory.Abelian in
theorem OMA.W297.aux.{v} : type_of% @OMA.S_mo_435714.main.{v} := by
  intro R _ _ M hM H
  obtain ⟨k, hk⟩ := H (ModuleCat.of R (R ⧸ Module.jacobson R R)) inferInstance
  have hsimple : ∀ (S : Type v) [AddCommGroup S] [Module R S] [IsSimpleModule R S] (i : ℕ),
      k ≤ i → Subsingleton (Ext M (ModuleCat.of R S) i) := by
    intro S _ _ _ i hi
    obtain ⟨s, p, hps⟩ := OMA.W297.section (R := R) S
    exact OMA.W297.retr s p hps i (hk i hi)
  have hfl : ∀ (N : Type v) [AddCommGroup N] [Module R N], IsFiniteLength R N →
      ∀ i : ℕ, k ≤ i → Subsingleton (Ext M (ModuleCat.of R N) i) := by
    intro N _ _ hN
    induction hN with
    | @of_subsingleton N0 _ _ _ =>
      intro i hi
      have key : ∀ e : Ext M (ModuleCat.of R N0) i, e = 0 := by
        intro e
        have h0 : 𝟙 (ModuleCat.of R N0) = (0 : ModuleCat.of R N0 ⟶ ModuleCat.of R N0) := by
          ext x; exact Subsingleton.elim _ _
        rw [← Ext.comp_mk₀_id e, h0, Ext.mk₀_zero, Ext.comp_zero]
      exact ⟨fun a b => by rw [key a, key b]⟩
    | @of_simple_quotient N _ _ N' _ hN' ih =>
      intro i hi
      let S : ShortComplex (ModuleCat.{v} R) :=
        { f := ModuleCat.ofHom N'.subtype, g := ModuleCat.ofHom N'.mkQ, zero := by ext; simp }
      have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
        (LinearMap.exact_subtype_mkQ N') N'.injective_subtype N'.mkQ_surjective
      have key : ∀ x₂ : Ext M (ModuleCat.of R N) i, x₂ = 0 := by
        intro x₂
        have := hsimple (N ⧸ N') i hi
        obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂ (X := M) hS x₂ (Subsingleton.elim _ _)
        have := ih i hi
        rw [← hx₁, Subsingleton.elim x₁ 0, Ext.zero_comp]
      exact ⟨fun a b => by rw [key a, key b]⟩
  refine ⟨k, OMA.W297.pd k M hM ?_⟩
  intro N hN i hi
  exact hfl N (((IsArtinianRing.tfae R N).out 0 3).mp hN) i (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_435714.main := OMA.W297.aux
