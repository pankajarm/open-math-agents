import OMAStatements.S_mo_296183
import Mathlib

open AlgebraicGeometry CategoryTheory Module

universe u

lemma W45_refl_ker {R : Type u} [CommRing R] [IsNoetherianRing R] (M : Type u) [AddCommGroup M]
    [Module R M] [Module.Finite R M] [Module.IsReflexive R M] :
    ∃ (n m : ℕ) (A : Matrix (Fin m) (Fin n) R),
      Nonempty (M ≃ₗ[R] LinearMap.ker (Matrix.toLin' A)) := by
  classical
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' R (Dual R M)
  have hfg : (LinearMap.ker π).FG := IsNoetherian.noetherian _
  obtain ⟨m, k, hk⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let A : Matrix (Fin m) (Fin n) R := Matrix.of fun j i => k j i
  let Φ : Dual R (Dual R M) →ₗ[R] (Fin n → R) :=
    { toFun := fun ν i => ν (π (Pi.single i 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hkπ : ∀ j, π (k j) = 0 := by
    intro j
    have : k j ∈ LinearMap.ker π := by rw [← hk]; exact Submodule.subset_span ⟨j, rfl⟩
    exact this
  have hdecomp : ∀ x : Fin n → R, x = ∑ i, x i • (Pi.single i (1:R) : Fin n → R) := by
    intro x
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  have hΦπ : ∀ (ν : Dual R (Dual R M)) (x : Fin n → R), ν (π x) = ∑ i, x i * Φ ν i := by
    intro ν x
    conv_lhs => rw [hdecomp x]
    simp [map_sum, map_smul, Φ]
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ν hν
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hπ y
    rw [hΦπ, hν]
    simp
  have hrange : LinearMap.range Φ = LinearMap.ker (Matrix.toLin' A) := by
    ext μ
    constructor
    · rintro ⟨ν, rfl⟩
      rw [LinearMap.mem_ker]
      funext j
      have := hΦπ ν (k j)
      rw [hkπ j, map_zero] at this
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
        Pi.zero_apply]
      exact this.symm
    · intro hμ
      rw [LinearMap.mem_ker] at hμ
      let μ' : (Fin n → R) →ₗ[R] R :=
        { toFun := fun x => ∑ i, x i * μ i
          map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := by intro c x; simp [Finset.mul_sum, mul_assoc] }
      have hle : LinearMap.ker π ≤ LinearMap.ker μ' := by
        rw [← hk, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have := congrFun hμ j
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
          Pi.zero_apply] at this
        exact this
      let ν : Dual R (Dual R M) :=
        ((LinearMap.ker π).liftQ μ' hle).comp (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
      refine ⟨ν, ?_⟩
      funext i
      show ν (π (Pi.single i 1)) = μ i
      have h1 : (π.quotKerEquivOfSurjective hπ).symm (π (Pi.single i 1)) =
          Submodule.Quotient.mk (Pi.single i 1) := by
        rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
      simp only [ν, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h1,
        Submodule.liftQ_apply]
      simp [μ', Pi.single_apply]
  exact ⟨n, m, A, ⟨(Module.evalEquiv R M).trans ((LinearEquiv.ofInjective Φ hinj).trans
    (LinearEquiv.ofEq _ _ hrange))⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_296183.main := by
  intro k _ R _ j _ F _ _ _
  obtain ⟨n, m, A, ⟨e⟩⟩ := W45_refl_ker (R := R)
    (OMA.S_mo_296183.affineSections (F.restrict j))
  refine ⟨n, m, A, ⟨?_⟩⟩
  exact (asIso (F.restrict j).fromTildeΓ).symm ≪≫ (tilde.functor R).mapIso e.toModuleIso
