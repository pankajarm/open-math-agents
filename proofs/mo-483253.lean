import OMAStatements.S_mo_483253
import Mathlib
-- Credit: @pankajarm

namespace OMA.X213a

open OMA.S_mo_483253

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The adjoint of a continuous linear endomorphism, acting on the strong dual. -/
noncomputable def adj (P : X →L[ℝ] X) : StrongDual ℝ X →L[ℝ] StrongDual ℝ X :=
  (ContinuousLinearMap.compL ℝ X X ℝ).flip P

theorem adj_apply (P : X →L[ℝ] X) (f : StrongDual ℝ X) : adj P f = f.comp P := rfl

/-- Evaluation pairing between a submodule of `X` and a submodule of the dual. -/
noncomputable def evalPair (S : Submodule ℝ X) (T : Submodule ℝ (StrongDual ℝ X)) :
    S →ₗ[ℝ] Module.Dual ℝ T :=
  LinearMap.mk₂ ℝ (fun (x : S) (g : T) => (g : StrongDual ℝ X) (x : X))
    (fun x y g => by simp) (fun c x g => by simp)
    (fun x g h => by simp) (fun c x g => by simp)

theorem fd_of_sep (S : Submodule ℝ X) (T : Submodule ℝ (StrongDual ℝ X)) [FiniteDimensional ℝ T]
    (hsep : ∀ x ∈ S, x ≠ 0 → ∃ g ∈ T, g x ≠ 0) : FiniteDimensional ℝ S := by
  have hinj : Function.Injective (evalPair S T) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hx0 : (x : X) ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨g, hgT, hg⟩ := hsep x x.2 hx0
    have := LinearMap.congr_fun hx ⟨g, hgT⟩
    exact hg this
  have : Module.Free ℝ T := Module.Free.of_divisionRing ℝ T
  have : Module.Projective ℝ T := Module.Projective.of_free
  have : Module.Finite ℝ (Module.Dual ℝ T) := Module.dual_finite
  have : IsNoetherian ℝ (Module.Dual ℝ T) := IsNoetherian.iff_fg.2 this
  exact Module.Finite.of_injective (evalPair S T) hinj

theorem fwd (P : X →L[ℝ] X) (hP : P.comp P = P) :
    (adj P).comp (adj P) = adj P ∧
    (FiniteDimensional ℝ (LinearMap.range (adj P).toLinearMap) →
      FiniteDimensional ℝ (LinearMap.range P.toLinearMap)) ∧
    (FiniteDimensional ℝ (LinearMap.ker (adj P).toLinearMap) →
      FiniteDimensional ℝ (LinearMap.ker P.toLinearMap)) := by
  have hPP : ∀ y, P (P y) = P y := fun y => by
    have := congrArg (fun T : X →L[ℝ] X => T y) hP
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · ext f x
    simp [adj_apply, hPP]
  · intro h
    apply fd_of_sep _ _ (T := LinearMap.range (adj P).toLinearMap)
    rintro x ⟨y, rfl⟩ hx
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ (P y) (norm_ne_zero_iff.2 hx)
    refine ⟨adj P g, ⟨g, rfl⟩, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, adj_apply, ContinuousLinearMap.comp_apply, hPP]
    rw [hg]; exact_mod_cast norm_ne_zero_iff.2 hx
  · intro h
    apply fd_of_sep _ _ (T := LinearMap.ker (adj P).toLinearMap)
    intro x hxk hx
    have hPx : P x = 0 := hxk
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx)
    refine ⟨g - g.comp P, ?_, ?_⟩
    · show adj P (g - g.comp P) = 0
      ext y
      simp [adj_apply, hPP]
    · simp only [sub_apply, ContinuousLinearMap.comp_apply, hPx, map_zero,
        sub_zero]
      rw [hg]; exact_mod_cast norm_ne_zero_iff.2 hx

theorem fwdDec (h : Decomposable X) : Decomposable (StrongDual ℝ X) := by
  obtain ⟨P, hP, hr, hk⟩ := h
  obtain ⟨h1, h2, h3⟩ := fwd P hP
  exact ⟨adj P, h1, fun h => hr (h2 h), fun h => hk (h3 h)⟩

theorem fd_of_inj {M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (S : Submodule ℝ M) (T : Submodule ℝ N) [FiniteDimensional ℝ T] (f : M →ₗ[ℝ] N)
    (hf : Function.Injective f) (hmaps : ∀ x ∈ S, f x ∈ T) : FiniteDimensional ℝ S := by
  let g : S →ₗ[ℝ] T := (f.domRestrict S).codRestrict T (fun x => hmaps x.1 x.2)
  have hg : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    apply hf
    have := congrArg Subtype.val hxy
    exact this
  exact Module.Finite.of_injective g hg

theorem transfer {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)
    (h : Decomposable Y) : Decomposable X := by
  obtain ⟨P, hP, hr, hk⟩ := h
  have hPP : ∀ y, P (P y) = P y := fun y => by
    have := congrArg (fun T : Y →L[ℝ] Y => T y) hP
    simpa using this
  set Q : X →L[ℝ] X := (e.symm : Y →L[ℝ] X).comp (P.comp (e : X →L[ℝ] Y)) with hQ
  refine ⟨Q, ?_, ?_, ?_⟩
  · ext x
    simp [hQ, hPP]
  · intro hfd
    apply hr
    apply fd_of_inj _ (LinearMap.range Q.toLinearMap) (e.symm : Y ≃ₗ[ℝ] X).toLinearMap e.symm.injective
    rintro y ⟨w, rfl⟩
    refine ⟨e.symm w, ?_⟩
    simp [hQ]
  · intro hfd
    apply hk
    apply fd_of_inj _ (LinearMap.ker Q.toLinearMap) (e.symm : Y ≃ₗ[ℝ] X).toLinearMap e.symm.injective
    intro y hy
    have hy' : P y = 0 := hy
    rw [LinearMap.mem_ker]
    simp [hQ, hy']

end OMA.X213a

theorem OMA.solution : type_of% @OMA.S_mo_483253.main := by
  intro X _ _ hs
  refine ⟨OMA.X213a.fwdDec, fun h => ?_⟩
  have h2 := OMA.X213a.fwdDec h
  let e := LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) hs
  exact OMA.X213a.transfer e.toContinuousLinearEquiv h2
