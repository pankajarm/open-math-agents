import OMAStatements.S_mo_507723_c2
import Mathlib.LinearAlgebra.ExteriorPower.Basis

open OMA.S_mo_507723_c2 Module

variable {G K U V : Type} [Group G] [Fintype G] [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

private noncomputable def avg (σ : G →* Module.End K U) (ρ : G →* Module.End K V)
    (l : U →ₗ[K] K) (v : ⋀[K]^4 V) : U →ₗ[K] ⋀[K]^4 V :=
  ∑ g : G, (l.comp (σ g⁻¹)).smulRight (exteriorPower.map 4 (ρ g) v)

private theorem avg_apply (σ : G →* Module.End K U) (ρ : G →* Module.End K V)
    (l : U →ₗ[K] K) (v : ⋀[K]^4 V) (x : U) :
    avg σ ρ l v x = ∑ g : G, l (σ g⁻¹ x) • exteriorPower.map 4 (ρ g) v := by
  simp only [avg, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply]

private theorem equivariant (σ : G →* Module.End K U) (ρ : G →* Module.End K V)
    (l : U →ₗ[K] K) (v : ⋀[K]^4 V) (h : G) (x : U) :
    avg σ ρ l v (σ h x) = exteriorPower.map 4 (ρ h) (avg σ ρ l v x) := by
  rw [avg_apply, avg_apply, map_sum]
  symm
  refine Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ ?_
  intro g
  have he : σ (h * g)⁻¹ (σ h x) = σ g⁻¹ x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hm : ρ (h * g) = (ρ h).comp (ρ g) := map_mul ρ h g
  rw [he, hm, exteriorPower.map_comp, LinearMap.comp_apply, map_smul]

theorem OMA.solution : type_of% @OMA.S_mo_507723_c2.main := by
  intro G K U V W _ _ _ _ _ _ _ _ _ _ m n k a b c σ ρ r
  let T := exteriorPower.map 4 r
  let A (i j : Fin m) : (⋀[K]^4 V) →ₗ[K] (⋀[K]^4 V) :=
    ∑ g : G, (a.coord i (σ g⁻¹ (a j))) • exteriorPower.map 4 (ρ g)
  have he (i j : Fin m) (v : ⋀[K]^4 V) : A i j v = avg σ ρ (a.coord i) v (a j) := by
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, avg_apply]
  have test (i j : Fin m) (s : Four n) (t : Four k) :
      (c.exteriorPower 4).repr (T (A i j (b.exteriorPower 4 s))) t =
        ∑ g : G, a.coord i (σ g⁻¹ (a j)) *
          (Matrix.of fun u v : Fin 4 => c.coord (ix t v) (r (ρ g (b (ix s u))))).det := by
    rw [exteriorPower.basis_repr_apply, he, exteriorPower.basis_apply, avg_apply]
    simp only [T, exteriorPower.ιMulti_family, map_sum, map_smul, exteriorPower.map_apply_ιMulti,
      exteriorPower.ιMultiDual_apply_ιMulti, smul_eq_mul, Function.comp_apply, ix]
  constructor
  · rintro ⟨F, hF, hn⟩
    by_contra! hz
    have kill (i j : Fin m) : T.comp (A i j) = 0 := by
      apply (b.exteriorPower 4).ext
      intro s
      apply (c.exteriorPower 4).ext_elem_iff.mpr
      intro t
      rw [LinearMap.comp_apply, test, hz, LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
    apply hn
    apply a.ext
    intro j
    have hsum : (∑ i, A i j (F (a i))) = (Fintype.card G : K) • F (a j) := by
      simp_rw [he, avg_apply]
      rw [Finset.sum_comm]
      have hh (g : G) : (∑ i, a.coord i (σ g⁻¹ (a j)) • exteriorPower.map 4 (ρ g) (F (a i))) =
          F (a j) := by
        simp_rw [← hF, ← map_smul, ← map_sum, Basis.coord_apply, a.sum_repr]
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      simp_rw [hh]
      simp [Nat.cast_smul_eq_nsmul]
    change T (F (a j)) = 0
    have hz' := congrArg T hsum
    rw [map_smul, map_sum] at hz'
    have hc (i : Fin m) : T (A i j (F (a i))) = 0 := LinearMap.congr_fun (kill i j) _
    simp_rw [hc, Finset.sum_const_zero] at hz'
    exact (smul_eq_zero.mp hz'.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · rintro ⟨i, j, s, t, h⟩
    refine ⟨avg σ ρ (a.coord i) (b.exteriorPower 4 s), equivariant _ _ _ _, ?_⟩
    intro hh
    have hz : T (A i j (b.exteriorPower 4 s)) = 0 := by
      rw [he]
      exact LinearMap.congr_fun hh (a j)
    apply h
    rw [← test, hz, map_zero, Finsupp.zero_apply]
