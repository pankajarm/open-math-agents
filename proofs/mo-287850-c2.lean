import OMAStatements.S_mo_287850_c2
import Mathlib

namespace OMA.W0_287

open OMA.S_mo_287850_c2
open scoped Matrix

variable {R M : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul R M] {k : ℕ}

/-- `y ↦ Σ_j y_j v_j`. -/
def Vm (v : Fin k → M) : (Fin k → R) →ₗ[R] M where
  toFun y := ∑ j, y j • v j
  map_add' y z := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.smul_sum, smul_smul]

/-- `x ↦ (φ_i x)_i`. -/
def Pm (φ : Fin k → M →L[R] R) : M →ₗ[R] (Fin k → R) where
  toFun x i := φ i x
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp

theorem T_apply (φ : Fin k → M →L[R] R) (v : Fin k → M) (x : M) :
    finRank φ v x = Vm v (Pm φ x) := by
  simp [finRank, Vm, Pm]

theorem PV (φ : Fin k → M →L[R] R) (v : Fin k → M) (y : Fin k → R) :
    Pm φ (Vm v y) = gram φ v *ᵥ y := by
  funext i
  simp [Vm, Pm, OMA.S_mo_287850_c2.gram, Matrix.mulVec, dotProduct, map_sum, mul_comm]

theorem D_apply (φ : Fin k → M →L[R] R) (v : Fin k → M) (x : M) :
    (ContinuousLinearMap.id R M - finRank φ v) x = x - Vm v (Pm φ x) := by
  simp [T_apply]

theorem range_iff (φ : Fin k → M →L[R] R) (v : Fin k → M) (x : M) :
    x ∈ LinearMap.range ((ContinuousLinearMap.id R M - finRank φ v : M →L[R] M) : M →ₗ[R] M) ↔
      Pm φ x ∈ LinearMap.range (Matrix.toLin' (1 - gram φ v)) := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨Pm φ z, ?_⟩
    have hz' : z - Vm v (Pm φ z) = x := by
      rw [← D_apply]; exact hz
    rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, ← hz', map_sub, PV]
  · rintro ⟨y, hy⟩
    rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec] at hy
    refine ⟨x + Vm v y, ?_⟩
    change (ContinuousLinearMap.id R M - finRank φ v) (x + Vm v y) = x
    rw [D_apply, map_add, PV, ← hy, sub_add_cancel, add_sub_cancel_right]

theorem V_mem (φ : Fin k → M →L[R] R) (v : Fin k → M) (y : Fin k → R) :
    Vm v (Matrix.toLin' (1 - gram φ v) y) ∈
      LinearMap.range ((ContinuousLinearMap.id R M - finRank φ v : M →L[R] M) : M →ₗ[R] M) := by
  refine ⟨Vm v y, ?_⟩
  change (ContinuousLinearMap.id R M - finRank φ v) (Vm v y) = _
  rw [D_apply, PV, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]

noncomputable def cokerEquiv (φ : Fin k → M →L[R] R) (v : Fin k → M) :
    (M ⧸ LinearMap.range ((ContinuousLinearMap.id R M - finRank φ v : M →L[R] M) :
        M →ₗ[R] M)) ≃ₗ[R] ((Fin k → R) ⧸ LinearMap.range (Matrix.toLin' (1 - gram φ v))) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ (Pm φ) (fun x hx => (range_iff φ v x).1 hx))
    (Submodule.mapQ _ _ (Vm v) (by
      rintro _ ⟨y, rfl⟩
      exact V_mem φ v y))
    (by
      apply Submodule.linearMap_qext
      refine LinearMap.ext fun y => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.mapQ_apply, LinearMap.id_comp]
      rw [Submodule.Quotient.eq, PV]
      refine ⟨-y, ?_⟩
      rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_neg]
      abel)
    (by
      apply Submodule.linearMap_qext
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
        Submodule.mapQ_apply, LinearMap.id_comp]
      rw [Submodule.Quotient.eq]
      refine ⟨-x, ?_⟩
      change (ContinuousLinearMap.id R M - finRank φ v) (-x) = _
      rw [D_apply, map_neg, map_neg]
      abel)

noncomputable def kerEquiv (φ : Fin k → M →L[R] R) (v : Fin k → M) :
    LinearMap.ker ((ContinuousLinearMap.id R M - finRank φ v : M →L[R] M) : M →ₗ[R] M) ≃ₗ[R]
      LinearMap.ker (Matrix.toLin' (1 - gram φ v)) where
  toFun x := ⟨Pm φ x, by
    have hx : x.1 - Vm v (Pm φ x.1) = 0 := by
      rw [← D_apply]; exact x.2
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, ← PV,
      ← map_sub, hx, map_zero]⟩
  invFun y := ⟨Vm v y.1, by
    have hy : y.1 - gram φ v *ᵥ y.1 = 0 := by
      have := y.2
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact this
    rw [LinearMap.mem_ker]
    change (ContinuousLinearMap.id R M - finRank φ v) (Vm v y.1) = 0
    rw [D_apply, PV, ← map_sub, hy, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (Pm φ) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (Pm φ) c x.1)
  left_inv x := by
    have hx : x.1 - Vm v (Pm φ x.1) = 0 := by
      rw [← D_apply]; exact x.2
    ext1
    change Vm v (Pm φ x.1) = x.1
    rw [sub_eq_zero] at hx
    exact hx.symm
  right_inv y := by
    have hy : y.1 - gram φ v *ᵥ y.1 = 0 := by
      have := y.2
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact this
    ext1
    change Pm φ (Vm v y.1) = y.1
    rw [PV]
    rw [sub_eq_zero] at hy
    exact hy.symm

theorem unit_of_det (φ : Fin k → M →L[R] R) (v : Fin k → M) (h : IsUnit (1 - gram φ v).det) :
    IsUnit (ContinuousLinearMap.id R M - finRank φ v) := by
  set A := gram φ v with hAdef
  set N := (1 - A)⁻¹ with hNdef
  have hN : (1 - A) * N = 1 := Matrix.mul_nonsing_inv _ h
  have hN' : N * (1 - A) = 1 := Matrix.nonsing_inv_mul _ h
  let ψ : Fin k → M →L[R] R := fun j => ∑ l, N j l • φ l
  have hψ : ∀ x, Pm ψ x = N *ᵥ Pm φ x := by
    intro x; funext j
    simp [Pm, ψ, Matrix.mulVec, dotProduct]
  let S : M →L[R] M := ContinuousLinearMap.id R M + finRank ψ v
  have hS : ∀ x, S x = x + Vm v (N *ᵥ Pm φ x) := by
    intro x
    change x + finRank ψ v x = _
    rw [T_apply, hψ]
  have h1 : ∀ y : Fin k → R, N *ᵥ y - A *ᵥ (N *ᵥ y) = y := by
    intro y
    have := congrArg (fun P => P *ᵥ y) hN
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at this
    exact this
  have h2 : ∀ y : Fin k → R, N *ᵥ y - N *ᵥ (A *ᵥ y) = y := by
    intro y
    have := congrArg (fun P => P *ᵥ y) hN'
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub] at this
    exact this
  refine ⟨⟨ContinuousLinearMap.id R M - finRank φ v, S, ?_, ?_⟩, rfl⟩
  · ext x
    change (ContinuousLinearMap.id R M - finRank φ v) (S x) = x
    rw [D_apply, hS, map_add, PV]
    have := h1 (Pm φ x)
    calc x + Vm v (N *ᵥ Pm φ x) - Vm v (Pm φ x + A *ᵥ (N *ᵥ Pm φ x))
        = x + Vm v ((N *ᵥ Pm φ x - A *ᵥ (N *ᵥ Pm φ x)) - Pm φ x) := by
          simp only [map_add, map_sub]; abel
      _ = x := by rw [this, sub_self, map_zero, add_zero]
  · ext x
    change S ((ContinuousLinearMap.id R M - finRank φ v) x) = x
    rw [D_apply, hS, map_sub, PV]
    have := h2 (Pm φ x)
    calc x - Vm v (Pm φ x) + Vm v (N *ᵥ (Pm φ x - A *ᵥ Pm φ x))
        = x + Vm v ((N *ᵥ Pm φ x - N *ᵥ (A *ᵥ Pm φ x)) - Pm φ x) := by
          rw [Matrix.mulVec_sub]; simp only [map_sub]; abel
      _ = x := by rw [this, sub_self, map_zero, add_zero]

theorem det_of_unit (φ : Fin k → M →L[R] R) (v : Fin k → M)
    (h : IsUnit (ContinuousLinearMap.id R M - finRank φ v)) : IsUnit (1 - gram φ v).det := by
  obtain ⟨u, hu⟩ := h
  set A := gram φ v with hAdef
  have hinv : ∀ z, (ContinuousLinearMap.id R M - finRank φ v) ((↑u⁻¹ : M →L[R] M) z) = z := by
    intro z
    have := congrArg (fun f : M →L[R] M => f z) u.mul_inv
    rw [← hu]
    exact this
  let f : (Fin k → R) →ₗ[R] (Fin k → R) :=
    (Pm φ).comp (((↑u⁻¹ : M →L[R] M) : M →ₗ[R] M).comp (Vm v))
  set B := LinearMap.toMatrix' f with hBdef
  have hB : ∀ y, B *ᵥ y = f y := by
    intro y
    rw [← Matrix.toLin'_apply, hBdef, Matrix.toLin'_toMatrix']
  refine Matrix.isUnit_det_of_right_inverse (B := 1 + B) ?_
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro y
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, hB, Matrix.sub_mulVec, Matrix.one_mulVec]
  set w := (↑u⁻¹ : M →L[R] M) (Vm v y) with hw
  have hfy : f y = Pm φ w := rfl
  have hwv := hinv (Vm v y)
  rw [← hw, D_apply] at hwv
  rw [hfy, Matrix.mulVec_add, ← PV, ← PV]
  calc y + Pm φ w - (Pm φ (Vm v y) + Pm φ (Vm v (Pm φ w)))
      = y + Pm φ ((w - Vm v (Pm φ w)) - Vm v y) := by simp only [map_sub]; abel
    _ = y := by rw [hwv, sub_self, map_zero, add_zero]

end OMA.W0_287

theorem OMA.solution : type_of% @OMA.S_mo_287850_c2.main := by
  intro R _ _ _ M _ _ _ _ _ k φ v
  refine ⟨⟨OMA.W0_287.det_of_unit φ v, OMA.W0_287.unit_of_det φ v⟩,
    ⟨OMA.W0_287.kerEquiv φ v⟩, ⟨OMA.W0_287.cokerEquiv φ v⟩,
    fun x => OMA.W0_287.range_iff φ v x, fun hc => ?_⟩
  have hset : (LinearMap.range ((ContinuousLinearMap.id R M - OMA.S_mo_287850_c2.finRank φ v :
      M →L[R] M) : M →ₗ[R] M) : Set M) =
      (fun x : M => fun i => φ i x) ⁻¹'
        (LinearMap.range (Matrix.toLin' (1 - OMA.S_mo_287850_c2.gram φ v)) : Set (Fin k → R)) := by
    ext x
    exact OMA.W0_287.range_iff φ v x
  rw [hset]
  exact hc.preimage (continuous_pi fun i => (φ i).continuous)
