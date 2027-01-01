import OMAStatements.S_arxiv_2506_22522_c2
import Mathlib

open scoped TensorProduct

namespace KarkriHS

open OMA.S_arxiv_2506_22522_c2

noncomputable def bs (n : ℕ) : OrthonormalBasis (Fin n) ℂ (H n) := EuclideanSpace.basisFun (Fin n) ℂ

lemma bs_apply {n : ℕ} (i : Fin n) : bs n i = e i := by
  simp [bs, e]

/-- coordinates in the product basis -/
lemma expand {n : ℕ} (u : H n ⊗[ℂ] H n) :
    ∃ a : Fin n → Fin n → ℂ, u = ∑ i, ∑ j, a i j • (e i ⊗ₜ[ℂ] e j) := by
  refine ⟨fun i j => ((bs n).tensorProduct (bs n)).repr u (i, j), ?_⟩
  conv_lhs => rw [← ((bs n).tensorProduct (bs n)).sum_repr u]
  rw [Fintype.sum_prod_type]
  simp [OrthonormalBasis.tensorProduct_apply, bs_apply]

lemma norm_sq_expand {n : ℕ} (a : Fin n → Fin n → ℂ) :
    ‖∑ i, ∑ j, a i j • ((e i : H n) ⊗ₜ[ℂ] (e j : H n))‖ ^ 2 = ∑ i, ∑ j, ‖a i j‖ ^ 2 := by
  have h : ∑ i, ∑ j, a i j • ((e i : H n) ⊗ₜ[ℂ] (e j : H n)) =
      ((bs n).tensorProduct (bs n)).repr.symm (WithLp.toLp 2 fun p : Fin n × Fin n => a p.1 p.2) := by
    rw [← OrthonormalBasis.sum_repr_symm, Fintype.sum_prod_type]
    simp [OrthonormalBasis.tensorProduct_apply, bs_apply]
  rw [h, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

lemma toONB {n : ℕ} {g : Fin n → H n} (hg : Orthonormal ℂ g) :
    ∃ b : OrthonormalBasis (Fin n) ℂ (H n), ∀ i, b i = g i := by
  have h : Orthonormal ℂ ((Set.univ : Set (Fin n)).domRestrict g) :=
    hg.comp (fun i : (Set.univ : Set (Fin n)) => (i : Fin n)) Subtype.val_injective
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (ι := Fin n) (by simp)
  exact ⟨b, fun i => hb i (Set.mem_univ i)⟩

/-- Schmidt decomposition -/
lemma schmidt {n : ℕ} (u : H n ⊗[ℂ] H n) :
    ∃ (b f : OrthonormalBasis (Fin n) ℂ (H n)) (s : Fin n → ℝ), (∀ i, 0 ≤ s i) ∧
      u = ∑ i, (s i : ℂ) • (b i ⊗ₜ[ℂ] f i) := by
  classical
  obtain ⟨a, ha⟩ := expand u
  let T : H n →ₗ[ℂ] H n := (bs n).toBasis.constr ℂ (fun j => ∑ i, a i j • e i)
  have hT : ∀ j, T (e j) = ∑ i, a i j • e i := by
    intro j
    have := (bs n).toBasis.constr_basis ℂ (fun j => ∑ i, a i j • (e i : H n)) j
    simpa [T, bs_apply] using this
  have hu : u = ∑ j, T (e j) ⊗ₜ[ℂ] e j := by
    rw [ha, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT, TensorProduct.sum_tmul]
    simp [TensorProduct.smul_tmul']
  have hsym : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := by
    intro x y
    simp [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have hn : Module.finrank ℂ (H n) = n := by simp
  let w := hsym.eigenvectorBasis hn
  have horth : ∀ k l, k ≠ l → inner ℂ (T (w k)) (T (w l)) = 0 := by
    intro k l hkl
    have h1 : inner ℂ (T (w k)) (T (w l)) = inner ℂ (w k) ((LinearMap.adjoint T ∘ₗ T) (w l)) := by
      simp [LinearMap.adjoint_inner_right]
    rw [h1, hsym.apply_eigenvectorBasis hn l, inner_smul_right]
    have := w.orthonormal.inner_eq_zero hkl
    simp [w] at this ⊢
    right; exact this
  -- conjugate basis
  let f' : Fin n → H n := fun k => ∑ j, inner ℂ (w k) (e j) • e j
  have hf' : Orthonormal ℂ f' := by
    rw [orthonormal_iff_ite]
    intro k l
    have h1 : inner ℂ (f' k) (f' l) = inner ℂ (w l) (w k) := by
      rw [← (bs n).sum_inner_mul_inner (w l) (w k)]
      have h2 : ∀ k, f' k = (bs n).repr.symm (WithLp.toLp 2 fun j => inner ℂ (w k) (e j)) := by
        intro k
        rw [← OrthonormalBasis.sum_repr_symm]
        simp [f', bs_apply]
      rw [h2, h2, LinearIsometryEquiv.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [bs_apply]
    rw [h1, orthonormal_iff_ite.mp w.orthonormal]
    simp [eq_comm]
  obtain ⟨f, hf⟩ := toONB hf'
  have hu2 : u = ∑ k, T (w k) ⊗ₜ[ℂ] f' k := by
    rw [hu]
    have h3 : ∀ j, T (e j) = ∑ k, inner ℂ (w k) (e j) • T (w k) := by
      intro j
      conv_lhs => rw [← w.sum_repr' (e j)]
      simp
    simp_rw [h3, f', TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
    rw [Finset.sum_comm]
  let v : Fin n → H n := fun k => ((‖T (w k)‖⁻¹ : ℝ) : ℂ) • T (w k)
  let S : Set (Fin n) := {k | T (w k) ≠ 0}
  have hv : Orthonormal ℂ (S.domRestrict v) := by
    constructor
    · rintro ⟨k, hk⟩
      have : ‖T (w k)‖ ≠ 0 := norm_ne_zero_iff.mpr hk
      simp [v, norm_smul, this]
    · rintro ⟨k, hk⟩ ⟨l, hl⟩ hkl
      have : k ≠ l := fun h => hkl (Subtype.ext h)
      simp [v, inner_smul_left, inner_smul_right, horth k l this]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (ι := Fin n) (by simp)
  refine ⟨b, f, fun k => ‖T (w k)‖, fun k => norm_nonneg _, ?_⟩
  rw [hu2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hf k, TensorProduct.smul_tmul']
  congr 1
  by_cases hk : T (w k) = 0
  · simp [hk]
  · rw [hb k hk]
    have : (‖T (w k)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hk
    simp [v, smul_smul, this]

/-- flat orthonormal basis (discrete Fourier) -/
lemma fourier {n : ℕ} (hn : 0 < n) : ∃ (φ : OrthonormalBasis (Fin n) ℂ (H n)) (z : Fin n → Fin n → ℂ),
    (∀ i j, ‖z i j‖ = 1) ∧ ∀ i, φ i = ∑ j, (((√(n : ℝ))⁻¹ : ℝ) * z i j : ℂ) • e j := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n hn0
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one hn0
  let z : Fin n → Fin n → ℂ := fun i j => (ω ^ (i : ℕ)) ^ (j : ℕ)
  let g : Fin n → H n := fun i => ∑ j, (((√(n : ℝ))⁻¹ : ℝ) * z i j : ℂ) • e j
  have hg : Orthonormal ℂ g := by
    rw [orthonormal_iff_ite]
    intro k l
    have h2 : ∀ k, g k = (bs n).repr.symm (WithLp.toLp 2 fun j => (((√(n : ℝ))⁻¹ : ℝ) * z k j : ℂ)) := by
      intro k
      rw [← OrthonormalBasis.sum_repr_symm]
      simp [g, bs_apply]
    rw [h2, h2, LinearIsometryEquiv.inner_map_map, PiLp.inner_apply]
    have hs : ((√(n : ℝ))⁻¹ : ℂ) * ((√(n : ℝ))⁻¹ : ℂ) = (n : ℂ)⁻¹ := by
      rw [← mul_inv]; congr 1
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg n)
    have h3 : ∀ j : Fin n, inner ℂ ((((√(n : ℝ))⁻¹ : ℝ) * z k j : ℂ)) ((((√(n : ℝ))⁻¹ : ℝ) * z l j : ℂ))
        = (n : ℂ)⁻¹ * ((starRingEnd ℂ (ω ^ (k : ℕ)) * ω ^ (l : ℕ)) ^ (j : ℕ)) := by
      intro j
      simp only [RCLike.inner_apply, map_mul, z, mul_pow, map_pow, Complex.conj_ofReal]
      push_cast
      rw [← hs]; ring
    simp only [h3]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j => (starRingEnd ℂ (ω ^ (k : ℕ)) * ω ^ (l : ℕ)) ^ j)]
    have hconj : starRingEnd ℂ (ω ^ (k : ℕ)) * ω ^ (k : ℕ) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [hω1]
    split_ifs with hkl
    · subst hkl
      rw [hconj]; simp [hn0]
    · have hne : starRingEnd ℂ (ω ^ (k : ℕ)) * ω ^ (l : ℕ) ≠ 1 := by
        intro h
        apply hkl
        have h0 : starRingEnd ℂ (ω ^ (k : ℕ)) ≠ 0 := by
          intro h0; rw [h0] at hconj; simp at hconj
        have : ω ^ (l : ℕ) = ω ^ (k : ℕ) := mul_left_cancel₀ h0 (h.trans hconj.symm)
        exact (Fin.ext (hω.pow_inj l.2 k.2 this)).symm
      have hp : (starRingEnd ℂ (ω ^ (k : ℕ)) * ω ^ (l : ℕ)) ^ n = 1 := by
        rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm _ n, mul_comm _ n, pow_mul, pow_mul,
          hω.pow_eq_one]; simp
      rw [geom_sum_eq hne, hp]; simp
  obtain ⟨φ, hφ⟩ := toONB hg
  exact ⟨φ, z, fun i j => by simp [z, hω1], fun i => hφ i⟩

lemma iso_le {n : ℕ} {α : H n ⊗[ℂ] H n → ℝ} (hα : IsTensorNorm α) (h0 : ∀ u, 0 ≤ α u)
    (U V : H n ≃ₗᵢ[ℂ] H n) (u : H n ⊗[ℂ] H n) :
    α (TensorProduct.map (U.toLinearEquiv : H n →ₗ[ℂ] H n) (V.toLinearEquiv : H n →ₗ[ℂ] H n) u) ≤ α u := by
  have h := hα.uniform (U.toContinuousLinearEquiv : H n →L[ℂ] H n)
    (V.toContinuousLinearEquiv : H n →L[ℂ] H n) u
  have hU : ∀ U : H n ≃ₗᵢ[ℂ] H n, ‖(U.toContinuousLinearEquiv : H n →L[ℂ] H n)‖ ≤ 1 := fun U =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  refine le_trans h ?_
  calc _ ≤ 1 * 1 * α u := by
        gcongr
        · exact h0 u
        · exact hU U
        · exact hU V
    _ = α u := by ring

lemma nonneg {n : ℕ} {α : H n ⊗[ℂ] H n → ℝ} (hα : IsTensorNorm α) (u) : 0 ≤ α u := by
  have h1 := hα.add_le u ((-1 : ℂ) • u)
  have h2 := hα.smul (0 : ℂ) u
  have h3 := hα.smul (-1 : ℂ) u
  simp at h1 h2 h3
  linarith

lemma iso_eq {n : ℕ} {α : H n ⊗[ℂ] H n → ℝ} (hα : IsTensorNorm α)
    (U V : H n ≃ₗᵢ[ℂ] H n) (u : H n ⊗[ℂ] H n) :
    α (TensorProduct.map (U.toLinearEquiv : H n →ₗ[ℂ] H n) (V.toLinearEquiv : H n →ₗ[ℂ] H n) u) = α u := by
  refine le_antisymm (iso_le hα (nonneg hα) U V u) ?_
  have h := iso_le hα (nonneg hα) U.symm V.symm
    (TensorProduct.map (U.toLinearEquiv : H n →ₗ[ℂ] H n) (V.toLinearEquiv : H n →ₗ[ℂ] H n) u)
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp] at h
  have h1 : ∀ U : H n ≃ₗᵢ[ℂ] H n, (U.symm.toLinearEquiv : H n →ₗ[ℂ] H n) ∘ₗ (U.toLinearEquiv : H n →ₗ[ℂ] H n)
      = LinearMap.id := fun U => by ext x; simp
  rwa [h1, h1, TensorProduct.map_id, LinearMap.id_apply] at h

lemma key {n : ℕ} (hn : 0 < n) {α : H n ⊗[ℂ] H n → ℝ} {K : ℝ} (hα : IsTensorNorm α)
    (hK : ProductBasisUnconditional α K) (u) : ‖u‖ ≤ K * α u ∧ α u ≤ K * ‖u‖ := by
  classical
  obtain ⟨b, f, s, hs, hu⟩ := schmidt u
  obtain ⟨φ, z, hz, hφ⟩ := fourier hn
  let U := b.equiv (bs n) (Equiv.refl _)
  let V := f.equiv φ (Equiv.refl _)
  let u' := TensorProduct.map (U.toLinearEquiv : H n →ₗ[ℂ] H n) (V.toLinearEquiv : H n →ₗ[ℂ] H n) u
  let a : Fin n → Fin n → ℂ := fun i j => ((s i * (√(n : ℝ))⁻¹ : ℝ) : ℂ)
  have hu' : u' = ∑ i, ∑ j, (z i j * a i j) • ((e i : H n) ⊗ₜ[ℂ] (e j : H n)) := by
    simp only [u', hu, map_sum, map_smul, TensorProduct.map_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (U.toLinearEquiv : H n →ₗ[ℂ] H n) (b i) = e i := by simp [U, bs_apply]
    have h2 : (V.toLinearEquiv : H n →ₗ[ℂ] H n) (f i) = φ i := by simp [V]
    rw [h1, h2, hφ, TensorProduct.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, smul_smul]
    congr 1
    simp only [a]; push_cast; ring
  let v := ∑ i, ∑ j, a i j • ((e i : H n) ⊗ₜ[ℂ] (e j : H n))
  have hv : v = (∑ i, (s i : ℂ) • (e i : H n)) ⊗ₜ[ℂ] (∑ j, (((√(n : ℝ))⁻¹ : ℝ) : ℂ) • (e j : H n)) := by
    simp only [v, a]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
    congr 1
    push_cast; ring
  have e1 : α u' = α u := iso_eq hα U V u
  have hh : IsTensorNorm (fun u : H n ⊗[ℂ] H n => ‖u‖) :=
    { add_le := norm_add_le
      smul := fun c u => norm_smul c u
      eq_zero := fun u h => norm_eq_zero.mp h
      cross := fun x y => TensorProduct.norm_tmul x y
      uniform := fun S T u => by
        have := (TensorProduct.mapL S T).le_opNorm u
        refine le_trans (by simpa using this) ?_
        gcongr
        exact TensorProduct.norm_mapL_le S T }
  have e2 : ‖u'‖ = ‖u‖ := iso_eq hh U V u
  have e3 : ‖v‖ = ‖u'‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hu', norm_sq_expand, norm_sq_expand]
    simp [hz]
  have e4 : α v = ‖v‖ := by rw [hv, hα.cross, TensorProduct.norm_tmul]
  have i1 : α u' ≤ K * α v := by
    rw [hu']; exact hK a z fun i j => (hz i j).le
  have i2 : α v ≤ K * α u' := by
    have := hK (fun i j => z i j * a i j) (fun i j => (z i j)⁻¹) fun i j => by simp [hz]
    have h5 : ∀ i j, (z i j)⁻¹ * (z i j * a i j) = a i j := fun i j => by
      have : z i j ≠ 0 := by intro h; have := hz i j; simp [h] at this
      field_simp
    simp only [h5] at this
    rw [hu']; exact this
  rw [e1, e4, e3, e2] at *
  exact ⟨i2, i1⟩

end KarkriHS

open KarkriHS OMA.S_arxiv_2506_22522_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22522_c2.main := by
  intro n hn
  refine ⟨fun α K hα hK => ⟨key hn hα hK, ?_⟩, ?_, ?_⟩
  · intro h
    obtain ⟨h1, h2⟩ := key hn hα hK (∑ i : Fin n, e i ⊗ₜ[ℂ] e i)
    have ht : ‖∑ i : Fin n, (e i : H n) ⊗ₜ[ℂ] (e i : H n)‖ = √(n : ℝ) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n)]
      have := norm_sq_expand (n := n) (fun i j => if i = j then 1 else 0)
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
      rw [this]
      simp [apply_ite]
    rw [ht] at h1 h2
    have hp : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have h0 := nonneg hα (∑ i : Fin n, e i ⊗ₜ[ℂ] e i)
    have hK0 : 0 < K := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hc) h0
      linarith
    rcases h with h | h
    · nlinarith
    · have : √(n : ℝ) * √(n : ℝ) ≤ K * √(n : ℝ) := by rw [hss]; linarith
      exact le_of_mul_le_mul_right this hp
  · exact
    { add_le := norm_add_le
      smul := fun c u => norm_smul c u
      eq_zero := fun u h => norm_eq_zero.mp h
      cross := fun x y => TensorProduct.norm_tmul x y
      uniform := fun S T u => by
        have := (TensorProduct.mapL S T).le_opNorm u
        refine le_trans (by simpa using this) ?_
        gcongr
        exact TensorProduct.norm_mapL_le S T }
  · intro a c hc
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_expand, norm_sq_expand]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    have := hc i j
    have h1 : ‖c i j‖ * ‖a i j‖ ≤ 1 * ‖a i j‖ := by gcongr
    rw [one_mul] at h1
    gcongr
