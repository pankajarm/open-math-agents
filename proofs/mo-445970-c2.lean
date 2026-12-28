import OMAStatements.S_mo_445970_c2
import Mathlib

namespace W445970
open Matrix

noncomputable def lin {n d : ℕ} (C : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (Fin n → Fin d → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin d) where
  toFun w := WithLp.toLp 2 (∑ i, C i *ᵥ w i)
  map_add' := by intro x y; simp [mulVec_add, Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [mulVec_smul, Finset.smul_sum]

lemma expand {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) :
    (X + c • Y) * (X + c • Y)ᴴ = X * Xᴴ + star c • (X * Yᴴ) + c • (Y * Xᴴ) + (c * star c) • (Y * Yᴴ) := by
  simp [conjTranspose_add, conjTranspose_smul, mul_add, add_mul, smul_smul]
  rw [mul_comm ((starRingEnd ℂ) c) c]
  abel

lemma gram {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (w : Fin n → Fin d → ℂ) :
    star (∑ i, (A i)ᴴ *ᵥ w i) ⬝ᵥ (∑ j, (A j)ᴴ *ᵥ w j) =
      ∑ i, ∑ j, (star (w i) ᵥ* (A i * (A j)ᴴ)) ⬝ᵥ w j := by
  simp only [star_sum, sum_dotProduct, dotProduct_sum]
  simp only [star_mulVec, conjTranspose_conjTranspose,
    dotProduct_mulVec, vecMul_vecMul]
  exact Finset.sum_comm

lemma norm_eq {d : ℕ} (u v : Fin d → ℂ) (h : star u ⬝ᵥ u = star v ⬝ᵥ v) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin d))‖ = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖ := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin d))
  have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h1 h2
  rw [h, h2] at h1
  have h3 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖ ^ 2 = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin d))‖ ^ 2 := by
    exact_mod_cast h1
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3).symm

end W445970
open Matrix W445970

theorem OMA.solution : type_of% @OMA.S_mo_445970_c2.main := by
  intro n d A B h
  have hP : ∀ i j, A i * (A j)ᴴ = B i * (B j)ᴴ := by
    have hii : ∀ i, A i * (A i)ᴴ = B i * (B i)ᴴ := by
      intro i
      have := h (Pi.single i 1)
      simpa [Pi.single_apply] using this
    intro i j
    by_cases hij : i = j
    · subst hij; exact hii i
    have key : ∀ c : ℂ, (A i + c • A j) * (A i + c • A j)ᴴ = (B i + c • B j) * (B i + c • B j)ᴴ := by
      intro c
      have := h (fun k => if k = i then 1 else if k = j then c else 0)
      have e : ∀ C : Fin n → Matrix (Fin d) (Fin d) ℂ,
          ∑ k, (if k = i then (1:ℂ) else if k = j then c else 0) • C k = C i + c • C j := by
        intro C
        rw [Fintype.sum_eq_add i j hij]
        · simp [Ne.symm hij]
        · rintro x ⟨hx1, hx2⟩; simp [hx1, hx2]
      rwa [e, e] at this
    have k1 := key 1
    have kI := key Complex.I
    rw [expand, expand, hii i, hii j] at k1 kI
    ext p q
    have k1' := congrFun (congrFun k1 p) q
    have kI' := congrFun (congrFun kI p) q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_one, one_mul, mul_one,
      Complex.star_def, Complex.conj_I] at k1' kI'
    linear_combination (1/2 : ℂ) * k1' + (Complex.I / 2) * kI' +
      ((A i * (A j)ᴴ) p q - (B i * (B j)ᴴ) p q - (A j * (A i)ᴴ) p q + (B j * (B i)ᴴ) p q) / 2 * Complex.I_sq
  let a := lin (fun i => (A i)ᴴ)
  let b := lin (fun i => (B i)ᴴ)
  have hn : ∀ w, ‖a w‖ = ‖b w‖ := by
    intro w
    apply norm_eq
    rw [W445970.gram, W445970.gram]
    simp only [hP]
  have hker : LinearMap.ker b ≤ LinearMap.ker a := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    have := hn w
    rw [hw, norm_zero] at this
    exact norm_eq_zero.1 this
  let f : LinearMap.range b →ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
    ((LinearMap.ker b).liftQ a hker) ∘ₗ b.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ w (hw : b w ∈ LinearMap.range b), f ⟨b w, hw⟩ = a w := by
    intro w hw
    simp [f, LinearMap.quotKerEquivRange_symm_apply_image]
  let fi : LinearMap.range b →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) := ⟨f, by
    rintro ⟨y, w, rfl⟩
    show ‖f ⟨b w, _⟩‖ = ‖b w‖
    exact (congrArg norm (hf w _)).trans (hn w)⟩
  let L := fi.extend
  have hL : ∀ w, L (b w) = a w := by
    intro w
    have := fi.extend_apply ⟨b w, LinearMap.mem_range_self b w⟩
    exact this.trans (hf w _)
  let e := EuclideanSpace.basisFun (Fin d) ℂ
  let Le : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) := L.toLinearIsometryEquiv rfl
  let M := e.toBasis.toMatrix (e.map Le)
  have hM : M ∈ Matrix.unitaryGroup (Fin d) ℂ := e.toMatrix_orthonormalBasis_mem_unitary (e.map Le)
  have hMv : ∀ v : EuclideanSpace ℂ (Fin d), M *ᵥ (WithLp.ofLp v) = WithLp.ofLp (L v) := by
    intro v
    have := Module.Basis.toMatrix_mulVec_repr (e.map Le).toBasis e.toBasis (L v)
    have h2 : ⇑((e.map Le).toBasis.repr (L v)) = WithLp.ofLp v := by
      have hs : Le.symm (L v) = v := by
        rw [LinearIsometryEquiv.symm_apply_eq]; rfl
      ext k
      simp [e, Le] at hs ⊢
      rw [hs]
    have h3 : ⇑(e.toBasis.repr (L v)) = WithLp.ofLp (L v) := by
      ext k
      simp [e]
    rw [h2, h3] at this
    exact this
  refine ⟨star M, (star (⟨M, hM⟩ : Matrix.unitaryGroup (Fin d) ℂ)).2, fun i => ?_⟩
  have hA : (A i)ᴴ = M * (B i)ᴴ := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have h1 : a (Pi.single i v) = WithLp.toLp 2 ((A i)ᴴ *ᵥ v) := by
      simp only [a, lin, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    have h2 : b (Pi.single i v) = WithLp.toLp 2 ((B i)ᴴ *ᵥ v) := by
      simp only [b, lin, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk]
      · simp
    have h3 := hL (Pi.single i v)
    rw [h1, h2] at h3
    have h4 := hMv (WithLp.toLp 2 ((B i)ᴴ *ᵥ v))
    rw [h3] at h4
    simp only [Matrix.toLin'_apply]
    rw [← Matrix.mulVec_mulVec]
    exact h4.symm
  have := congrArg conjTranspose hA
  simpa [conjTranspose_mul, star_eq_conjTranspose] using this
