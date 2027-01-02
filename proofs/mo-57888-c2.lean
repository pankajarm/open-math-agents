import OMAStatements.S_mo_57888_c2
import Mathlib

namespace P57888

open Matrix

/-- Squared length as a Hermitian dot product. -/
lemma hnorm {n : ℕ} (x : Fin n → ℂ) :
    ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma unitary_preserves {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (x : Fin n → ℂ) :
    star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = star x ⬝ᵥ x := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  have : Vᴴ * V = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hV
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [this, one_mulVec]

lemma exists_col {n : ℕ} (h0 : 0 < n) (u : Fin n → ℂ) (hu : star u ⬝ᵥ u = 1) :
    ∃ W ∈ Matrix.unitaryGroup (Fin n) ℂ, W *ᵥ Pi.single ⟨0, h0⟩ 1 = u := by
  classical
  let E := EuclideanSpace ℂ (Fin n)
  let v : Fin n → E := fun _ => WithLp.toLp 2 u
  have hnu : ‖(WithLp.toLp 2 u : E)‖ = 1 := by
    have h1 : ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hnorm]; exact hu
    have h2 : (∑ i, ‖u i‖ ^ 2 : ℝ) = 1 := by exact_mod_cast h1
    rw [EuclideanSpace.norm_eq]
    simp [h2]
  have hv : Orthonormal ℂ (({⟨0, h0⟩} : Set (Fin n)).domRestrict v) := by
    refine ⟨fun i => hnu, fun i j hij => ?_⟩
    exact absurd (Subtype.ext ((Set.mem_singleton_iff.1 i.2).trans
      (Set.mem_singleton_iff.1 j.2).symm)) hij
  obtain ⟨bas, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [E, finrank_euclideanSpace_fin]) (v := v)
  refine ⟨(EuclideanSpace.basisFun (Fin n) ℂ).toBasis.toMatrix bas,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary bas, ?_⟩
  rw [mulVec_single_one]
  funext i
  have := hb ⟨0, h0⟩ rfl
  simp [Module.Basis.toMatrix_apply, this, v]

lemma exists_SU {n : ℕ} (hn : 2 ≤ n) (x y : Fin n → ℂ) (hxy : star x ⬝ᵥ x = star y ⬝ᵥ y) :
    ∃ V ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, V *ᵥ x = y := by
  classical
  have h0 : 0 < n := by omega
  set r : ℝ := ∑ i, ‖x i‖ ^ 2 with hr
  have hrx : (r : ℂ) = star x ⬝ᵥ x := hnorm x
  have hry : (r : ℂ) = star y ⬝ᵥ y := by rw [hrx, hxy]
  by_cases hr0 : r = 0
  · have hx : x = 0 := by
      funext i
      have : ‖x i‖ ^ 2 = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1
          (hr ▸ hr0) i (Finset.mem_univ _)
        exact this
      simpa using this
    have hy : y = 0 := by
      have hr' : (∑ i, ‖y i‖ ^ 2 : ℝ) = 0 := by
        have : ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) = 0 := by rw [hnorm, ← hry, hr0]; simp
        exact_mod_cast this
      funext i
      have : ‖y i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hr' i
          (Finset.mem_univ _)
      simpa using this
    refine ⟨1, ?_, by simp [hx, hy]⟩
    rw [Matrix.mem_specialUnitaryGroup_iff]
    exact ⟨one_mem _, by simp⟩
  have hrpos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
  set c : ℂ := ((Real.sqrt r : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]; exact_mod_cast (Real.sqrt_pos.2 hrpos).ne'
  have hcc : star c * c = r := by
    rw [hc, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hrpos.le]
  have hunit : ∀ w : Fin n → ℂ, star w ⬝ᵥ w = r → star (c⁻¹ • w) ⬝ᵥ (c⁻¹ • w) = 1 := by
    intro w hw
    rw [star_smul, smul_dotProduct, dotProduct_smul, hw, smul_eq_mul, smul_eq_mul,
      star_inv₀, ← mul_assoc, ← mul_inv, hcc]
    exact inv_mul_cancel₀ (by exact_mod_cast hr0)
  obtain ⟨W1, hW1, hW1e⟩ := exists_col h0 (c⁻¹ • x) (hunit x hrx.symm)
  obtain ⟨W2, hW2, hW2e⟩ := exists_col h0 (c⁻¹ • y) (hunit y hry.symm)
  set δ : ℂ := W2.det * (star W1).det with hδ
  have hδu : star δ * δ = 1 := by
    have h1 := (Matrix.det_of_mem_unitary hW1).2
    have h2 := (Matrix.det_of_mem_unitary hW2).2
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at hδ
    rw [hδ, star_mul', star_star]
    have e1 : star W1.det * W1.det = 1 := by rw [mul_comm]; simpa using h1
    have e2 : star W2.det * W2.det = 1 := by rw [mul_comm]; simpa using h2
    calc star W2.det * W1.det * (W2.det * star W1.det)
        = (star W2.det * W2.det) * (star W1.det * W1.det) := by ring
      _ = 1 := by rw [e1, e2, one_mul]
  let i1 : Fin n := ⟨1, by omega⟩
  let i0 : Fin n := ⟨0, h0⟩
  have hi : i1 ≠ i0 := by simp [i1, i0, Fin.ext_iff]
  let d : Fin n → ℂ := fun j => if j = i1 then star δ else 1
  have hd : ∀ j, star (d j) * d j = 1 := by
    intro j
    by_cases hj : j = i1
    · simp only [d, hj, if_true, star_star]
      rw [mul_comm]; exact hδu
    · simp [d, hj]
  have hD : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [show (fun j => (star d) j * d j) = fun _ => (1 : ℂ) from funext hd]
    exact Matrix.diagonal_one
  have hdetD : (Matrix.diagonal d).det = star δ := by
    rw [Matrix.det_diagonal]
    rw [Finset.prod_eq_single i1]
    · simp [d]
    · intro j _ hj; simp [d, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hDe : Matrix.diagonal d *ᵥ Pi.single i0 1 = Pi.single i0 1 := by
    rw [mulVec_single_one]
    funext j
    simp only [transpose_apply, diagonal_apply, Pi.single_apply]
    by_cases hj : j = i0
    · subst hj; simp [d, hi.symm]
    · simp [hj]
  refine ⟨W2 * Matrix.diagonal d * star W1, ?_, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨mul_mem (mul_mem hW2 hD) (Unitary.star_mem hW1), ?_⟩
    rw [Matrix.det_mul, Matrix.det_mul, hdetD]
    calc W2.det * star δ * (star W1).det = star δ * δ := by rw [hδ]; ring
      _ = 1 := hδu
  · have hxs : x = c • (c⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
    have hys : y = c • (c⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
    have hW1' : star W1 *ᵥ (c⁻¹ • x) = Pi.single i0 1 := by
      rw [← hW1e, mulVec_mulVec]
      have : star W1 * W1 = 1 := (Matrix.mem_unitaryGroup_iff').1 hW1
      rw [this, one_mulVec]
    rw [hxs, mulVec_smul, ← mulVec_mulVec, hW1', ← mulVec_mulVec, hDe, hW2e, ← hys]

end P57888

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_57888_c2.main := by
  intro n hn a b
  constructor
  · rintro ⟨U, hU, hz⟩
    have hb : b = Uᵀ *ᵥ a := by
      funext j
      have := hz (Pi.single j 1)
      simp only [OMA.S_mo_57888_c2.linForm, mulVec_single_one] at this
      rw [mulVec_transpose]
      simp only [vecMul, dotProduct]
      simpa [Pi.single_apply, transpose_apply] using this
    have hUt : Uᵀ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      Matrix.transpose_mem_unitaryGroup_iff.2
        ((Matrix.mem_specialUnitaryGroup_iff.1 hU).1)
    have := P57888.unitary_preserves _ hUt a
    rw [← hb, ← P57888.hnorm, ← P57888.hnorm] at this
    exact_mod_cast this.symm
  · intro h
    have hxy : star a ⬝ᵥ a = star b ⬝ᵥ b := by
      rw [← P57888.hnorm, ← P57888.hnorm, h]
    obtain ⟨V, hV, hVe⟩ := P57888.exists_SU hn a b hxy
    refine ⟨Vᵀ, ?_, fun z => ?_⟩
    · rw [Matrix.mem_specialUnitaryGroup_iff] at hV ⊢
      exact ⟨Matrix.transpose_mem_unitaryGroup_iff.2 hV.1, by rw [det_transpose]; exact hV.2⟩
    · show b ⬝ᵥ z = a ⬝ᵥ (Vᵀ *ᵥ z)
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hVe]
