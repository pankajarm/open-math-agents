import OMAStatements.S_mo_281165
import Mathlib

namespace OMA.W254

open Matrix

theorem inner_toE {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (u w : Fin d → ℝ) :
    inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)) (B.toEuclideanLin (WithLp.toLp 2 w)) =
      u ⬝ᵥ (B *ᵥ w) := by
  simp only [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Matrix.toEuclideanLin, mul_comm]

theorem normsq_toE {d : ℕ} (u : Fin d → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ^ 2 = u ⬝ᵥ u := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

theorem diag {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    OMA.S_mo_281165.leastGain B * ‖x‖ ^ 2 ≤ inner ℝ x (B.toEuclideanLin x) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : x = 0 := Subsingleton.elim _ _
    subst this; simp
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  set T := B.toEuclideanLin with hTdef
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.1
  have hpos : ∀ y : EuclideanSpace ℝ (Fin d), 0 ≤ inner ℝ (T y) y := by
    intro y
    rw [real_inner_comm]
    have := hB.dotProduct_mulVec_nonneg (WithLp.ofLp y)
    have h2 := inner_toE B (WithLp.ofLp y) (WithLp.ofLp y)
    simp only [WithLp.toLp_ofLp] at h2
    rw [hTdef, h2]; simpa using this
  set μ : ℝ := ⨅ y : {y : EuclideanSpace ℝ (Fin d) // y ≠ 0},
    RCLike.re (inner ℝ (T y) (y : EuclideanSpace ℝ (Fin d))) / ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2
    with hμ
  have hbdd : BddBelow (Set.range fun y : {y : EuclideanSpace ℝ (Fin d) // y ≠ 0} =>
      RCLike.re (inner ℝ (T y) (y : EuclideanSpace ℝ (Fin d))) /
        ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact div_nonneg (by simpa using hpos y) (by positivity)
  have hμ0 : 0 ≤ μ := by
    have : Nonempty {y : EuclideanSpace ℝ (Fin d) // y ≠ 0} := by
      obtain ⟨y, hy⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
      exact ⟨⟨y, hy⟩⟩
    exact le_ciInf fun y => div_nonneg (by simpa using hpos y) (by positivity)
  have hev := hT.hasEigenvalue_iInf_of_finiteDimensional
  rw [← hμ] at hev
  obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
  have hTw : T w = μ • w := hw.apply_eq_smul
  have hw0 : w ≠ 0 := hw.2
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  set u := ‖w‖⁻¹ • w with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw]
  have hTu : ‖T u‖ = μ := by
    rw [hu, map_smul, hTw, smul_comm, norm_smul, hun, Real.norm_eq_abs, abs_of_nonneg hμ0, mul_one]
  have hc : OMA.S_mo_281165.leastGain B ≤ μ := by
    unfold OMA.S_mo_281165.leastGain
    refine csInf_le ⟨0, ?_⟩ ⟨u, hun, hTu.symm⟩
    rintro r ⟨z, _, rfl⟩
    exact norm_nonneg _
  by_cases hx : x = 0
  · subst hx; simp
  have hle : μ ≤ RCLike.re (inner ℝ (T x) x) / ‖x‖ ^ 2 :=
    ciInf_le hbdd (⟨x, hx⟩ : {y : EuclideanSpace ℝ (Fin d) // y ≠ 0})
  have hxpos : 0 < ‖x‖ ^ 2 := by positivity
  rw [le_div_iff₀ hxpos] at hle
  have : RCLike.re (inner ℝ (T x) x) = inner ℝ x (T x) := by
    rw [real_inner_comm]; rfl
  rw [this] at hle
  calc OMA.S_mo_281165.leastGain B * ‖x‖ ^ 2 ≤ μ * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc hxpos.le
    _ ≤ _ := hle

theorem off {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    -(‖x‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖) ≤
      inner ℝ x (B.toEuclideanLin y) := by
  have h1 := abs_real_inner_le_norm x (B.toEuclideanLin.toContinuousLinearMap y)
  have h2 := B.toEuclideanLin.toContinuousLinearMap.le_opNorm y
  have h3 : ‖x‖ * ‖B.toEuclideanLin.toContinuousLinearMap y‖ ≤
      ‖x‖ * (‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖y‖) :=
    mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h4 := neg_abs_le (inner ℝ x (B.toEuclideanLin.toContinuousLinearMap y))
  have h5 : B.toEuclideanLin.toContinuousLinearMap y = B.toEuclideanLin y := rfl
  rw [h5] at h1 h3 h4
  linarith

end OMA.W254

namespace OMA.W254

open Matrix

theorem quad {n d : ℕ} (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (x : Fin n × Fin d → ℝ) :
    star x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, inner ℝ (WithLp.toLp 2 (fun a => x (i, a)) : EuclideanSpace ℝ (Fin d))
      ((OMA.S_mo_281165.block A i j).toEuclideanLin (WithLp.toLp 2 (fun b => x (j, b)))) := by
  simp only [inner_toE]
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum,
    OMA.S_mo_281165.block, submatrix_apply]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]

theorem term {n d : ℕ} (A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) (side : Fin n → Bool)
    (hd : ∀ i, (OMA.S_mo_281165.block A i i).PosSemidef)
    (hb : ∀ i j, i ≠ j → side i = side j → OMA.S_mo_281165.block A i j = 0)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    ((if side i then (1:ℝ) else -1) * ‖X i‖) * OMA.S_mo_281165.condensed A i j *
      ((if side j then (1:ℝ) else -1) * ‖X j‖) ≤
      inner ℝ (X i) ((OMA.S_mo_281165.block A i j).toEuclideanLin (X j)) := by
  by_cases hij : i = j
  · subst hij
    have h := diag _ (hd i) (X i)
    simp only [OMA.S_mo_281165.condensed, if_true]
    have hs : (if side i then (1:ℝ) else -1) * (if side i then (1:ℝ) else -1) = 1 := by
      split_ifs <;> norm_num
    calc ((if side i then (1:ℝ) else -1) * ‖X i‖) * OMA.S_mo_281165.leastGain (OMA.S_mo_281165.block A i i) *
          ((if side i then (1:ℝ) else -1) * ‖X i‖)
        = ((if side i then (1:ℝ) else -1) * (if side i then (1:ℝ) else -1)) *
          (OMA.S_mo_281165.leastGain (OMA.S_mo_281165.block A i i) * ‖X i‖ ^ 2) := by ring
      _ = _ := by rw [hs, one_mul]
      _ ≤ _ := h
  · by_cases hs : side i = side j
    · have h0 := hb i j hij hs
      simp only [OMA.S_mo_281165.condensed, hij, if_false, h0, map_zero, LinearMap.zero_apply,
        inner_zero_right]
      simp
    · have h := off (OMA.S_mo_281165.block A i j) (X i) (X j)
      simp only [OMA.S_mo_281165.condensed, hij, if_false]
      have hm : (if side i then (1:ℝ) else -1) * (if side j then (1:ℝ) else -1) = -1 := by
        cases hi : side i <;> cases hj : side j <;> simp_all
      calc ((if side i then (1:ℝ) else -1) * ‖X i‖) *
            ‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ *
            ((if side j then (1:ℝ) else -1) * ‖X j‖)
          = ((if side i then (1:ℝ) else -1) * (if side j then (1:ℝ) else -1)) *
            (‖X i‖ * ‖(OMA.S_mo_281165.block A i j).toEuclideanLin.toContinuousLinearMap‖ *
              ‖X j‖) := by ring
        _ = _ := by rw [hm]; ring
        _ ≤ _ := h

end OMA.W254

theorem OMA.solution : type_of% @OMA.S_mo_281165.main := by
  intro n d A side hA hd hb hM
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x => ?_
  rw [OMA.W254.quad]
  set X : Fin n → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun a => x (i, a))
  let y : Fin n → ℝ := fun i => (if side i then (1:ℝ) else -1) * ‖X i‖
  have h0 := hM.dotProduct_mulVec_nonneg y
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h0
  refine le_trans h0 (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  have := OMA.W254.term A side hd hb X i j
  calc y i * (OMA.S_mo_281165.condensed A i j * y j)
      = y i * OMA.S_mo_281165.condensed A i j * y j := by ring
    _ ≤ _ := this
