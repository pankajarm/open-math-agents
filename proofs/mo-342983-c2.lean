import OMAStatements.S_mo_342983_c2
import Mathlib

namespace W342983
open OMA.S_mo_342983_c2 LaurentPolynomial Polynomial

variable {k : Type} [Field k] {m : ℕ}

theorem key {p q : Polynomial k} (h : T 1 * toLaurent p = invert (toLaurent q)) : p = 0 := by
  have hz : toLaurent p = 0 := by
    have e : T 1 * toLaurent p = 0 := by
      apply LaurentPolynomial.ext
      intro a
      by_cases ha : 0 < a
      · rw [h, invert_apply, LaurentPolynomial.coeff_toLaurent]
        rw [Finsupp.mapDomain_of_notMem_range]
        · rfl
        · rintro ⟨n, hn⟩
          simp at hn
          omega
      · have e2 : T 1 * toLaurent p = toLaurent (X * p) := by
          rw [map_mul, Polynomial.toLaurent_X]
        rw [e2]
        by_cases h0 : a = 0
        · subst h0
          have := Finsupp.mapDomain_apply (f := ((↑) : ℕ → ℤ)) Nat.cast_injective
            (X * p).toFinsupp.coeff 0
          rw [LaurentPolynomial.coeff_toLaurent]
          refine Eq.trans this ?_
          exact Polynomial.coeff_X_mul_zero p
        · rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
          · rfl
          · rintro ⟨n, hn⟩
            simp at hn
            omega
    have := congrArg (fun f => T (-1) * f) e
    simpa [← mul_assoc, ← T_add] using this
  exact Polynomial.toLaurent_eq_zero.1 hz

theorem inv_of_triv (M : Matrix (Fin m) (Fin m) k) (h : IsTrivialBundle (transition M)) :
    IsUnit M := by
  obtain ⟨A, B, h⟩ := h
  by_contra hM
  have hd : M.det = 0 := by
    by_contra h0; exact hM ((Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 h0))
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  let v : Fin m ⊕ Unit → Polynomial k := Sum.elim (fun i => Polynomial.C (c i)) 0
  have hv : Matrix.vecMul (fun i => toLaurent (v i)) (transition M) =
      fun i => T 1 * toLaurent (v i) := by
    ext1 j
    rcases j with j | j
    · simp [Matrix.vecMul, dotProduct, transition, Matrix.fromBlocks, v, Matrix.diagonal_apply,
        -T_mul, T_mul 1 (LaurentPolynomial.C _)]
    · simp only [Matrix.vecMul, dotProduct, transition, Fintype.sum_sum_type, v, Sum.elim_inl,
        Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, mul_zero,
        Finset.mul_sum, Polynomial.toLaurent_C]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have := congrFun hc j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, this, map_zero, zero_mul]
  have h1 : ∀ j, (Matrix.vecMul v A.val) j = 0 := by
    intro j
    apply key (q := Matrix.vecMul v B.val j)
    have h4 := congrFun (congrArg (Matrix.vecMul (fun i => toLaurent (v i))) h) j
    rw [← Matrix.vecMul_vecMul, hv] at h4
    have hv2 : ∀ i, toLaurent (v i) = invert (toLaurent (v i)) := by
      rintro (i | i) <;> simp [v]
    have h5 : Matrix.vecMul (fun i => toLaurent (v i))
        (B.val.map (fun p => invert (toLaurent p))) j =
        invert (toLaurent (Matrix.vecMul v B.val j)) := by
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [← hv2]
    rw [← h5, ← h4]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply, Finset.mul_sum,
      mul_assoc]
  have h2 : Matrix.vecMul v A.val = 0 := funext h1
  have h3 : v = 0 := by
    have := congrArg (fun w => Matrix.vecMul w (A⁻¹).val) h2
    simpa [Matrix.vecMul_vecMul, ← Units.val_mul] using this
  apply hc0
  ext i
  have := congrFun h3 (Sum.inl i)
  simpa [v] using this

noncomputable def A1 (k : Type) [Field k] (m : ℕ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) (Polynomial k) :=
  Matrix.fromBlocks
    (Matrix.of fun i j => if i < j then -X ^ ((j : ℕ) - 1 - i) else 0)
    (Matrix.of fun i _ => -X ^ (m - 1 - (i : ℕ)))
    (Matrix.of fun _ j => X ^ (j : ℕ))
    (Matrix.of fun _ _ => X ^ m)

noncomputable def B1 (k : Type) [Field k] (m : ℕ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) (Polynomial k) :=
  Matrix.fromBlocks
    (Matrix.of fun i j => if j ≤ i then X ^ ((i : ℕ) - j) else 0)
    0
    (Matrix.of fun _ j => X ^ (m - (j : ℕ)))
    1

noncomputable def D1 (M : Matrix (Fin m) (Fin m) k) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) (Polynomial k) :=
  Matrix.fromBlocks (M.map Polynomial.C) 0 0 1

theorem det_tr (M : Matrix (Fin m) (Fin m) k) : (transition M).det = 1 := by
  rw [transition, Matrix.det_fromBlocks_zero₂₁]
  simp [T_pow, ← T_add, -T_mul]

theorem detB : (B1 k m).det = 1 := by
  rw [B1, Matrix.det_fromBlocks_zero₁₂, Matrix.det_of_lowerTriangular]
  · simp
  · intro i j hij
    have : i < j := hij
    simp [not_le.2 this]

theorem et : transition (1 : Matrix (Fin m) (Fin m) k) = Matrix.fromBlocks
      (Matrix.diagonal fun _ => T 1) (Matrix.of fun (i : Fin m) (_ : Unit) => T (-(i : ℤ))) 0
      (Matrix.of fun _ _ => T (-(m : ℤ))) := by
  have hs : ∀ i : Fin m, ∑ j : Fin m, LaurentPolynomial.C ((1 : Matrix (Fin m) (Fin m) k) i j) *
      T (-(j : ℤ)) = T (-(i : ℤ)) := by
    intro i
    simp [Matrix.one_apply, apply_ite, ite_mul]
  unfold transition
  simp only [hs]

theorem mulAB : transition (1 : Matrix (Fin m) (Fin m) k) * (A1 k m).map toLaurent =
    (B1 k m).map (fun p => invert (toLaurent p)) := by
  rw [et]
  ext1 i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, A1, B1, Matrix.map_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.univ_unique, Finset.sum_singleton,
      map_neg, Polynomial.toLaurent_X_pow, Matrix.zero_apply, map_zero,
      Finset.sum_const_zero, zero_add, ← T_add, Matrix.one_apply_eq, invert_T, mul_neg, map_one]
  · by_cases h : i < j
    · have h' : (i : ℕ) < j := h
      rw [if_pos h, if_neg (not_le.2 h)]
      simp only [map_neg, Polynomial.toLaurent_X_pow, mul_neg, ← T_add, map_zero]
      rw [neg_add_eq_zero]
      congr 1; omega
    · have h' : (j : ℕ) ≤ i := not_lt.1 h
      rw [if_neg h, if_pos (not_lt.1 h)]
      simp only [Polynomial.toLaurent_X_pow, invert_T, map_zero, mul_zero, zero_add]
      congr 1; omega
  · have := i.2
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), neg_add_eq_zero]; congr 1; omega
  · have := j.2
    congr 1; omega
  · simp [-T_mul, ← T_add]

theorem comm (M : Matrix (Fin m) (Fin m) k) :
    transition M * (D1 M).map toLaurent = (D1 M).map toLaurent * transition 1 := by
  have d : (D1 M).map toLaurent = Matrix.fromBlocks (M.map LaurentPolynomial.C) 0 0 1 := by
    rw [D1, Matrix.fromBlocks_map]
    congr 1 <;> ext1 i j <;> simp
  rw [et, d]
  ext1 i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, transition, Matrix.diagonal_apply, -T_mul,
      T_mul 1 (LaurentPolynomial.C _)]

theorem triv_of_inv (M : Matrix (Fin m) (Fin m) k) (h : IsUnit M) :
    IsTrivialBundle (transition M) := by
  have hD : IsUnit (D1 M) := by
    rw [Matrix.isUnit_iff_isUnit_det, D1, Matrix.det_fromBlocks_zero₂₁]
    simp only [Matrix.det_one, mul_one]
    have := ((Matrix.isUnit_iff_isUnit_det M).1 h).map (Polynomial.C)
    rwa [RingHom.map_det] at this
  have hA : IsUnit (A1 k m) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h2 := congrArg Matrix.det (mulAB (k := k) (m := m))
    rw [Matrix.det_mul, det_tr, one_mul] at h2
    have e1 : ((A1 k m).map toLaurent).det = toLaurent (A1 k m).det :=
      (RingHom.map_det (toLaurent : Polynomial k →+* _) _).symm
    have e2 : ((B1 k m).map (fun p => invert (toLaurent p))).det =
        invert (toLaurent (B1 k m).det) :=
      (RingHom.map_det (((invert : LaurentPolynomial k ≃ₐ[k] _) :
        LaurentPolynomial k →+* LaurentPolynomial k).comp
          (toLaurent : Polynomial k →+* _)) _).symm
    rw [e1, e2, detB, map_one, map_one] at h2
    have : (A1 k m).det = 1 := Polynomial.toLaurent_injective (by rw [h2, map_one])
    rw [this]; exact isUnit_one
  have hB : IsUnit (B1 k m) := by
    rw [Matrix.isUnit_iff_isUnit_det, detB]; exact isUnit_one
  obtain ⟨D, hD⟩ := hD
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  refine ⟨D * A, D * B, ?_⟩
  have m1 : ∀ P Q : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) (Polynomial k),
      (P * Q).map toLaurent = P.map toLaurent * Q.map toLaurent := fun P Q =>
    Matrix.map_mul (f := (toLaurent : Polynomial k →+* _))
  have m2 : ∀ P Q : Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) (Polynomial k),
      (P * Q).map (fun p => invert (toLaurent p)) =
        P.map (fun p => invert (toLaurent p)) * Q.map (fun p => invert (toLaurent p)) := fun P Q =>
    Matrix.map_mul (f := (((invert : LaurentPolynomial k ≃ₐ[k] _) :
        LaurentPolynomial k →+* LaurentPolynomial k).comp (toLaurent : Polynomial k →+* _)))
  have m3 : (D1 M).map (fun p => invert (toLaurent p)) = (D1 M).map toLaurent := by
    ext1 i j
    rcases i with i | i <;> rcases j with j | j <;> simp [D1]
  rw [Units.val_mul, Units.val_mul, hD, hA, hB, m1, m2, m3, ← Matrix.mul_assoc, comm,
    Matrix.mul_assoc, mulAB]

end W342983

theorem OMA.solution : type_of% @OMA.S_mo_342983_c2.main :=
  ⟨fun k _ m M => ⟨W342983.det_tr M, W342983.inv_of_triv M, W342983.triv_of_inv M⟩,
   fun k _ _ m => Nat.card_congr <| (Equiv.subtypeEquivRight fun M =>
      ⟨W342983.inv_of_triv M, W342983.triv_of_inv M⟩).trans
      ⟨fun x => x.2.unit, fun u => ⟨u.1, u.isUnit⟩, fun x => by simp, fun u => by ext; simp⟩⟩
