import OMAStatements.S_mo_281070

open scoped BigOperators

namespace OMA.P_mo_281070

open OMA.S_mo_281070

private def koszulInt (p q : ℤ) : ℤ :=
  if (p * q) % 2 = 0 then 1 else -1

private lemma koszulSign_eq_cast (p q : ℤ) : koszulSign p q = (koszulInt p q : ℚ) := by
  unfold koszulSign koszulInt
  split_ifs <;> simp

private lemma mul_deg_basis :
    ∀ i j k : Fin 9,
      wedgeCoeff (monomialMask i) (monomialMask j) (monomialMask k) ≠ 0 →
        degree i + degree j = degree k := by
  decide

private lemma br_deg_basis :
    ∀ i j k : Fin 9,
      bracketCoeff (monomialMask i) (monomialMask j) (monomialMask k) ≠ 0 →
        degree i + degree j - 2 = degree k := by
  decide

private lemma comm_basis :
    ∀ i j k : Fin 9,
      wedgeCoeff (monomialMask i) (monomialMask j) (monomialMask k) =
        koszulInt (degree i) (degree j) *
          wedgeCoeff (monomialMask j) (monomialMask i) (monomialMask k) := by
  decide

set_option maxHeartbeats 2000000 in
private lemma assoc_basis :
    ∀ i j k m : Fin 9,
      (∑ r : Fin 9,
        wedgeCoeff (monomialMask i) (monomialMask j) (monomialMask r) *
        wedgeCoeff (monomialMask r) (monomialMask k) (monomialMask m)) =
      (∑ r : Fin 9,
        wedgeCoeff (monomialMask i) (monomialMask r) (monomialMask m) *
        wedgeCoeff (monomialMask j) (monomialMask k) (monomialMask r)) := by
  decide

private lemma skew_basis :
    ∀ i j k : Fin 9,
      bracketCoeff (monomialMask i) (monomialMask j) (monomialMask k) =
        -(koszulInt (degree i) (degree j) *
          bracketCoeff (monomialMask j) (monomialMask i) (monomialMask k)) := by
  decide

set_option maxHeartbeats 2000000 in
private lemma jacobi_basis :
    ∀ i j k m : Fin 9,
      (∑ r : Fin 9,
        bracketCoeff (monomialMask j) (monomialMask k) (monomialMask r) *
        bracketCoeff (monomialMask i) (monomialMask r) (monomialMask m)) =
      (∑ r : Fin 9,
        bracketCoeff (monomialMask i) (monomialMask j) (monomialMask r) *
        bracketCoeff (monomialMask r) (monomialMask k) (monomialMask m)) +
      koszulInt (degree i) (degree j) *
      (∑ r : Fin 9,
        bracketCoeff (monomialMask i) (monomialMask k) (monomialMask r) *
        bracketCoeff (monomialMask j) (monomialMask r) (monomialMask m)) := by
  decide

set_option maxHeartbeats 2000000 in
private lemma leibniz_basis :
    ∀ i j k m : Fin 9,
      (∑ r : Fin 9,
        wedgeCoeff (monomialMask j) (monomialMask k) (monomialMask r) *
        bracketCoeff (monomialMask i) (monomialMask r) (monomialMask m)) =
      (∑ r : Fin 9,
        bracketCoeff (monomialMask i) (monomialMask j) (monomialMask r) *
        wedgeCoeff (monomialMask r) (monomialMask k) (monomialMask m)) +
      koszulInt (degree i) (degree j) *
      (∑ r : Fin 9,
        bracketCoeff (monomialMask i) (monomialMask k) (monomialMask r) *
        wedgeCoeff (monomialMask j) (monomialMask r) (monomialMask m)) := by
  decide

private def evalBilin (coeff : ℕ → ℕ → ℕ → ℤ) : Cochains →ₗ[ℚ] Cochains →ₗ[ℚ] Cochains where
  toFun x :=
    { toFun := fun y => evaluate coeff x y
      map_add' := fun y₁ y₂ => by
        ext k; simp only [evaluate, Pi.add_apply]
        simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext k; simp only [evaluate, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y; ext k
    change evaluate coeff (x₁ + x₂) y k = evaluate coeff x₁ y k + evaluate coeff x₂ y k
    simp only [evaluate, Pi.add_apply]
    simp_rw [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext; intro y; ext k
    change evaluate coeff (c • x) y k = c * evaluate coeff x y k
    simp only [evaluate, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring

private def liftBilin (coeff : ℕ → ℕ → ℕ → ℤ) :
    Cohomology →ₗ[ℚ] Cohomology →ₗ[ℚ] Cohomology where
  toFun x := coordinates.symm.toLinearMap.comp
    ((evalBilin coeff (coordinates x)).comp coordinates.toLinearMap)
  map_add' x₁ x₂ := by
    ext y; simp [map_add]
  map_smul' c x := by
    ext y; simp [map_smul]

private lemma coordinates_liftBilin (coeff : ℕ → ℕ → ℕ → ℤ) (x y : Cohomology) :
    coordinates (liftBilin coeff x y) = evaluate coeff (coordinates x) (coordinates y) := by
  simp [liftBilin, evalBilin]

private lemma evaluate_assoc_eq (c₁ c₂ : ℕ → ℕ → ℕ → ℤ) (x y z : Cochains) (m : Fin 9) :
    evaluate c₂ (evaluate c₁ x y) z m =
      ∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        x i * y j * z k *
          ((∑ r : Fin 9, c₁ (monomialMask i) (monomialMask j) (monomialMask r) *
            c₂ (monomialMask r) (monomialMask k) (monomialMask m) : ℤ) : ℚ) := by
  simp only [evaluate, Int.cast_sum, Int.cast_mul]
  trans (∑ r : Fin 9, ∑ k : Fin 9, ∑ i : Fin 9, ∑ j : Fin 9,
      x i * y j * z k *
        ((c₁ (monomialMask i) (monomialMask j) (monomialMask r) : ℚ) *
         (c₂ (monomialMask r) (monomialMask k) (monomialMask m) : ℚ)))
  · apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _; ring
  · rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]

private lemma evaluate_right_eq (c₁ c₂ : ℕ → ℕ → ℕ → ℤ) (x y z : Cochains) (m : Fin 9) :
    evaluate c₁ x (evaluate c₂ y z) m =
      ∑ i : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
        x i * y j * z k *
          ((∑ r : Fin 9, c₂ (monomialMask j) (monomialMask k) (monomialMask r) *
            c₁ (monomialMask i) (monomialMask r) (monomialMask m) : ℤ) : ℚ) := by
  simp only [evaluate, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl; intro i _
  trans (∑ r : Fin 9, ∑ j : Fin 9, ∑ k : Fin 9,
      x i * y j * z k *
        ((c₂ (monomialMask j) (monomialMask k) (monomialMask r) : ℚ) *
         (c₁ (monomialMask i) (monomialMask r) (monomialMask m) : ℚ)))
  · apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]

private lemma wedge_nonzero :
    wedgeCoeff (monomialMask 0) (monomialMask 4) (monomialMask 8) ≠ 0 := by
  decide

private lemma bracket_nonzero :
    bracketCoeff (monomialMask 1) (monomialMask 3) (monomialMask 0) ≠ 0 := by
  decide

end OMA.P_mo_281070

theorem OMA.solution : type_of% @OMA.S_mo_281070.main := by
  let mul := OMA.P_mo_281070.liftBilin OMA.S_mo_281070.wedgeCoeff
  let br := OMA.P_mo_281070.liftBilin OMA.S_mo_281070.bracketCoeff
  refine ⟨mul, br, ?_, OMA.P_mo_281070.coordinates_liftBilin _,
    OMA.P_mo_281070.coordinates_liftBilin _, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- mul_degree
      intro p q x y hx hy k hk
      rw [OMA.P_mo_281070.coordinates_liftBilin]
      unfold OMA.S_mo_281070.evaluate
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      by_cases hi : OMA.S_mo_281070.degree i = p
      · by_cases hj : OMA.S_mo_281070.degree j = q
        · have hc : OMA.S_mo_281070.wedgeCoeff (OMA.S_mo_281070.monomialMask i)
              (OMA.S_mo_281070.monomialMask j) (OMA.S_mo_281070.monomialMask k) = 0 := by
            by_contra hne
            have := OMA.P_mo_281070.mul_deg_basis i j k hne
            omega
          simp [hc]
        · simp [hy j hj]
      · simp [hx i hi]
    · -- br_degree
      intro p q x y hx hy k hk
      rw [OMA.P_mo_281070.coordinates_liftBilin]
      unfold OMA.S_mo_281070.evaluate
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      by_cases hi : OMA.S_mo_281070.degree i = p
      · by_cases hj : OMA.S_mo_281070.degree j = q
        · have hc : OMA.S_mo_281070.bracketCoeff (OMA.S_mo_281070.monomialMask i)
              (OMA.S_mo_281070.monomialMask j) (OMA.S_mo_281070.monomialMask k) = 0 := by
            by_contra hne
            have := OMA.P_mo_281070.br_deg_basis i j k hne
            omega
          simp [hc]
        · simp [hy j hj]
      · simp [hx i hi]
    · -- comm
      intro p q x y hx hy
      apply OMA.S_mo_281070.coordinates.injective
      rw [map_smul, OMA.P_mo_281070.coordinates_liftBilin, OMA.P_mo_281070.coordinates_liftBilin]
      ext k
      simp only [OMA.S_mo_281070.evaluate, Pi.smul_apply, smul_eq_mul]
      conv_rhs => arg 2; rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      by_cases hi : OMA.S_mo_281070.degree i = p
      · by_cases hj : OMA.S_mo_281070.degree j = q
        · have h := congrArg (Int.cast (R := ℚ)) (OMA.P_mo_281070.comm_basis i j k)
          rw [hi, hj, Int.cast_mul, ← OMA.P_mo_281070.koszulSign_eq_cast] at h
          rw [h]; ring
        · simp [hy j hj]
      · simp [hx i hi]
    · -- assoc
      intro x y z
      apply OMA.S_mo_281070.coordinates.injective
      rw [OMA.P_mo_281070.coordinates_liftBilin, OMA.P_mo_281070.coordinates_liftBilin,
        OMA.P_mo_281070.coordinates_liftBilin, OMA.P_mo_281070.coordinates_liftBilin]
      ext m
      rw [OMA.P_mo_281070.evaluate_assoc_eq, OMA.P_mo_281070.evaluate_right_eq]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro k _
      have h := OMA.P_mo_281070.assoc_basis i j k m
      have h' : (∑ r : Fin 9,
          OMA.S_mo_281070.wedgeCoeff (OMA.S_mo_281070.monomialMask j)
            (OMA.S_mo_281070.monomialMask k) (OMA.S_mo_281070.monomialMask r) *
          OMA.S_mo_281070.wedgeCoeff (OMA.S_mo_281070.monomialMask i)
            (OMA.S_mo_281070.monomialMask r) (OMA.S_mo_281070.monomialMask m)) =
        ∑ r : Fin 9,
          OMA.S_mo_281070.wedgeCoeff (OMA.S_mo_281070.monomialMask i)
            (OMA.S_mo_281070.monomialMask r) (OMA.S_mo_281070.monomialMask m) *
          OMA.S_mo_281070.wedgeCoeff (OMA.S_mo_281070.monomialMask j)
            (OMA.S_mo_281070.monomialMask k) (OMA.S_mo_281070.monomialMask r) := by
        apply Finset.sum_congr rfl; intro r _; ring
      rw [h', ← h]
    · -- skew
      intro p q x y hx hy
      apply OMA.S_mo_281070.coordinates.injective
      rw [map_neg, map_smul, OMA.P_mo_281070.coordinates_liftBilin, OMA.P_mo_281070.coordinates_liftBilin]
      ext k
      simp only [OMA.S_mo_281070.evaluate, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      conv_rhs => arg 1; arg 2; rw [Finset.sum_comm]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro j _
      by_cases hi : OMA.S_mo_281070.degree i = p
      · by_cases hj : OMA.S_mo_281070.degree j = q
        · have h := congrArg (Int.cast (R := ℚ)) (OMA.P_mo_281070.skew_basis i j k)
          rw [hi, hj, Int.cast_neg, Int.cast_mul, ← OMA.P_mo_281070.koszulSign_eq_cast] at h
          rw [h]; ring
        · simp [hy j hj]
      · simp [hx i hi]
    · -- jacobi
      intro p q r x y z hx hy _
      apply OMA.S_mo_281070.coordinates.injective
      rw [map_add, map_smul]
      dsimp only [br]
      simp only [OMA.P_mo_281070.coordinates_liftBilin]
      ext m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [OMA.P_mo_281070.evaluate_right_eq, OMA.P_mo_281070.evaluate_assoc_eq,
        OMA.P_mo_281070.evaluate_right_eq]
      conv_rhs => arg 2; arg 2; rw [Finset.sum_comm]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      by_cases hi : OMA.S_mo_281070.degree i = p
      · by_cases hj : OMA.S_mo_281070.degree j = q
        · have h := congrArg (Int.cast (R := ℚ)) (OMA.P_mo_281070.jacobi_basis i j k m)
          rw [hi, hj, Int.cast_add, Int.cast_mul, ← OMA.P_mo_281070.koszulSign_eq_cast] at h
          rw [h]; ring
        · simp [hy j hj]
      · simp [hx i hi]
    · -- leibniz
      intro p q r x y z hx hy _
      apply OMA.S_mo_281070.coordinates.injective
      rw [map_add, map_smul]
      dsimp only [mul, br]
      simp only [OMA.P_mo_281070.coordinates_liftBilin]
      ext m
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [OMA.P_mo_281070.evaluate_right_eq, OMA.P_mo_281070.evaluate_assoc_eq,
        OMA.P_mo_281070.evaluate_right_eq]
      conv_rhs => arg 2; arg 2; rw [Finset.sum_comm]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      by_cases hi : OMA.S_mo_281070.degree i = p
      · by_cases hj : OMA.S_mo_281070.degree j = q
        · have h := congrArg (Int.cast (R := ℚ)) (OMA.P_mo_281070.leibniz_basis i j k m)
          rw [hi, hj, Int.cast_add, Int.cast_mul, ← OMA.P_mo_281070.koszulSign_eq_cast] at h
          rw [h]; ring
        · simp [hy j hj]
      · simp [hx i hi]
  · -- mul ≠ 0
    refine ⟨OMA.S_mo_281070.coordinates.symm (Pi.single 0 1),
      OMA.S_mo_281070.coordinates.symm (Pi.single 4 1), ?_⟩
    intro h0
    have h1 := congrArg (fun z => OMA.S_mo_281070.coordinates z 8) h0
    rw [map_zero, OMA.P_mo_281070.coordinates_liftBilin] at h1
    simp only [LinearEquiv.apply_symm_apply, OMA.S_mo_281070.evaluate, Pi.zero_apply,
      Pi.single_apply] at h1
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact OMA.P_mo_281070.wedge_nonzero (Int.cast_eq_zero.mp h1)
  · -- br ≠ 0
    refine ⟨OMA.S_mo_281070.coordinates.symm (Pi.single 1 1),
      OMA.S_mo_281070.coordinates.symm (Pi.single 3 1), ?_⟩
    intro h0
    have h1 := congrArg (fun z => OMA.S_mo_281070.coordinates z 0) h0
    rw [map_zero, OMA.P_mo_281070.coordinates_liftBilin] at h1
    simp only [LinearEquiv.apply_symm_apply, OMA.S_mo_281070.evaluate, Pi.zero_apply,
      Pi.single_apply] at h1
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact OMA.P_mo_281070.bracket_nonzero (Int.cast_eq_zero.mp h1)
