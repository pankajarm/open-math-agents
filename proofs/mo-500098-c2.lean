import OMAStatements.S_mo_500098_c2

/-!
Proof of `OMA.S_mo_500098_c2.main`.
Credit: @pankajarm; parent statement statements/mo-500098.lean by @yhay81 (pull request 129312);
parent proof proofs/mo-500098.lean by @DanielZagaynov (pull request 202858).
-/

namespace OMA.S_mo_500098_c2

/-! ### Part 1: Basic matrix, determinant, and projection lemmas -/

private lemma map_mul_zmod (N : ℕ) (M1 M2 : Matrix (Fin 2) (Fin 2) ℤ) :
    (M1 * M2).map (Int.cast : ℤ → ZMod N) =
      M1.map (Int.cast : ℤ → ZMod N) * M2.map (Int.cast : ℤ → ZMod N) :=
  Matrix.map_mul (f := Int.castRingHom (ZMod N))

private lemma map_mul_rat (M1 M2 : Matrix (Fin 2) (Fin 2) ℤ) :
    (M1 * M2).map (Int.cast : ℤ → ℚ) =
      M1.map (Int.cast : ℤ → ℚ) * M2.map (Int.cast : ℤ → ℚ) :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma intToGLQ_val (A : GL (Fin 2) ℤ) :
    ((intToGLQ A : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) :=
  rfl

private lemma intToGLQ_inv_val (A : GL (Fin 2) ℤ) :
    (((intToGLQ A)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) :=
  rfl

private lemma det_eq_one_or_neg_one (A : GL (Fin 2) ℤ) :
    Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∨
      Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
  have h1 : Matrix.det ((A : Matrix (Fin 2) (Fin 2) ℤ) *
      ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) = 1 := by
    have hm : (A : Matrix (Fin 2) (Fin 2) ℤ) *
        ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := A.mul_inv
    rw [hm, Matrix.det_one]
  rw [Matrix.det_mul] at h1
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h

private lemma projInt_eq_iff (A B : GL (Fin 2) ℤ) :
    projInt A = projInt B ↔ A = B ∨ A = -B := by
  constructor
  · intro h
    change QuotientGroup.mk' scalarCenter (intToGLQ A) =
      QuotientGroup.mk' scalarCenter (intToGLQ B) at h
    rw [QuotientGroup.mk'_eq_mk'] at h
    obtain ⟨S, hS, hSA⟩ := h
    obtain ⟨q, hq⟩ := hS
    have hAB : intToGLQ (A⁻¹ * B) = S := by
      rw [map_mul, map_inv]
      have := congrArg ((intToGLQ A)⁻¹ * ·) hSA
      simpa [mul_assoc] using this.symm
    have hmat : ((A⁻¹ * B : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) =
        (q : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      rw [← intToGLQ_val, hAB, hq]
    have h00 : ((((A⁻¹ * B : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ℚ) = (q : ℚ) := by
      have := congrFun (congrFun hmat 0) 0
      simpa using this
    set c : ℤ := ((A⁻¹ * B : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0
    have hmat_int : ((A⁻¹ * B : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        c • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
      ext i j
      have hij := congrFun (congrFun hmat i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
      rw [← h00] at hij
      by_cases h' : i = j
      · subst h'
        simp only [↓reduceIte, mul_one] at hij ⊢
        exact_mod_cast hij
      · simp only [h', ↓reduceIte, mul_zero] at hij ⊢
        exact_mod_cast hij
    have hdet_eq : Matrix.det ((A⁻¹ * B : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = c ^ 2 := by
      rw [hmat_int, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    have hdet_pm := det_eq_one_or_neg_one (A⁻¹ * B)
    rw [hdet_eq] at hdet_pm
    have hc : c = 1 ∨ c = -1 := by
      rcases hdet_pm with h1 | hm1
      · have hmul : c * c = 1 := by linarith [sq c]
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
      · exfalso
        have : 0 ≤ c ^ 2 := sq_nonneg c
        linarith
    rcases hc with hc1 | hcm1
    · left
      rw [hc1] at hmat_int
      have h1 : A⁻¹ * B = 1 := Units.ext (by simpa using hmat_int)
      have := congrArg (A * ·) h1
      simpa [mul_assoc] using this.symm
    · right
      rw [hcm1] at hmat_int
      have h1 : A⁻¹ * B = -1 := Units.ext (by simpa using hmat_int)
      have := congrArg (A * ·) h1
      have hAB' : B = -A := by simpa [mul_assoc] using this
      rw [hAB', neg_neg]
  · rintro (rfl | rfl)
    · rfl
    · change QuotientGroup.mk' scalarCenter (intToGLQ (-B)) =
        QuotientGroup.mk' scalarCenter (intToGLQ B)
      rw [QuotientGroup.mk'_eq_mk']
      refine ⟨-1, ⟨-1, by simp⟩, ?_⟩
      apply Units.ext
      ext i j
      simp [intToGLQ_val]

private lemma scalarCenter_le_preGammaPGL (N : ℕ) : scalarCenter ≤ preGammaPGL N := by
  rintro A ⟨q, hA⟩
  have hAinv : ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      ((q⁻¹ : ℚˣ) : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    have hmul : (A : Matrix (Fin 2) (Fin 2) ℚ) *
        ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := A.mul_inv
    rw [hA, Matrix.smul_mul, Matrix.one_mul] at hmul
    have := congrArg (((q⁻¹ : ℚˣ) : ℚ) • ·) hmul
    simpa [smul_smul, Units.inv_mul] using this
  constructor
  · intro X
    refine ⟨X, ?_, rfl⟩
    rw [hA, hAinv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    simp
  · intro X
    refine ⟨X, ?_, rfl⟩
    rw [hA, hAinv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    simp

private lemma mem_GammaPGL_iff (N : ℕ) (A : GL (Fin 2) ℚ) :
    projPGL A ∈ GammaPGL N ↔ A ∈ preGammaPGL N := by
  constructor
  · rintro ⟨B, hB, hEq⟩
    change QuotientGroup.mk' scalarCenter B = QuotientGroup.mk' scalarCenter A at hEq
    rw [QuotientGroup.mk'_eq_mk'] at hEq
    obtain ⟨S, hS, hSA⟩ := hEq
    rw [← hSA]
    exact (preGammaPGL N).mul_mem hB (scalarCenter_le_preGammaPGL N hS)
  · intro hA
    exact ⟨A, hA, rfl⟩

/-! ### Part 2: Primitive clearing — adjoint-preserving GL₂(ℚ) elements lie in PGL₂(ℤ) -/

private lemma rat_mul_nat_eq_int (r : ℚ) (L : ℕ) (hdvd : r.den ∣ L) :
    ∃ z : ℤ, (L : ℚ) * r = (z : ℚ) := by
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * r.num, ?_⟩
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  rw [hk]
  push_cast
  have hr : (r.den : ℚ) * r = (r.num : ℚ) := by
    have hnd := Rat.num_div_den r
    calc (r.den : ℚ) * r = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by rw [hnd]
      _ = (r.num : ℚ) := mul_div_cancel₀ _ hden
  calc (r.den : ℚ) * (k : ℚ) * r = (k : ℚ) * ((r.den : ℚ) * r) := by ring
    _ = (k : ℚ) * (r.num : ℚ) := by rw [hr]

private lemma exists_gl2_int_rep {A : GL (Fin 2) ℚ}
    (hpres : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, ∃ Y : Matrix (Fin 2) (Fin 2) ℤ,
      (A : Matrix (Fin 2) (Fin 2) ℚ) * X.map (Int.cast : ℤ → ℚ) *
        ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = Y.map (Int.cast : ℤ → ℚ)) :
    ∃ A0 : GL (Fin 2) ℤ, projInt A0 = projPGL A := by
  set Mq : Matrix (Fin 2) (Fin 2) ℚ := (A : Matrix (Fin 2) (Fin 2) ℚ)
  let L : ℕ := (Mq 0 0).den * (Mq 0 1).den * (Mq 1 0).den * (Mq 1 1).den
  have hL_pos : 0 < L := by
    have h00 : 0 < (Mq 0 0).den := (Mq 0 0).den_pos
    have h01 : 0 < (Mq 0 1).den := (Mq 0 1).den_pos
    have h10 : 0 < (Mq 1 0).den := (Mq 1 0).den_pos
    have h11 : 0 < (Mq 1 1).den := (Mq 1 1).den_pos
    positivity
  have hdvd : ∀ i j : Fin 2, (Mq i j).den ∣ L := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [L]
    · change (Mq 0 0).den ∣ _; exact ⟨(Mq 0 1).den * (Mq 1 0).den * (Mq 1 1).den, by ring⟩
    · change (Mq 0 1).den ∣ _; exact ⟨(Mq 0 0).den * (Mq 1 0).den * (Mq 1 1).den, by ring⟩
    · change (Mq 1 0).den ∣ _; exact ⟨(Mq 0 0).den * (Mq 0 1).den * (Mq 1 1).den, by ring⟩
    · change (Mq 1 1).den ∣ _; exact ⟨(Mq 0 0).den * (Mq 0 1).den * (Mq 1 0).den, by ring⟩
  have hclear : ∃ M0 : Matrix (Fin 2) (Fin 2) ℤ,
      M0.map (Int.cast : ℤ → ℚ) = (L : ℚ) • Mq := by
    choose f hf using fun i j => rat_mul_nat_eq_int (Mq i j) L (hdvd i j)
    refine ⟨Matrix.of f, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hf i j).symm
  obtain ⟨M0, hM0⟩ := hclear
  let g : ℕ := Nat.gcd (Nat.gcd (M0 0 0).natAbs (M0 0 1).natAbs)
    (Nat.gcd (M0 1 0).natAbs (M0 1 1).natAbs)
  have hg_pos : 0 < g := by
    by_contra hg0
    have hgz : g = 0 := Nat.eq_zero_of_not_pos hg0
    have h1 : Nat.gcd (M0 0 0).natAbs (M0 0 1).natAbs = 0 :=
      (Nat.gcd_eq_zero_iff.mp hgz).1
    have h2 : Nat.gcd (M0 1 0).natAbs (M0 1 1).natAbs = 0 :=
      (Nat.gcd_eq_zero_iff.mp hgz).2
    have h00 : M0 0 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h1).1
    have h01 : M0 0 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h1).2
    have h10 : M0 1 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h2).1
    have h11 : M0 1 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h2).2
    have hM0_zero : M0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
    have hLq_zero : (L : ℚ) • Mq = 0 := by
      rw [← hM0, hM0_zero]
      ext i j; simp
    have hLne : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL_pos)
    have hMq_zero : Mq = 0 := (smul_eq_zero.mp hLq_zero).resolve_left hLne
    have hmul : Mq * ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := A.mul_inv
    rw [hMq_zero, Matrix.zero_mul] at hmul
    have := congrFun (congrFun hmul 0) 0
    norm_num at this
  have hg_dvd : ∀ i j : Fin 2, (g : ℤ) ∣ M0 i j := by
    intro i j
    have hn : g ∣ (M0 i j).natAbs := by
      fin_cases i <;> fin_cases j
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.mpr hn
  let M : Matrix (Fin 2) (Fin 2) ℤ := fun i j => M0 i j / (g : ℤ)
  have hM_mul : ∀ i j : Fin 2, (g : ℤ) * M i j = M0 i j := fun i j =>
    Int.mul_ediv_cancel' (hg_dvd i j)
  have hM_prim : ∀ p : ℕ, Nat.Prime p → ¬ (∀ i j : Fin 2, (p : ℤ) ∣ M i j) := by
    intro p hp hall
    have hpg : ∀ i j : Fin 2, p * g ∣ (M0 i j).natAbs := by
      intro i j
      have h1 : ((p * g : ℕ) : ℤ) ∣ M0 i j := by
        obtain ⟨t, ht⟩ := hall i j
        refine ⟨t, ?_⟩
        push_cast
        calc M0 i j = (g : ℤ) * M i j := (hM_mul i j).symm
          _ = (g : ℤ) * ((p : ℤ) * t) := by rw [ht]
          _ = (p : ℤ) * (g : ℤ) * t := by ring
      exact Int.natCast_dvd.mp h1
    have hpg_dvd_g : p * g ∣ g := by
      refine Nat.dvd_gcd (Nat.dvd_gcd (hpg 0 0) (hpg 0 1)) (Nat.dvd_gcd (hpg 1 0) (hpg 1 1))
    have hle : p * g ≤ g := Nat.le_of_dvd hg_pos hpg_dvd_g
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  let q : ℚ := (L : ℚ) / (g : ℚ)
  have hq_ne : q ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hL_pos))
    (Nat.cast_ne_zero.mpr (ne_of_gt hg_pos))
  have hM_eq_qA : M.map (Int.cast : ℤ → ℚ) = q • Mq := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : (g : ℚ) * (M i j : ℚ) = (L : ℚ) * Mq i j := by
      have hm := congrArg (Int.cast (R := ℚ)) (hM_mul i j)
      push_cast at hm
      have h0 := congrFun (congrFun hM0 i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h0
      exact hm.trans h0
    have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    dsimp only [q]
    field_simp [hgq]
    simpa [mul_comm] using h1
  set a : ℤ := M 0 0
  set b : ℤ := M 0 1
  set c : ℤ := M 1 0
  set d : ℤ := M 1 1
  set D : ℤ := a * d - b * c
  have hdetM : M.det = D := by
    rw [Matrix.det_fin_two]
  have hD_ne : D ≠ 0 := by
    intro hD0
    have hdetq : (M.map (Int.cast : ℤ → ℚ)).det = 0 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.map_apply]
      have hD0' : ((a * d - b * c : ℤ) : ℚ) = 0 := by exact_mod_cast hD0
      push_cast at hD0'
      exact hD0'
    rw [hM_eq_qA, Matrix.det_smul, Fintype.card_fin] at hdetq
    have hdetA : Mq.det ≠ 0 := by
      intro h0
      have hmul : Mq * ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = 1 := A.mul_inv
      have := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at this
      exact zero_ne_one this
    rcases mul_eq_zero.mp hdetq with hq2 | hA0
    · exact hq_ne (eq_zero_of_pow_eq_zero hq2)
    · exact hdetA hA0
  have hDq_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
  let Madj : Matrix (Fin 2) (Fin 2) ℤ := !![d, -b; -c, a]
  have hM_Madj : M * Madj = D • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Madj, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, D] <;> ring
  have hAinv_eq : ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (q / (D : ℚ)) • Madj.map (Int.cast : ℤ → ℚ) := by
    have hmul1 : Mq * ((q / (D : ℚ)) • Madj.map (Int.cast : ℤ → ℚ)) = 1 := by
      have h1 : (M.map (Int.cast : ℤ → ℚ)) * (Madj.map (Int.cast : ℤ → ℚ)) =
          (D : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
        rw [← map_mul_rat, hM_Madj]
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp
      rw [hM_eq_qA, Matrix.smul_mul] at h1
      calc Mq * ((q / (D : ℚ)) • Madj.map (Int.cast : ℤ → ℚ))
          = (1 / (D : ℚ)) • (q • (Mq * Madj.map (Int.cast : ℤ → ℚ))) := by
              rw [Matrix.mul_smul, smul_smul]; congr 1; ring
        _ = (1 / (D : ℚ)) • ((D : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by rw [h1]
        _ = 1 := by rw [smul_smul, one_div_mul_cancel hDq_ne, one_smul]
    calc ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)
        = ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
            (Mq * ((q / (D : ℚ)) • Madj.map (Int.cast : ℤ → ℚ))) := by rw [hmul1, Matrix.mul_one]
      _ = (((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * Mq) *
            ((q / (D : ℚ)) • Madj.map (Int.cast : ℤ → ℚ)) := by rw [Matrix.mul_assoc]
      _ = (q / (D : ℚ)) • Madj.map (Int.cast : ℤ → ℚ) := by
            have hinv : ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) * Mq = 1 := A.inv_mul
            rw [hinv, Matrix.one_mul]
  have hconj_eq : ∀ X : Matrix (Fin 2) (Fin 2) ℤ,
      Mq * X.map (Int.cast : ℤ → ℚ) * ((A⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        ((D : ℚ)⁻¹) • (M * X * Madj).map (Int.cast : ℤ → ℚ) := by
    intro X
    have h1 : Mq = q⁻¹ • M.map (Int.cast : ℤ → ℚ) := by
      rw [hM_eq_qA, smul_smul, inv_mul_cancel₀ hq_ne, one_smul]
    rw [h1, hAinv_eq]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← map_mul_rat, ← map_mul_rat]
    congr 1
    field_simp [hq_ne, hDq_ne]
  have hD_dvd_conj : ∀ (X : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin 2),
      D ∣ (M * X * Madj) i j := by
    intro X i j
    obtain ⟨Y, hY⟩ := hpres X
    rw [hconj_eq X] at hY
    have hij := congrFun (congrFun hY i) j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
    have hmul : (((M * X * Madj) i j : ℤ) : ℚ) = (D : ℚ) * (Y i j : ℚ) := by
      have := congrArg ((D : ℚ) * ·) hij
      rw [← mul_assoc, mul_inv_cancel₀ hDq_ne, one_mul] at this
      exact this
    refine ⟨Y i j, ?_⟩
    exact_mod_cast hmul
  have hDa : D ∣ a ^ 2 := by
    have h := hD_dvd_conj !![0, 1; 0, 0] 0 1
    have hval : (M * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * Madj) 0 1 = a ^ 2 := by
      simp only [Madj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [a]; ring
    rwa [hval] at h
  have hDc : D ∣ c ^ 2 := by
    have h := hD_dvd_conj !![0, 1; 0, 0] 1 0
    have hval : (M * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * Madj) 1 0 = -(c ^ 2) := by
      simp only [Madj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [c]; ring
    rw [hval] at h
    exact dvd_neg.mp h
  have hDb : D ∣ b ^ 2 := by
    have h := hD_dvd_conj !![0, 0; 1, 0] 0 1
    have hval : (M * (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * Madj) 0 1 = -(b ^ 2) := by
      simp only [Madj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [b]; ring
    rw [hval] at h
    exact dvd_neg.mp h
  have hDd : D ∣ d ^ 2 := by
    have h := hD_dvd_conj !![0, 0; 1, 0] 1 0
    have hval : (M * (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * Madj) 1 0 = d ^ 2 := by
      simp only [Madj, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [d]; ring
    rwa [hval] at h
  have hD_abs : D.natAbs = 1 := by
    by_contra hne1
    let p : ℕ := D.natAbs.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hpD : (p : ℤ) ∣ D := Int.natCast_dvd.mpr (Nat.minFac_dvd D.natAbs)
    have hpin : ∀ x : ℤ, D ∣ x ^ 2 → (p : ℤ) ∣ x := by
      intro x hDx
      have hpx2 : (p : ℤ) ∣ x ^ 2 := dvd_trans hpD hDx
      have hpx2_nat : p ∣ x.natAbs ^ 2 := by
        have := Int.natCast_dvd.mp hpx2
        simpa [Int.natAbs_pow] using this
      exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hpx2_nat)
    have hall : ∀ i j : Fin 2, (p : ℤ) ∣ M i j := by
      intro i j
      fin_cases i <;> fin_cases j
      · exact hpin a hDa
      · exact hpin b hDb
      · exact hpin c hDc
      · exact hpin d hDd
    exact hM_prim p hp hall
  have hD_pm : D = 1 ∨ D = -1 := Int.natAbs_eq_iff.mp hD_abs
  have hD_sq : D * D = 1 := by
    rcases hD_pm with h | h <;> simp [h]
  have hMadj_M : Madj * M = D • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Madj, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, D] <;> ring
  let A0 : GL (Fin 2) ℤ :=
    ⟨M, D • Madj,
      by rw [Matrix.mul_smul, hM_Madj, smul_smul, hD_sq, one_smul],
      by rw [Matrix.smul_mul, hMadj_M, smul_smul, hD_sq, one_smul]⟩
  refine ⟨A0, ?_⟩
  change QuotientGroup.mk' scalarCenter (intToGLQ A0) = QuotientGroup.mk' scalarCenter A
  rw [QuotientGroup.mk'_eq_mk']
  let qu : ℚˣ := Units.mk0 q hq_ne
  let Sq : GL (Fin 2) ℚ :=
    ⟨(qu⁻¹ : ℚ) • 1, (qu : ℚ) • 1,
      by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ qu.ne_zero, one_smul],
      by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ qu.ne_zero, one_smul]⟩
  refine ⟨Sq, ⟨qu⁻¹, rfl⟩, ?_⟩
  apply Units.ext
  change (M.map (Int.cast : ℤ → ℚ)) * ((qu⁻¹ : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ)) = Mq
  rw [hM_eq_qA, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have hqi : (qu⁻¹ : ℚ) * q = 1 := inv_mul_cancel₀ hq_ne
  rw [hqi, one_smul]

/-! ### Part 3: Characterization of GammaPGL N and explicit matrix realization -/

private lemma gl2_int_mem_preGammaPGL_iff (N : ℕ) (A : GL (Fin 2) ℤ) :
    intToGLQ A ∈ preGammaPGL N ↔
      ∃ lam : ZMod N, (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) = lam • 1 := by
  constructor
  · intro hA
    have hcomm : ∀ X : Matrix (Fin 2) (Fin 2) ℤ,
        (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) *
          X.map (Int.cast : ℤ → ZMod N) =
        X.map (Int.cast : ℤ → ZMod N) *
          (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) := by
      intro X
      obtain ⟨Y, hY1, hY2⟩ := hA.1 X
      have hY_eq : Y = (A : Matrix (Fin 2) (Fin 2) ℤ) * X *
          ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext i j
        have hij := congrFun (congrFun hY1 i) j
        have hmul : ((A : Matrix (Fin 2) (Fin 2) ℤ) * X *
            ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℚ) =
            ((intToGLQ A : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
              X.map (Int.cast : ℤ → ℚ) *
              (((intToGLQ A)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
          rw [map_mul_rat, map_mul_rat, intToGLQ_val, intToGLQ_inv_val]
        rw [← hmul] at hij
        simp only [Matrix.map_apply] at hij
        exact_mod_cast hij.symm
      rw [hY_eq, map_mul_zmod, map_mul_zmod] at hY2
      have hinv : ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) *
          (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) = 1 := by
        rw [← map_mul_zmod]
        have h1 : ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
            (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 := A.inv_mul
        rw [h1]
        simp [Matrix.map_one]
      calc (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) *
            X.map (Int.cast : ℤ → ZMod N)
          = (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) *
            X.map (Int.cast : ℤ → ZMod N) *
            (((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) *
              (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N)) := by
                rw [hinv, Matrix.mul_one]
        _ = ((A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) *
            X.map (Int.cast : ℤ → ZMod N) *
            ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N)) *
            (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) := by
                simp [Matrix.mul_assoc]
        _ = X.map (Int.cast : ℤ → ZMod N) *
            (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) := by rw [hY2]
    have hE01 := hcomm !![0, 1; 0, 0]
    have hE10 := hcomm !![0, 0; 1, 0]
    have hc0 : (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod N) = 0 := by
      have := congrFun (congrFun hE01 1) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have had : (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) =
        (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) := by
      have := congrFun (congrFun hE01 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have hb0 : (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ZMod N) = 0 := by
      have := congrFun (congrFun hE10 0) 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    refine ⟨(((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc0, hb0, had]
  · rintro ⟨lam, hlam⟩
    have hinv_lam : lam • ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.cast : ℤ → ZMod N) = 1 := by
      have h1 : ((A : Matrix (Fin 2) (Fin 2) ℤ) *
          ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ZMod N) = 1 := by
        have hm : (A : Matrix (Fin 2) (Fin 2) ℤ) *
            ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := A.mul_inv
        rw [hm]
        simp [Matrix.map_one]
      rw [map_mul_zmod, hlam, Matrix.smul_mul, Matrix.one_mul] at h1
      exact h1
    constructor
    · intro X
      refine ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) * X *
          ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ), ?_, ?_⟩
      · rw [map_mul_rat, map_mul_rat, intToGLQ_val, intToGLQ_inv_val]
      · rw [map_mul_zmod, map_mul_zmod, hlam, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_mul, ← Matrix.mul_smul, hinv_lam, Matrix.mul_one]
    · intro X
      refine ⟨((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * X *
          (A : Matrix (Fin 2) (Fin 2) ℤ), ?_, ?_⟩
      · rw [map_mul_rat, map_mul_rat, intToGLQ_val, intToGLQ_inv_val]
      · rw [map_mul_zmod, map_mul_zmod, hlam, Matrix.mul_smul, Matrix.mul_one,
          ← Matrix.smul_mul, hinv_lam, Matrix.one_mul]

private lemma mem_GammaPGL_char (N : ℕ) (g : PGL2Q) :
    g ∈ GammaPGL N ↔
      ∃ (A : GL (Fin 2) ℤ) (lam : ZMod N),
        projInt A = g ∧
        (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) = lam • 1 := by
  constructor
  · intro hg
    obtain ⟨B, hB, rfl⟩ := hg
    have hpres : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, ∃ Y : Matrix (Fin 2) (Fin 2) ℤ,
        (B : Matrix (Fin 2) (Fin 2) ℚ) * X.map (Int.cast : ℤ → ℚ) *
          ((B⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = Y.map (Int.cast : ℤ → ℚ) :=
      fun X => let ⟨Y, hY1, _⟩ := hB.1 X; ⟨Y, hY1⟩
    obtain ⟨A, hA⟩ := exists_gl2_int_rep hpres
    have hA_mem : intToGLQ A ∈ preGammaPGL N := by
      rw [← mem_GammaPGL_iff]
      change projInt A ∈ GammaPGL N
      rw [hA, mem_GammaPGL_iff]
      exact hB
    obtain ⟨lam, hlam⟩ := (gl2_int_mem_preGammaPGL_iff N A).mp hA_mem
    exact ⟨A, lam, hA, hlam⟩
  · rintro ⟨A, lam, rfl, hlam⟩
    rw [projInt, MonoidHom.comp_apply, mem_GammaPGL_iff, gl2_int_mem_preGammaPGL_iff]
    exact ⟨lam, hlam⟩

private lemma exists_matrix_of_sq_eq_int (N : ℕ) (l eps : ℤ)
    (heps : eps = 1 ∨ eps = -1) (hdvd : (N : ℤ) ∣ l ^ 2 - eps) :
    ∃ A : GL (Fin 2) ℤ,
      (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = l ∧
      Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ) = eps ∧
      (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) = (l : ZMod N) • 1 := by
  obtain ⟨s, hs⟩ := hdvd
  have hsq : l ^ 2 = eps + (N : ℤ) * s := by linarith
  have heps2 : eps ^ 2 = 1 := by rcases heps with rfl | rfl <;> norm_num
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    !![l, (N : ℤ); -eps * (N : ℤ) * s ^ 2, l - eps * (N : ℤ) * l * s]
  let Minv : Matrix (Fin 2) (Fin 2) ℤ :=
    eps • !![l - eps * (N : ℤ) * l * s, -(N : ℤ); eps * (N : ℤ) * s ^ 2, l]
  have hdet : M.det = eps := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc l * (l - eps * (N : ℤ) * l * s) - (N : ℤ) * (-eps * (N : ℤ) * s ^ 2)
        = l ^ 2 - eps * (N : ℤ) * l ^ 2 * s + eps * (N : ℤ) ^ 2 * s ^ 2 := by ring
      _ = (eps + (N : ℤ) * s) - eps * (N : ℤ) * (eps + (N : ℤ) * s) * s +
            eps * (N : ℤ) ^ 2 * s ^ 2 := by rw [hsq]
      _ = eps + (N : ℤ) * s * (1 - eps ^ 2) := by ring
      _ = eps := by rw [heps2]; ring
  have hmul1 : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
    · calc l * (eps * (l - eps * (N : ℤ) * l * s)) + (N : ℤ) * (eps * (eps * (N : ℤ) * s ^ 2))
          = eps * (l ^ 2 - eps * (N : ℤ) * l ^ 2 * s + eps * (N : ℤ) ^ 2 * s ^ 2) := by ring
        _ = eps * ((eps + (N : ℤ) * s) - eps * (N : ℤ) * (eps + (N : ℤ) * s) * s +
              eps * (N : ℤ) ^ 2 * s ^ 2) := by rw [hsq]
        _ = eps ^ 2 + eps * (N : ℤ) * s * (1 - eps ^ 2) := by ring
        _ = 1 := by rw [heps2]; ring
    · ring
    · ring
    · calc eps * (N : ℤ) * s ^ 2 * (eps * (N : ℤ)) +
            (l - eps * (N : ℤ) * l * s) * (eps * l)
          = eps * (l ^ 2 - eps * (N : ℤ) * l ^ 2 * s + eps * (N : ℤ) ^ 2 * s ^ 2) := by ring
        _ = eps * ((eps + (N : ℤ) * s) - eps * (N : ℤ) * (eps + (N : ℤ) * s) * s +
              eps * (N : ℤ) ^ 2 * s ^ 2) := by rw [hsq]
        _ = eps ^ 2 + eps * (N : ℤ) * s * (1 - eps ^ 2) := by ring
        _ = 1 := by rw [heps2]; ring
  have hmul2 : Minv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]
    · calc eps * (l - eps * (N : ℤ) * l * s) * l + eps * (N : ℤ) * (eps * (N : ℤ) * s ^ 2)
          = eps * (l ^ 2 - eps * (N : ℤ) * l ^ 2 * s + eps * (N : ℤ) ^ 2 * s ^ 2) := by ring
        _ = eps * ((eps + (N : ℤ) * s) - eps * (N : ℤ) * (eps + (N : ℤ) * s) * s +
              eps * (N : ℤ) ^ 2 * s ^ 2) := by rw [hsq]
        _ = eps ^ 2 + eps * (N : ℤ) * s * (1 - eps ^ 2) := by ring
        _ = 1 := by rw [heps2]; ring
    · ring
    · ring
    · calc eps * (eps * (N : ℤ) * s ^ 2) * (N : ℤ) +
            eps * l * (l - eps * (N : ℤ) * l * s)
          = eps * (l ^ 2 - eps * (N : ℤ) * l ^ 2 * s + eps * (N : ℤ) ^ 2 * s ^ 2) := by ring
        _ = eps * ((eps + (N : ℤ) * s) - eps * (N : ℤ) * (eps + (N : ℤ) * s) * s +
              eps * (N : ℤ) ^ 2 * s ^ 2) := by rw [hsq]
        _ = eps ^ 2 + eps * (N : ℤ) * s * (1 - eps ^ 2) := by ring
        _ = 1 := by rw [heps2]; ring
  refine ⟨⟨M, Minv, hmul1, hmul2⟩, rfl, hdet, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M]

private lemma exists_matrix_of_sq_eq (N : ℕ) (hN : 1 ≤ N) (lam : ZMod N) (eps : ℤ)
    (heps : eps = 1 ∨ eps = -1) (hsq : lam ^ 2 = (eps : ZMod N)) :
    ∃ A : GL (Fin 2) ℤ,
      Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ) = eps ∧
      (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) = lam • 1 := by
  have : NeZero N := ⟨by omega⟩
  let l : ℤ := (lam.val : ℤ)
  have hl : (l : ZMod N) = lam := by
    simp [l]
  have hdvd : (N : ℤ) ∣ l ^ 2 - eps := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hl, hsq, sub_self]
  obtain ⟨A, _, hdet, hmap⟩ := exists_matrix_of_sq_eq_int N l eps heps hdvd
  rw [hl] at hmap
  exact ⟨A, hdet, hmap⟩

private lemma imageGL_le_GammaPGL (N : ℕ) : imageGL N ≤ GammaPGL N := by
  rintro g ⟨B, hB, rfl⟩
  rw [mem_GammaPGL_char]
  refine ⟨B, 1, rfl, ?_⟩
  rw [one_smul]
  exact hB

private lemma GammaPGL_eq_imageGL_iff (N : ℕ) (hN : 1 ≤ N) :
    GammaPGL N = imageGL N ↔
      ∀ lam : ZMod N, (lam ^ 2 = 1 ∨ lam ^ 2 = -1) → (lam = 1 ∨ lam = -1) := by
  constructor
  · intro heq lam hsq
    have hex : ∃ A : GL (Fin 2) ℤ,
        (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) = lam • 1 := by
      rcases hsq with h1 | hm1
      · obtain ⟨A, _, hmap⟩ := exists_matrix_of_sq_eq N hN lam 1 (Or.inl rfl) (by simpa using h1)
        exact ⟨A, hmap⟩
      · obtain ⟨A, _, hmap⟩ := exists_matrix_of_sq_eq N hN lam (-1) (Or.inr rfl) (by simpa using hm1)
        exact ⟨A, hmap⟩
    obtain ⟨A, hmap⟩ := hex
    have hg : projInt A ∈ GammaPGL N := (mem_GammaPGL_char N (projInt A)).mpr ⟨A, lam, rfl, hmap⟩
    rw [heq] at hg
    obtain ⟨B, hB, hBA⟩ := hg
    rcases (projInt_eq_iff B A).mp hBA with rfl | rfl
    · left
      have h00 := congrFun (congrFun hmap 0) 0
      have hB00 := congrFun (congrFun hB 0) 0
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h00 hB00
      exact h00.symm.trans hB00
    · right
      have h00 := congrFun (congrFun hmap 0) 0
      have hB00 := congrFun (congrFun hB 0) 0
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h00 hB00
      have hneg : ((((-A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) =
          -(((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) := by
        simp
      rw [hneg, h00] at hB00
      have := congrArg Neg.neg hB00
      simpa using this
  · intro hall
    apply le_antisymm _ (imageGL_le_GammaPGL N)
    intro g hg
    obtain ⟨A, lam, rfl, hmap⟩ := (mem_GammaPGL_char N g).mp hg
    have hdet_mod : lam ^ 2 = ((Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ) : ℤ) : ZMod N) := by
      have h00 := congrFun (congrFun hmap 0) 0
      have h01 := congrFun (congrFun hmap 0) 1
      have h10 := congrFun (congrFun hmap 1) 0
      have h11 := congrFun (congrFun hmap 1) 1
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h00 h01 h10 h11
      simp only [↓reduceIte, mul_one] at h00 h11
      simp only [Fin.zero_ne_one, ↓reduceIte, mul_zero] at h01
      simp only [Ne.symm Fin.zero_ne_one, ↓reduceIte, mul_zero] at h10
      rw [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_mul, h00, h01, h10, h11]
      ring
    have hsq : lam ^ 2 = 1 ∨ lam ^ 2 = -1 := by
      rcases det_eq_one_or_neg_one A with h1 | hm1
      · left; rw [hdet_mod, h1]; simp
      · right; rw [hdet_mod, hm1]; simp
    rcases hall lam hsq with rfl | rfl
    · refine ⟨A, ?_, rfl⟩
      change (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) = 1
      simpa using hmap
    · refine ⟨-A, ?_, ?_⟩
      · change ((-A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod N) = 1
        ext i j
        have hij := congrFun (congrFun hmap i) j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul] at hij
        simp only [Matrix.map_apply, Units.val_neg, Matrix.neg_apply, Int.cast_neg]
        rw [hij, neg_neg]
      · exact (projInt_eq_iff (-A) A).mpr (Or.inr rfl)

/-! ### Part 4: Finite index of GammaPGL N inside any subgroup of PGL₂(ℤ) -/

private lemma finiteIndex_GammaPGL_of_le {N : ℕ} (hN : 1 ≤ N) {Δ : Subgroup PGL2Q}
    (hint : Δ ≤ Subgroup.map projInt ⊤) :
    ((GammaPGL N).subgroupOf Δ).FiniteIndex := by
  have : NeZero N := ⟨by omega⟩
  let red : GL (Fin 2) ℤ →* GL (Fin 2) (ZMod N) :=
    Units.map (RingHom.mapMatrix (Int.castRingHom (ZMod N))).toMonoidHom
  have hker : red.ker = GammaGLInt N := by
    ext A
    simp only [MonoidHom.mem_ker, Units.ext_iff]
    rfl
  have hfin_gl : Finite (GL (Fin 2) ℤ ⧸ GammaGLInt N) := by
    rw [← hker]
    exact Finite.of_injective _ (QuotientGroup.kerLift_injective red)
  let K : Subgroup (GL (Fin 2) ℤ) := Subgroup.comap projInt (GammaPGL N)
  have hleK : GammaGLInt N ≤ K := by
    intro A hA
    exact imageGL_le_GammaPGL N ⟨A, hA, rfl⟩
  let qmap : (GL (Fin 2) ℤ ⧸ GammaGLInt N) → (GL (Fin 2) ℤ ⧸ K) :=
    Quotient.lift (fun A : GL (Fin 2) ℤ => (A : GL (Fin 2) ℤ ⧸ K)) (by
      intro A B hrel
      apply QuotientGroup.eq.mpr
      exact hleK (QuotientGroup.leftRel_apply.mp hrel))
  have hqmap_surj : Function.Surjective qmap := by
    intro y
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨(A : GL (Fin 2) ℤ ⧸ GammaGLInt N), rfl⟩
  have hfin_K : Finite (GL (Fin 2) ℤ ⧸ K) := Finite.of_surjective qmap hqmap_surj
  -- Embed Δ ⧸ (GammaPGL N).subgroupOf Δ into GL₂(ℤ) ⧸ K
  have hrep : ∀ d : Δ, ∃ A : GL (Fin 2) ℤ, projInt A = (d : PGL2Q) := by
    intro d
    obtain ⟨A, _, hA⟩ := hint d.2
    exact ⟨A, hA⟩
  choose lift hlift using hrep
  let embed : (Δ ⧸ (GammaPGL N).subgroupOf Δ) → (GL (Fin 2) ℤ ⧸ K) :=
    Quotient.lift (fun d : Δ => (lift d : GL (Fin 2) ℤ ⧸ K)) (by
      intro d1 d2 hrel
      have hmem : d1⁻¹ * d2 ∈ (GammaPGL N).subgroupOf Δ := QuotientGroup.leftRel_apply.mp hrel
      rw [Subgroup.mem_subgroupOf] at hmem
      apply QuotientGroup.eq.mpr
      change projInt ((lift d1)⁻¹ * lift d2) ∈ GammaPGL N
      rw [map_mul, map_inv, hlift d1, hlift d2]
      exact hmem)
  have hembed_inj : Function.Injective embed := by
    intro x y hxy
    obtain ⟨d1, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨d2, rfl⟩ := QuotientGroup.mk_surjective y
    apply QuotientGroup.eq.mpr
    rw [Subgroup.mem_subgroupOf]
    have hmem : (lift d1)⁻¹ * lift d2 ∈ K := QuotientGroup.eq.mp hxy
    change projInt ((lift d1)⁻¹ * lift d2) ∈ GammaPGL N at hmem
    rw [map_mul, map_inv, hlift d1, hlift d2] at hmem
    exact hmem
  have hfin_quot : Finite (Δ ⧸ (GammaPGL N).subgroupOf Δ) :=
    Finite.of_injective embed hembed_inj
  refine ⟨?_⟩
  rw [Subgroup.index]
  exact Nat.card_pos.ne'

/-! ### Part 5: Milne Exercise 4.3 and full classification of imageSL M -/

private lemma isCongruence_imageSL_of_special (M : ℕ) (hM : 1 ≤ M)
    (hspec : (∃ k : ℕ, M = 2 ^ k) ∨
      (∃ p e : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ (M = p ^ e ∨ M = 2 * p ^ e))) :
    IsCongruencePGL2 (imageSL M) := by
  have hle : GammaPGL (4 * M) ≤ imageSL M := by
    intro g hg
    obtain ⟨A, lam, rfl, hmap⟩ := (mem_GammaPGL_char (4 * M) g).mp hg
    have : NeZero (4 * M) := ⟨by omega⟩
    let l : ℤ := (lam.val : ℤ)
    have hl : (l : ZMod (4 * M)) = lam := by simp [l]
    have hdet_mod : (l : ZMod (4 * M)) ^ 2 = ((Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ) : ℤ) : ZMod (4 * M)) := by
      have h00 := congrFun (congrFun hmap 0) 0
      have h01 := congrFun (congrFun hmap 0) 1
      have h10 := congrFun (congrFun hmap 1) 0
      have h11 := congrFun (congrFun hmap 1) 1
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← hl] at h00 h01 h10 h11
      simp only [↓reduceIte, mul_one] at h00 h11
      simp only [Fin.zero_ne_one, ↓reduceIte, mul_zero] at h01
      simp only [Ne.symm Fin.zero_ne_one, ↓reduceIte, mul_zero] at h10
      rw [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_mul, h00, h01, h10, h11]
      ring
    have hdvd_det : ((4 * M : ℕ) : ℤ) ∣ l ^ 2 - Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, hdet_mod, sub_self]
    have hdet1 : Matrix.det (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rcases det_eq_one_or_neg_one A with h1 | hm1
      · exact h1
      · exfalso
        rw [hm1] at hdvd_det
        have h4M : (4 : ℤ) ∣ ((4 * M : ℕ) : ℤ) := ⟨(M : ℤ), by push_cast; ring⟩
        have h4 : (4 : ℤ) ∣ l ^ 2 + 1 := dvd_trans h4M (by simpa using hdvd_det)
        have h4z : ((l ^ 2 + 1 : ℤ) : ZMod 4) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (l ^ 2 + 1) 4).mpr h4
        have h4z' : (l : ZMod 4) ^ 2 + 1 = 0 := by simpa using h4z
        have hno4 : ∀ z : ZMod 4, z ^ 2 + 1 ≠ 0 := by decide
        exact hno4 (l : ZMod 4) h4z'
    rw [hdet1] at hdvd_det
    have h4M_dvd : ((4 * M : ℕ) : ℤ) ∣ (l - 1) * (l + 1) := by
      have : (l - 1) * (l + 1) = l ^ 2 - 1 := by ring
      rw [this]
      exact hdvd_det
    have hl_odd : (2 : ℤ) ∣ l - 1 ∧ (2 : ℤ) ∣ l + 1 := by
      have h2M : (2 : ℤ) ∣ ((4 * M : ℕ) : ℤ) := ⟨(2 * M : ℤ), by push_cast; ring⟩
      have h2 : (2 : ℤ) ∣ l ^ 2 - 1 := dvd_trans h2M hdvd_det
      have h2z : ((l ^ 2 - 1 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (l ^ 2 - 1) 2).mpr h2
      have h2z' : (l : ZMod 2) ^ 2 - 1 = 0 := by simpa using h2z
      have h2dec : ∀ z : ZMod 2, z ^ 2 - 1 = 0 → z = 1 := by decide
      have hl1 : (l : ZMod 2) = 1 := h2dec (l : ZMod 2) h2z'
      constructor
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (l - 1) 2).mp (by simp [hl1])
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (l + 1) 2).mp (by simp [hl1]; decide)
    have hM_dvd : (M : ℤ) ∣ l - 1 ∨ (M : ℤ) ∣ l + 1 := by
      rcases hspec with ⟨k, rfl⟩ | ⟨p, e, hp, hp2, rfl | rfl⟩
      · obtain ⟨u, hu⟩ := hl_odd.1
        have hu1 : l + 1 = 2 * (u + 1) := by linarith
        have hmul : (4 : ℤ) * ((2 ^ k : ℕ) : ℤ) ∣ (4 : ℤ) * (u * (u + 1)) := by
          have h1 : (l - 1) * (l + 1) = 4 * (u * (u + 1)) := by rw [hu, hu1]; ring
          rw [← h1]
          simpa [Nat.cast_mul] using h4M_dvd
        have h2k : ((2 ^ k : ℕ) : ℤ) ∣ u * (u + 1) :=
          (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hmul
        have h2k_nat : 2 ^ k ∣ u.natAbs * (u + 1).natAbs := by
          have := Int.natCast_dvd.mp h2k
          simpa [Int.natAbs_mul] using this
        by_cases hu_even : 2 ∣ u.natAbs
        · left
          have hodd : ¬ (2 ∣ (u + 1).natAbs) := by
            intro h2u1
            have h1 : (2 : ℤ) ∣ u := Int.natCast_dvd.mpr hu_even
            have h2 : (2 : ℤ) ∣ u + 1 := Int.natCast_dvd.mpr h2u1
            have h3 : (2 : ℤ) ∣ (u + 1) - u := dvd_sub h2 h1
            norm_num at h3
          have hcop : Nat.Coprime (2 ^ k) (u + 1).natAbs :=
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).pow_left k
          have hdiv : 2 ^ k ∣ u.natAbs := hcop.dvd_of_dvd_mul_right h2k_nat
          have hdivZ : ((2 ^ k : ℕ) : ℤ) ∣ u := Int.natCast_dvd.mpr hdiv
          rw [hu]
          exact dvd_mul_of_dvd_right hdivZ 2
        · right
          have hcop : Nat.Coprime (2 ^ k) u.natAbs :=
            ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hu_even).pow_left k
          have hdiv : 2 ^ k ∣ (u + 1).natAbs := hcop.dvd_of_dvd_mul_left h2k_nat
          have hdivZ : ((2 ^ k : ℕ) : ℤ) ∣ u + 1 := Int.natCast_dvd.mpr hdiv
          rw [hu1]
          exact dvd_mul_of_dvd_right hdivZ 2
      · have hpe : ((p ^ e : ℕ) : ℤ) ∣ (l - 1) * (l + 1) :=
          dvd_trans ⟨(4 : ℤ), by push_cast; ring⟩ h4M_dvd
        have hpe_nat : p ^ e ∣ (l - 1).natAbs * (l + 1).natAbs := by
          have := Int.natCast_dvd.mp hpe
          simpa [Int.natAbs_mul] using this
        by_cases hpl : p ∣ (l - 1).natAbs
        · left
          have hnot : ¬ (p ∣ (l + 1).natAbs) := by
            intro hpr
            have h1 : (p : ℤ) ∣ l - 1 := Int.natCast_dvd.mpr hpl
            have h2 : (p : ℤ) ∣ l + 1 := Int.natCast_dvd.mpr hpr
            have h3 : (p : ℤ) ∣ (l + 1) - (l - 1) := dvd_sub h2 h1
            have h4 : (p : ℤ) ∣ 2 := by simpa [show (l + 1) - (l - 1) = 2 by ring] using h3
            have h5 : p ∣ 2 := Int.natCast_dvd.mp h4
            have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h5
            have hp2' := hp.two_le
            omega
          have hcop : Nat.Coprime (p ^ e) (l + 1).natAbs :=
            ((hp.coprime_iff_not_dvd).mpr hnot).pow_left e
          exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right hpe_nat)
        · right
          have hcop : Nat.Coprime (p ^ e) (l - 1).natAbs :=
            ((hp.coprime_iff_not_dvd).mpr hpl).pow_left e
          exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hpe_nat)
      · have hpe : ((p ^ e : ℕ) : ℤ) ∣ (l - 1) * (l + 1) :=
          dvd_trans ⟨(8 : ℤ), by push_cast; ring⟩ h4M_dvd
        have hpe_nat : p ^ e ∣ (l - 1).natAbs * (l + 1).natAbs := by
          have := Int.natCast_dvd.mp hpe
          simpa [Int.natAbs_mul] using this
        have hcop2p : Nat.Coprime 2 (p ^ e) := by
          refine Nat.Coprime.pow_right e ?_
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          intro h2p
          rcases hp.eq_one_or_self_of_dvd 2 h2p with h1 | h2
          · omega
          · exact hp2 h2.symm
        by_cases hpl : p ∣ (l - 1).natAbs
        · left
          have hnot : ¬ (p ∣ (l + 1).natAbs) := by
            intro hpr
            have h1 : (p : ℤ) ∣ l - 1 := Int.natCast_dvd.mpr hpl
            have h2 : (p : ℤ) ∣ l + 1 := Int.natCast_dvd.mpr hpr
            have h3 : (p : ℤ) ∣ (l + 1) - (l - 1) := dvd_sub h2 h1
            have h4 : (p : ℤ) ∣ 2 := by simpa [show (l + 1) - (l - 1) = 2 by ring] using h3
            have h5 : p ∣ 2 := Int.natCast_dvd.mp h4
            have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h5
            have hp2' := hp.two_le
            omega
          have hcop : Nat.Coprime (p ^ e) (l + 1).natAbs :=
            ((hp.coprime_iff_not_dvd).mpr hnot).pow_left e
          have hdiv_pe : p ^ e ∣ (l - 1).natAbs := hcop.dvd_of_dvd_mul_right hpe_nat
          have hdiv_2 : 2 ∣ (l - 1).natAbs := Int.natCast_dvd.mp hl_odd.1
          exact Int.natCast_dvd.mpr (hcop2p.mul_dvd_of_dvd_of_dvd hdiv_2 hdiv_pe)
        · right
          have hcop : Nat.Coprime (p ^ e) (l - 1).natAbs :=
            ((hp.coprime_iff_not_dvd).mpr hpl).pow_left e
          have hdiv_pe : p ^ e ∣ (l + 1).natAbs := hcop.dvd_of_dvd_mul_left hpe_nat
          have hdiv_2 : 2 ∣ (l + 1).natAbs := Int.natCast_dvd.mp hl_odd.2
          exact Int.natCast_dvd.mpr (hcop2p.mul_dvd_of_dvd_of_dvd hdiv_2 hdiv_pe)
    -- Reduce A mod M from A mod (4 * M)
    have hA_modM : (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod M) = (l : ZMod M) • 1 := by
      ext i j
      have hij := congrFun (congrFun hmap i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← hl] at hij ⊢
      have hdvd4M : ((4 * M : ℕ) : ℤ) ∣
          (A : Matrix (Fin 2) (Fin 2) ℤ) i j - l * (if i = j then 1 else 0) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        by_cases h' : i = j
        · subst h'; simp [hij]
        · simp [h', hij]
      have hdvdM : (M : ℤ) ∣
          (A : Matrix (Fin 2) (Fin 2) ℤ) i j - l * (if i = j then 1 else 0) :=
        dvd_trans ⟨4, by push_cast; ring⟩ hdvd4M
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hdvdM
      by_cases h' : i = j
      · subst h'
        simp only [↓reduceIte, mul_one, Int.cast_sub] at hz
        simp [sub_eq_zero.mp hz]
      · simp only [h', ↓reduceIte, mul_zero, sub_zero] at hz
        simp [h', hz]
    rcases hM_dvd with hsub | hadd
    · have hl1 : (l : ZMod M) = 1 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (l - 1) M).mpr hsub
        push_cast at hz
        exact sub_eq_zero.mp hz
      refine ⟨A, ⟨hdet1, ?_⟩, rfl⟩
      rw [hA_modM, hl1, one_smul]
    · have hlm1 : (l : ZMod M) = -1 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (l + 1) M).mpr hadd
        push_cast at hz
        exact eq_neg_of_add_eq_zero_left hz
      refine ⟨-A, ⟨?_, ?_⟩, (projInt_eq_iff (-A) A).mpr (Or.inr rfl)⟩
      · change Matrix.det (-(A : Matrix (Fin 2) (Fin 2) ℤ)) = 1
        rw [Matrix.det_neg, Fintype.card_fin, neg_one_sq, one_mul, hdet1]
      · change (-(A : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ZMod M) = 1
        ext i j
        have hij := congrFun (congrFun hA_modM i) j
        simp only [Matrix.map_apply, Matrix.smul_apply, hlm1, smul_eq_mul, neg_mul, one_mul] at hij
        simp [hij]
  refine ⟨4 * M, by omega, hle, finiteIndex_GammaPGL_of_le (by omega) ?_⟩
  rintro g ⟨B, _, rfl⟩
  exact ⟨B, trivial, rfl⟩

private lemma exists_two_prime_powers_of_not_special (M : ℕ) (hM : 1 ≤ M)
    (hnot : ¬ ((∃ k : ℕ, M = 2 ^ k) ∨
      (∃ p e : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ (M = p ^ e ∨ M = 2 * p ^ e)))) :
    ∃ p q a b : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
      2 < p ^ a ∧ 2 < q ^ b ∧ p ^ a ∣ M ∧ q ^ b ∣ M := by
  have hM0 : M ≠ 0 := by omega
  set k := M.factorization 2
  have h2k_dvd : 2 ^ k ∣ M := Nat.ordProj_dvd M 2
  set m := M / 2 ^ k
  have hM_eq : M = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [this, mul_zero] at hM_eq
    omega
  have hm_odd : ¬ (2 ∣ m) := by
    intro h2m
    have h2k1 : 2 ^ (k + 1) ∣ M := by
      obtain ⟨t, ht⟩ := h2m
      refine ⟨t, ?_⟩
      rw [hM_eq, ht, pow_succ]
      ring
    have hle : k + 1 ≤ M.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hM0).mp h2k1
    omega
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    apply hnot
    left
    exact ⟨k, by rw [hM_eq, hm1, mul_one]⟩
  let p : ℕ := m.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hm_ne1
  have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd_m
    exact hm_odd hp_dvd_m
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  set e := m.factorization p
  have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
  set r := m / p ^ e
  have hm_eq : m = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
  have hr_pos : 0 < r := by
    by_contra hr0
    have : r = 0 := Nat.eq_zero_of_not_pos hr0
    rw [this, mul_zero] at hm_eq
    omega
  have hp_ndvd_r : ¬ (p ∣ r) := by
    intro hpr
    have hpe1 : p ^ (e + 1) ∣ m := by
      obtain ⟨t, ht⟩ := hpr
      refine ⟨t, ?_⟩
      rw [hm_eq, ht, pow_succ]
      ring
    have hle : e + 1 ≤ m.factorization p :=
      (hp.pow_dvd_iff_le_factorization (ne_of_gt hm_pos)).mp hpe1
    omega
  by_cases hr1 : r = 1
  · have hm_pe : m = p ^ e := by rw [hm_eq, hr1, mul_one]
    have hk_ge2 : 2 ≤ k := by
      by_contra hlt2
      apply hnot
      right
      refine ⟨p, e, hp, hp_ne2, ?_⟩
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with hk0 | hk1
      · left; rw [hM_eq, hk0, hm_pe]; simp
      · right; rw [hM_eq, hk1, hm_pe]; simp
    refine ⟨2, p, 2, 1, Nat.prime_two, hp, hp_ne2.symm, by norm_num, by simpa using hp_gt2, ?_, ?_⟩
    · exact dvd_trans (Nat.pow_dvd_pow 2 hk_ge2) h2k_dvd
    · rw [pow_one]
      exact dvd_trans hp_dvd_m ⟨2 ^ k, by rw [hM_eq, mul_comm]⟩
  · let q : ℕ := r.minFac
    have hq : Nat.Prime q := Nat.minFac_prime hr1
    have hq_dvd_r : q ∣ r := Nat.minFac_dvd r
    have hq_dvd_m : q ∣ m := dvd_trans hq_dvd_r ⟨p ^ e, by rw [hm_eq, mul_comm]⟩
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2] at hq_dvd_m
      exact hm_odd hq_dvd_m
    have hq_gt2 : 2 < q := by have := hq.two_le; omega
    have hpq : p ≠ q := by
      intro heq
      rw [← heq] at hq_dvd_r
      exact hp_ndvd_r hq_dvd_r
    refine ⟨p, q, 1, 1, hp, hq, hpq, by simpa using hp_gt2, by simpa using hq_gt2, ?_, ?_⟩
    · rw [pow_one]
      exact dvd_trans hp_dvd_m ⟨2 ^ k, by rw [hM_eq, mul_comm]⟩
    · rw [pow_one]
      exact dvd_trans hq_dvd_m ⟨2 ^ k, by rw [hM_eq, mul_comm]⟩

private lemma not_isCongruence_imageSL_of_not_special (M : ℕ) (hM : 1 ≤ M)
    (hnot : ¬ ((∃ k : ℕ, M = 2 ^ k) ∨
      (∃ p e : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ (M = p ^ e ∨ M = 2 * p ^ e)))) :
    ¬ IsCongruencePGL2 (imageSL M) := by
  obtain ⟨p, q, a, b, hp, hq, hpq, hpa_gt2, hqb_gt2, hpa_dvd, hqb_dvd⟩ :=
    exists_two_prime_powers_of_not_special M hM hnot
  rintro ⟨N, hN, hle, _⟩
  have hN0 : N ≠ 0 := by omega
  set vp := N.factorization p
  set vq := N.factorization q
  set u := max a vp
  set v := max b vq
  have hN1_dvd : p ^ vp ∣ N := Nat.ordProj_dvd N p
  have hN2_dvd : q ^ vq ∣ N := Nat.ordProj_dvd N q
  have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (fun h => hpq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one))
  have hcop_N12 : Nat.Coprime (p ^ vp) (q ^ vq) := (hcop_pq.pow_left vp).pow_right vq
  have hN12_dvd : p ^ vp * q ^ vq ∣ N := hcop_N12.mul_dvd_of_dvd_of_dvd hN1_dvd hN2_dvd
  set K := N / (p ^ vp * q ^ vq)
  have hN_eq : p ^ vp * q ^ vq * K = N := Nat.mul_div_cancel' hN12_dvd
  have hK_pos : 0 < K := by
    by_contra hK0
    have : K = 0 := Nat.eq_zero_of_not_pos hK0
    rw [this, mul_zero] at hN_eq
    omega
  have hp_ndvd_K : ¬ (p ∣ K) := by
    intro hpK
    have hp1 : p ^ (vp + 1) ∣ N := by
      obtain ⟨t, ht⟩ := hpK
      refine ⟨q ^ vq * t, ?_⟩
      rw [← hN_eq, ht, pow_succ]
      ring
    have hle' : vp + 1 ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN0).mp hp1
    omega
  have hq_ndvd_K : ¬ (q ∣ K) := by
    intro hqK
    have hq1 : q ^ (vq + 1) ∣ N := by
      obtain ⟨t, ht⟩ := hqK
      refine ⟨p ^ vp * t, ?_⟩
      rw [← hN_eq, ht, pow_succ]
      ring
    have hle' : vq + 1 ≤ N.factorization q := (hq.pow_dvd_iff_le_factorization hN0).mp hq1
    omega
  have hcop_uv : Nat.Coprime (p ^ u) (q ^ v) := (hcop_pq.pow_left u).pow_right v
  have hcop_pK : Nat.Coprime (p ^ u) K := ((hp.coprime_iff_not_dvd).mpr hp_ndvd_K).pow_left u
  have hcop_qK : Nat.Coprime (q ^ v) K := ((hq.coprime_iff_not_dvd).mpr hq_ndvd_K).pow_left v
  have hcop_uvK : Nat.Coprime (p ^ u * q ^ v) K := hcop_pK.mul_left hcop_qK
  have hqv_pos : 1 ≤ q ^ v := Nat.one_le_pow v q hq.pos
  let c1 := Nat.chineseRemainder hcop_uv 1 (q ^ v - 1)
  let c2 := Nat.chineseRemainder hcop_uvK c1.1 1
  set l : ℤ := (c2.1 : ℤ)
  have hpu_dvd : ((p ^ u : ℕ) : ℤ) ∣ l - 1 := by
    have h1 : c2.1 ≡ c1.1 [MOD p ^ u * q ^ v] := c2.2.1
    have h2 : c2.1 ≡ c1.1 [MOD p ^ u] := h1.of_dvd (dvd_mul_right _ _)
    have h3 : c2.1 ≡ 1 [MOD p ^ u] := h2.trans c1.2.1
    have h4 : ((c2.1 : ℤ) : ZMod (p ^ u)) = (1 : ZMod (p ^ u)) := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff c2.1 1 (p ^ u)).mpr h3
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h4
  have hqv_dvd : ((q ^ v : ℕ) : ℤ) ∣ l + 1 := by
    have h1 : c2.1 ≡ c1.1 [MOD p ^ u * q ^ v] := c2.2.1
    have h2 : c2.1 ≡ c1.1 [MOD q ^ v] := h1.of_dvd (dvd_mul_left _ _)
    have h3 : c2.1 ≡ q ^ v - 1 [MOD q ^ v] := h2.trans c1.2.2
    have h4 : ((c2.1 : ℤ) : ZMod (q ^ v)) = ((q ^ v - 1 : ℕ) : ZMod (q ^ v)) := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff c2.1 (q ^ v - 1) (q ^ v)).mpr h3
    have h5 : ((q ^ v - 1 : ℕ) : ZMod (q ^ v)) = -1 := by
      rw [Nat.cast_sub hqv_pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h4, h5, neg_add_cancel]
  have hK_dvd : (K : ℤ) ∣ l - 1 := by
    have h3 : c2.1 ≡ 1 [MOD K] := c2.2.2
    have h4 : ((c2.1 : ℤ) : ZMod K) = (1 : ZMod K) := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff c2.1 1 K).mpr h3
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h4
  have hN_dvd : (N : ℤ) ∣ l ^ 2 - 1 := by
    have hfac : l ^ 2 - 1 = (l - 1) * (l + 1) := by ring
    rw [hfac]
    have h1 : ((p ^ vp : ℕ) : ℤ) ∣ (l - 1) * (l + 1) :=
      dvd_mul_of_dvd_left (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (le_max_right a vp))) hpu_dvd) _
    have h2 : ((q ^ vq : ℕ) : ℤ) ∣ (l - 1) * (l + 1) :=
      dvd_mul_of_dvd_right (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow q (le_max_right b vq))) hqv_dvd) _
    have h3 : (K : ℤ) ∣ (l - 1) * (l + 1) := dvd_mul_of_dvd_left hK_dvd _
    have h12_nat : p ^ vp * q ^ vq ∣ ((l - 1) * (l + 1)).natAbs :=
      hcop_N12.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)
    have hcop_12K : Nat.Coprime (p ^ vp * q ^ vq) K :=
      (((hp.coprime_iff_not_dvd).mpr hp_ndvd_K).pow_left vp).mul_left
        (((hq.coprime_iff_not_dvd).mpr hq_ndvd_K).pow_left vq)
    have h123_nat : p ^ vp * q ^ vq * K ∣ ((l - 1) * (l + 1)).natAbs :=
      hcop_12K.mul_dvd_of_dvd_of_dvd h12_nat (Int.natCast_dvd.mp h3)
    rw [hN_eq] at h123_nat
    exact Int.natCast_dvd.mpr h123_nat
  obtain ⟨A, hA00, _, hAmap⟩ := exists_matrix_of_sq_eq_int N l 1 (Or.inl rfl) hN_dvd
  have hg_mem : projInt A ∈ GammaPGL N :=
    (mem_GammaPGL_char N (projInt A)).mpr ⟨A, (l : ZMod N), rfl, hAmap⟩
  have hg_in_sl : projInt A ∈ imageSL M := hle hg_mem
  obtain ⟨B, ⟨_, hBmod⟩, hBA⟩ := hg_in_sl
  have hB00 : (((B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M) = 1 := by
    have := congrFun (congrFun hBmod 0) 0
    simpa using this
  rcases (projInt_eq_iff B A).mp hBA with rfl | hneg
  · have hl_modM : (l : ZMod M) = 1 := by rw [← hA00]; exact hB00
    have hM_sub : (M : ℤ) ∣ l - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hl_modM, sub_self]
    have hqb_sub : ((q ^ b : ℕ) : ℤ) ∣ l - 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hqb_dvd) hM_sub
    have hqb_add : ((q ^ b : ℕ) : ℤ) ∣ l + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow q (le_max_left b vq))) hqv_dvd
    have hqb_2 : ((q ^ b : ℕ) : ℤ) ∣ 2 := by
      have := dvd_sub hqb_add hqb_sub
      simpa [show (l + 1) - (l - 1) = 2 by ring] using this
    have hle2 : q ^ b ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd.mp hqb_2)
    omega
  · have hA_eq : A = -B := by rw [hneg, neg_neg]
    have hl_modM : (l : ZMod M) = -1 := by
      rw [← hA00, hA_eq]
      have h1 : ((((-B : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M) =
          -(((B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod M) := by simp
      rw [h1, hB00]
    have hM_add : (M : ℤ) ∣ l + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hl_modM, neg_add_cancel]
    have hpa_add : ((p ^ a : ℕ) : ℤ) ∣ l + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpa_dvd) hM_add
    have hpa_sub : ((p ^ a : ℕ) : ℤ) ∣ l - 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p (le_max_left a vp))) hpu_dvd
    have hpa_2 : ((p ^ a : ℕ) : ℤ) ∣ 2 := by
      have := dvd_sub hpa_add hpa_sub
      simpa [show (l + 1) - (l - 1) = 2 by ring] using this
    have hle2 : p ^ a ≤ 2 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd.mp hpa_2)
    omega

end OMA.S_mo_500098_c2

open OMA.S_mo_500098_c2

theorem OMA.solution : type_of% @OMA.S_mo_500098_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Conjunct (i) parent N = 15 witness
    obtain ⟨A, hA00, _, hAmap⟩ := exists_matrix_of_sq_eq_int 15 4 1 (Or.inl rfl) ⟨1, by norm_num⟩
    refine ⟨A, ?_, ?_⟩
    · intro X
      have hmem : intToGLQ A ∈ preGammaPGL 15 :=
        (gl2_int_mem_preGammaPGL_iff 15 A).mpr ⟨(4 : ZMod 15), hAmap⟩
      obtain ⟨Y, hY1, hY2⟩ := hmem.1 X
      have hY_eq : Y = (A : Matrix (Fin 2) (Fin 2) ℤ) * X *
          ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext i j
        have hij := congrFun (congrFun hY1 i) j
        have hmul : ((A : Matrix (Fin 2) (Fin 2) ℤ) * X *
            ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℚ) =
            ((intToGLQ A : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) *
              X.map (Int.cast : ℤ → ℚ) *
              (((intToGLQ A)⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
          rw [map_mul_rat, map_mul_rat, intToGLQ_val, intToGLQ_inv_val]
        rw [← hmul] at hij
        simp only [Matrix.map_apply] at hij
        exact_mod_cast hij.symm
      rwa [← hY_eq]
    · intro B hB
      have hB00 : (((B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod 15) = 1 := by
        have := congrFun (congrFun hB 0) 0
        simpa using this
      constructor
      · rintro rfl
        rw [hA00] at hB00
        revert hB00
        decide
      · rintro rfl
        have h1 : ((((-A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod 15) =
            -(((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod 15) := by simp
        rw [h1, hA00] at hB00
        revert hB00
        decide
  · -- Conjunct (ii) exact characterization of GammaPGL N for all N ≥ 1
    intro N hN
    exact ⟨mem_GammaPGL_char N, exists_matrix_of_sq_eq N hN, imageGL_le_GammaPGL N,
      GammaPGL_eq_imageGL_iff N hN⟩
  · -- Conjunct (iii) Milne Ex 4.3 and full classification of imageSL M for all M ≥ 1
    intro M hM
    constructor
    · intro hcong
      by_contra hnot
      exact not_isCongruence_imageSL_of_not_special M hM hnot hcong
    · exact isCongruence_imageSL_of_special M hM
