import OMAStatements.S_oeis_a087659_c2

/-!
# Proof of `oeis-a087659-c2`

Proves Gosper's general 3-parameter integrality conjecture `C(m, k, n) ∈ ℕ` for all `m, k, n : ℕ`
via the Frobenius-Young determinant `(n + m*(k + 1))! * det(1 / (a_i + j)!)`:
- Each nonzero term in the Leibniz expansion is a multinomial coefficient, so the scaled
  determinant is an integer (`Nat.prod_factorial_dvd_factorial_sum`).
- Scaling row `i` by `(a_i + k)!` yields a matrix of monic polynomials of degrees `k, k - 1, ..., 0`
  evaluated at `a_i`, whose determinant equals `± ∏_{i < j} (a_i - a_j)` by an upper-triangular
  change of basis from `Matrix.vandermonde`.
- Evaluating the row-factorials and Vandermonde product recovers `gosperC m k n`, proving both
  `gosperDen m k n ∣ gosperNum m k n` and `hookProd m k n ∣ (n + m * (k + 1))!`, from which the
  `m = 3` parent theorem, the hook-length equivalence, and Mihailovs's product formula follow.

Credit: `@pankajarm`; extending `oeis-a087659` by `@Volkopat` (statement PR 16659, first proof
PR 34108), `@matteson` (PR 132135), `@Pierren393` (PR 231913), and `@Cameron-Lyons`.
-/

namespace A087659C2

open OMA.S_oeis_a087659_c2

private def invFact (t : ℤ) : ℚ :=
  if 0 ≤ t then (t.toNat.factorial : ℚ)⁻¹ else 0

private lemma prod_Ico_add_eq (a : ℤ) (j k : ℕ) (hjk : j ≤ k) (hak : 0 ≤ a + (k : ℤ)) :
    (((a + (k : ℤ)).toNat.factorial : ℚ)) * invFact (a + (j : ℤ)) =
      ∏ t ∈ Finset.Ico (j + 1) (k + 1), ((a : ℚ) + (t : ℚ)) := by
  by_cases haj : 0 ≤ a + (j : ℤ)
  · simp only [invFact, haj, ↓reduceIte]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
    induction d with
    | zero =>
      simp only [add_zero, Finset.Ico_self, Finset.prod_empty]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    | succ d ih =>
      have hak' : 0 ≤ a + ((j + d : ℕ) : ℤ) := by omega
      have hsucc : (a + ((j + (d + 1) : ℕ) : ℤ)).toNat = (a + ((j + d : ℕ) : ℤ)).toNat + 1 := by
        omega
      have hcast : (((a + ((j + d : ℕ) : ℤ)).toNat + 1 : ℕ) : ℚ) =
          (a : ℚ) + ((j + d + 1 : ℕ) : ℚ) := by
        have hZ : (((a + ((j + d : ℕ) : ℤ)).toNat + 1 : ℕ) : ℤ) =
            a + ((j + d + 1 : ℕ) : ℤ) := by omega
        exact_mod_cast hZ
      rw [hsucc, Nat.factorial_succ, Nat.cast_mul, mul_assoc,
        ih (by omega) hak',
        show j + (d + 1) + 1 = (j + d + 1) + 1 by omega,
        Finset.prod_Ico_succ_top (by omega : j + 1 ≤ j + d + 1),
        hcast, mul_comm]
  · simp only [invFact, haj, ↓reduceIte, mul_zero]
    symm
    refine Finset.prod_eq_zero (i := (-a).toNat) ?_ ?_
    · simp only [Finset.mem_Ico]
      omega
    · have hZ : a + ((-a).toNat : ℤ) = 0 := by omega
      exact_mod_cast hZ

private lemma det_prod_Ico (r : ℕ) (v : Fin r → ℚ) :
    (Matrix.of fun i j : Fin r =>
      ∏ t ∈ Finset.Ico (j.1 + 1) r, (v i + (t : ℚ))).det =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℚ) *
        ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), (v j - v i) := by
  let P : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i j => ∏ t ∈ Finset.Ico (j.1 + 1) r, (v i + (t : ℚ))
  let poly : Fin r → Polynomial ℚ := fun j =>
    ∏ t ∈ Finset.Ico (j.1 + 1) r, (Polynomial.X + Polynomial.C (t : ℚ))
  have hmonic : ∀ j : Fin r, (poly j).Monic := fun j =>
    Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_add_C (t : ℚ)
  have hdeg : ∀ j : Fin r, (poly j).natDegree = r - 1 - j.1 := by
    intro j
    dsimp only [poly]
    rw [Polynomial.natDegree_prod_of_monic (Finset.Ico (j.1 + 1) r)
      (fun t : ℕ => Polynomial.X + Polynomial.C (t : ℚ))
      (fun t _ => Polynomial.monic_X_add_C (t : ℚ))]
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    omega
  let W : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun l c => (poly (Fin.revPerm c)).coeff l.1
  have hdeg_rev : ∀ c : Fin r, (poly (Fin.revPerm c)).natDegree = c.1 := by
    intro c
    rw [hdeg]
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  have hW_tri : W.IsUpperTriangular := by
    intro l c hcl
    show (poly (Fin.revPerm c)).coeff l.1 = 0
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [hdeg_rev c]
    exact hcl
  have hW_det : W.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hW_tri]
    refine Finset.prod_eq_one fun c _ => ?_
    show (poly (Fin.revPerm c)).coeff c.1 = 1
    rw [← hdeg_rev c]
    exact (hmonic (Fin.revPerm c)).leadingCoeff
  have hsub : P.submatrix id Fin.revPerm = Matrix.vandermonde v * W := by
    ext i c
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.vandermonde_apply,
      P, W, Matrix.of_apply]
    have heval : (poly (Fin.revPerm c)).eval (v i) =
        ∏ t ∈ Finset.Ico ((Fin.revPerm c).1 + 1) r, (v i + (t : ℚ)) := by
      simp [poly, Polynomial.eval_prod]
    rw [← heval, Polynomial.eval_eq_sum_range' (n := r) (by rw [hdeg_rev c]; exact c.2),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hdet1 : (P.submatrix id Fin.revPerm).det = (Matrix.vandermonde v).det := by
    rw [hsub, Matrix.det_mul, hW_det, mul_one]
  rw [Matrix.det_permute', Matrix.det_vandermonde] at hdet1
  have hsign_sq : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℤ) : ℚ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r))) with h | h <;>
      simp [h]
  calc
    P.det = (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℤ) : ℚ) ^ 2) * P.det := by
      rw [hsign_sq, one_mul]
    _ = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℤ) : ℚ) *
          (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℤ) : ℚ) * P.det) := by
      ring
    _ = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℤ) : ℚ) *
          ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), (v j - v i) := by
      rw [hdet1]
      congr 1
      refine Finset.prod_congr rfl fun i _ =>
        Finset.prod_congr (by ext j; simp) fun _ _ => rfl

private lemma prod_Icc_succ_shift (m k n : ℕ) :
    (n + m).factorial * ∏ j ∈ Finset.Icc 1 k, (n + j * m + m).factorial =
      (n + m * (k + 1)).factorial * ∏ j ∈ Finset.Icc 1 k, (n + j * m).factorial := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [h1, Finset.prod_insert hnot, Finset.prod_insert hnot]
    have hl : (n + m).factorial *
        ((n + (k + 1) * m + m).factorial * ∏ j ∈ Finset.Icc 1 k, (n + j * m + m).factorial) =
        (n + (k + 1) * m + m).factorial *
          ((n + m).factorial * ∏ j ∈ Finset.Icc 1 k, (n + j * m + m).factorial) := by ring
    rw [hl, ih]
    have harg1 : n + (k + 1) * m + m = n + m * (k + 1 + 1) := by ring
    have harg2 : n + (k + 1) * m = n + m * (k + 1) := by ring
    rw [harg1, harg2]

private lemma gosperDen_pos (m k n : ℕ) : 0 < gosperDen m k n := by
  unfold gosperDen
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (Finset.prod_pos fun j _ => Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

private lemma gosperC_eq_reduced (m k n : ℕ) :
    gosperC m k n =
      (((n + k).factorial * (n + m * (k + 1)).factorial *
          ∏ j ∈ Finset.Icc 1 k, (j - 1).factorial : ℕ) : ℚ) /
        (((n.factorial * (n + m + k).factorial *
          ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial : ℕ) : ℚ)) := by
  unfold gosperC gosperNum gosperDen
  have hden1 : ((n.factorial * (n + m + k).factorial *
      ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial * (n + j * m).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (gosperDen_pos m k n))
  have hden2 : ((n.factorial * (n + m + k).factorial *
      ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial : ℕ) : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ => Nat.factorial_pos _)))
  rw [div_eq_div_iff hden1 hden2]
  have hnat :
      (n + k).factorial * (n + m).factorial *
          (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial * (n + j * m + m).factorial) *
          (n.factorial * (n + m + k).factorial * ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial) =
        (n + k).factorial * (n + m * (k + 1)).factorial *
          (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) *
          (n.factorial * (n + m + k).factorial *
            ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial * (n + j * m).factorial) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hshift := prod_Icc_succ_shift m k n
    calc
      (n + k).factorial * (n + m).factorial *
          ((∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) *
            ∏ j ∈ Finset.Icc 1 k, (n + j * m + m).factorial) *
          (n.factorial * (n + m + k).factorial * ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial)
          = ((n + m).factorial * ∏ j ∈ Finset.Icc 1 k, (n + j * m + m).factorial) *
              ((n + k).factorial * (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) *
                (n.factorial * (n + m + k).factorial *
                  ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial)) := by ring
      _ = ((n + m * (k + 1)).factorial * ∏ j ∈ Finset.Icc 1 k, (n + j * m).factorial) *
              ((n + k).factorial * (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) *
                (n.factorial * (n + m + k).factorial *
                  ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial)) := by rw [hshift]
      _ = (n + k).factorial * (n + m * (k + 1)).factorial *
            (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) *
            (n.factorial * (n + m + k).factorial *
              ((∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial) *
                ∏ j ∈ Finset.Icc 1 k, (n + j * m).factorial)) := by ring
  exact_mod_cast hnat

private lemma prod_Icc_add_factorial (n k : ℕ) :
    n.factorial * ∏ j ∈ Finset.Icc 1 k, (n + j) = (n + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp)]
    calc
      n.factorial * ((n + (k + 1)) * ∏ j ∈ Finset.Icc 1 k, (n + j))
          = (n + k + 1) * (n.factorial * ∏ j ∈ Finset.Icc 1 k, (n + j)) := by ring
      _ = (n + k + 1) * (n + k).factorial := by rw [ih]
      _ = (n + (k + 1)).factorial := by rw [← Nat.factorial_succ]; rfl

private lemma prod_Ico_sub_factorial (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Ioc i k, (j - i) =
      ∏ j ∈ Finset.Icc 1 k, (j - 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have hempty : Finset.Ioc (k + 1) (k + 1) = ∅ := by simp
    rw [hempty, Finset.prod_empty, one_mul]
    have hsplit : ∀ i ∈ Finset.Icc 1 k,
        ∏ j ∈ Finset.Ioc i (k + 1), (j - i) =
          (k + 1 - i) * ∏ j ∈ Finset.Ioc i k, (j - i) := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      have hins : Finset.Ioc i (k + 1) = insert (k + 1) (Finset.Ioc i k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hins, Finset.prod_insert (by simp)]
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, ih]
    have hrev : ∏ i ∈ Finset.Icc 1 k, (k + 1 - i) = k.factorial := by
      have hbij : ∏ i ∈ Finset.Icc 1 k, (k + 1 - i) = ∏ t ∈ Finset.Icc 1 k, t := by
        refine Finset.prod_nbij' (fun i => k + 1 - i) (fun t => k + 1 - t) ?_ ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
        · intro i hi; simp only [Finset.mem_Icc] at hi; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht; omega
        · intro _ _; rfl
      rw [hbij]
      have h0 := prod_Icc_add_factorial 0 k
      simpa using h0
    rw [hrev]
    simp

private lemma gosperC_is_int (m k n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = gosperC m k n := by
  let r : ℕ := k + 1
  let a : Fin r → ℤ := fun i => if i.1 = 0 then (n + m : ℤ) else (m : ℤ) - (i.1 : ℤ)
  let N : ℕ := n + m * (k + 1)
  have ha_ge : ∀ i : Fin r, 0 ≤ a i + (k : ℤ) := by
    intro i
    by_cases h0 : i.1 = 0
    · simp only [a, h0, ↓reduceIte]; omega
    · simp only [a, h0, ↓reduceIte]; have := i.2; omega
  have hsum_a : ∑ i : Fin r, (a i + (i.1 : ℤ)) = (N : ℤ) := by
    have hterm : ∀ i : Fin r, a i + (i.1 : ℤ) = if i.1 = 0 then (n + m : ℤ) else (m : ℤ) := by
      intro i
      by_cases h0 : i.1 = 0
      · simp only [a, h0, ↓reduceIte]; norm_num
      · simp only [a, h0, ↓reduceIte]; ring
    simp_rw [hterm]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    push_cast [N]
    ring
  let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => invFact (a i + (j.1 : ℤ))
  have hint_det : ∃ z : ℤ, (z : ℚ) = (N.factorial : ℚ) * M.det := by
    let termZ : Equiv.Perm (Fin r) → ℤ := fun σ =>
      if h : ∀ i : Fin r, 0 ≤ a (σ i) + (i.1 : ℤ) then
        (Equiv.Perm.sign σ : ℤ) *
          ((N.factorial / ∏ i : Fin r, (a (σ i) + (i.1 : ℤ)).toNat.factorial : ℕ) : ℤ)
      else 0
    refine ⟨∑ σ : Equiv.Perm (Fin r), termZ σ, ?_⟩
    rw [Matrix.det_apply, Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : ∀ i : Fin r, 0 ≤ a (σ i) + (i.1 : ℤ)
    · simp only [termZ, dif_pos h, Int.cast_mul, Int.cast_natCast, Units.smul_def, zsmul_eq_mul]
      have hsum_d : ∑ i : Fin r, (a (σ i) + (i.1 : ℤ)).toNat = N := by
        have hZ : ((∑ i : Fin r, (a (σ i) + (i.1 : ℤ)).toNat : ℕ) : ℤ) = (N : ℤ) := by
          rw [Nat.cast_sum]
          have h1 : ∑ i : Fin r, ((a (σ i) + (i.1 : ℤ)).toNat : ℤ) =
              ∑ i : Fin r, (a (σ i) + (i.1 : ℤ)) :=
            Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (h i)
          rw [h1, Finset.sum_add_distrib]
          have hperm : ∑ i : Fin r, a (σ i) = ∑ i : Fin r, a i :=
            Equiv.sum_comp σ a
          rw [hperm, ← Finset.sum_add_distrib, hsum_a]
        exact_mod_cast hZ
      have hdvd : (∏ i : Fin r, (a (σ i) + (i.1 : ℤ)).toNat.factorial) ∣ N.factorial := by
        rw [← hsum_d]
        exact Nat.prod_factorial_dvd_factorial_sum Finset.univ _
      have hprod_ne : ((∏ i : Fin r, (a (σ i) + (i.1 : ℤ)).toNat.factorial : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (Finset.prod_pos fun _ _ => Nat.factorial_pos _))
      have hdiv_cast : ((N.factorial / ∏ i : Fin r, (a (σ i) + (i.1 : ℤ)).toNat.factorial : ℕ) : ℚ) =
          (N.factorial : ℚ) * (∏ i : Fin r, (a (σ i) + (i.1 : ℤ)).toNat.factorial : ℚ)⁻¹ := by
        rw [Nat.cast_div hdvd hprod_ne, div_eq_mul_inv, Nat.cast_prod]
      have hMprod : ∏ i : Fin r, M (σ i) i =
          (∏ i : Fin r, ((a (σ i) + (i.1 : ℤ)).toNat.factorial : ℚ))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [M, Matrix.of_apply, invFact, h i, ↓reduceIte]
      rw [hdiv_cast, hMprod]
      ring
    · simp only [termZ, dif_neg h, Int.cast_zero, Units.smul_def, zsmul_eq_mul]
      push Not at h
      obtain ⟨i0, hi0⟩ := h
      have hM0 : M (σ i0) i0 = 0 := by
        simp only [M, Matrix.of_apply, invFact, show ¬ (0 ≤ a (σ i0) + (i0.1 : ℤ)) by omega,
          ↓reduceIte]
      have hprod0 : ∏ i : Fin r, M (σ i) i = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) hM0
      rw [hprod0, mul_zero, mul_zero]
  let D : Fin r → ℚ := fun i => ((a i + (k : ℤ)).toNat.factorial : ℚ)
  let P : Matrix (Fin r) (Fin r) ℚ := Matrix.diagonal D * M
  have hP_entry : P = Matrix.of fun i j : Fin r =>
      ∏ t ∈ Finset.Ico (j.1 + 1) r, ((a i : ℚ) + (t : ℚ)) := by
    ext i j
    simp only [P, Matrix.diagonal_mul, Matrix.of_apply, D, M]
    exact prod_Ico_add_eq (a i) j.1 k (Nat.lt_succ_iff.mp j.2) (ha_ge i)
  have hP_det1 : P.det = (∏ i : Fin r, D i) * M.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
  have hP_det2 : P.det = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℚ) *
      ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((a j : ℚ) - (a i : ℚ)) := by
    rw [hP_entry]
    exact det_prod_Ico r (fun i => (a i : ℚ))
  have hD_prod : ∏ i : Fin r, D i =
      ((n + m + k).factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, ((m + j - 1).factorial : ℚ) := by
    rw [Fin.prod_univ_succ]
    have h0 : D 0 = ((n + m + k).factorial : ℚ) := by
      simp only [D, a, Fin.val_zero, ↓reduceIte]
      have hnat : (n + m + (k : ℤ)).toNat = n + m + k := by omega
      rw [hnat]
    rw [h0]
    congr 1
    refine Finset.prod_bij (fun (i : Fin k) _ => k - i.1) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_Icc]; omega
    · intro i1 _ i2 _ heq; ext; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨⟨k - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      simp only [D, a, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
      have hnat : ((m : ℤ) - ((i.1 + 1 : ℕ) : ℤ) + (k : ℤ)).toNat = m + (k - i.1) - 1 := by
        have := i.2; omega
      rw [hnat]
  have hV_flip : ∃ s : ℤ, (s : ℚ) ^ 2 = 1 ∧
      (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((a j : ℚ) - (a i : ℚ))) =
        (s : ℚ) *
          ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((a i : ℚ) - (a j : ℚ)) := by
    refine ⟨(-1 : ℤ) ^ (∑ i : Fin r, (Finset.univ.filter (fun j : Fin r => i < j)).card), ?_, ?_⟩
    · push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    · rw [Int.cast_pow, Int.cast_neg, Int.cast_one, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
  have hV_val :
      (∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((a i : ℚ) - (a j : ℚ))) *
        (n.factorial : ℚ) =
      ((n + k).factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, ((j - 1).factorial : ℚ) := by
    rw [Fin.prod_univ_succ]
    have hrow0 : ∏ j ∈ Finset.univ.filter (fun j : Fin r => (0 : Fin r) < j),
        ((a 0 : ℚ) - (a j : ℚ)) = ∏ j ∈ Finset.Icc 1 k, ((n + j : ℕ) : ℚ) := by
      refine Finset.prod_bij (fun (j : Fin r) _ => j.1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_zero] at hj
        simp only [Finset.mem_Icc]
        have := j.2; omega
      · intro j1 _ j2 _ heq; exact Fin.ext heq
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨⟨j, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_zero]
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_zero] at hj
        have hne : j.1 ≠ 0 := by omega
        simp only [a, Fin.val_zero, ↓reduceIte, hne]
        push_cast
        ring
    have hrest :
        ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin r => i.succ < j),
          ((a i.succ : ℚ) - (a j : ℚ)) =
        ∏ j ∈ Finset.Icc 1 k, ((j - 1).factorial : ℚ) := by
      have h1 :
          ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin r => i.succ < j),
            ((a i.succ : ℚ) - (a j : ℚ)) =
          ∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Ioc i k, (((j - i : ℕ) : ℚ)) := by
        refine Finset.prod_bij (fun (i : Fin k) _ => i.1 + 1) ?_ ?_ ?_ ?_
        · intro i _; simp only [Finset.mem_Icc]; omega
        · intro i1 _ i2 _ heq; ext; omega
        · intro i hi
          simp only [Finset.mem_Icc] at hi
          exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro i _
          refine Finset.prod_bij (fun (j : Fin r) _ => j.1) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_succ] at hj
            simp only [Finset.mem_Ioc]; have := j.2; omega
          · intro j1 _ j2 _ heq; exact Fin.ext heq
          · intro j hj
            simp only [Finset.mem_Ioc] at hj
            refine ⟨⟨j, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_succ]
            omega
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_succ] at hj
            have hne : j.1 ≠ 0 := by omega
            simp only [a, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, hne]
            have hsub : ((j.1 - (i.1 + 1) : ℕ) : ℚ) = (j.1 : ℚ) - ((i.1 + 1 : ℕ) : ℚ) := by
              rw [Nat.cast_sub (by omega)]
            rw [hsub]
            push_cast
            ring
      rw [h1]
      have hnat := prod_Ico_sub_factorial k
      have hQ : ((∏ i ∈ Finset.Icc 1 k, ∏ j ∈ Finset.Ioc i k, (j - i) : ℕ) : ℚ) =
          ((∏ j ∈ Finset.Icc 1 k, (j - 1).factorial : ℕ) : ℚ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_prod] using hQ
    rw [hrow0, hrest]
    have hfac := prod_Icc_add_factorial n k
    have hfacQ : ((n.factorial * ∏ j ∈ Finset.Icc 1 k, (n + j) : ℕ) : ℚ) =
        ((n + k).factorial : ℚ) := by exact_mod_cast hfac
    rw [Nat.cast_mul, Nat.cast_prod] at hfacQ
    calc
      (∏ j ∈ Finset.Icc 1 k, ((n + j : ℕ) : ℚ)) *
          (∏ j ∈ Finset.Icc 1 k, ((j - 1).factorial : ℚ)) * (n.factorial : ℚ)
          = ((n.factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, ((n + j : ℕ) : ℚ)) *
              ∏ j ∈ Finset.Icc 1 k, ((j - 1).factorial : ℚ) := by ring
      _ = ((n + k).factorial : ℚ) * ∏ j ∈ Finset.Icc 1 k, ((j - 1).factorial : ℚ) := by
        rw [hfacQ]
  obtain ⟨z, hz⟩ := hint_det
  obtain ⟨s, hs_sq, hs_eq⟩ := hV_flip
  let signTotal : ℤ := (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℤ) * s
  have hsignTotal_sq : (signTotal : ℚ) ^ 2 = 1 := by
    have h1 : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r)) : ℤ) : ℚ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin r))) with h | h <;>
        simp [h]
    push_cast [signTotal]
    rw [mul_pow, h1, hs_sq, one_mul]
  refine ⟨signTotal * z, ?_⟩
  rw [gosperC_eq_reduced]
  have hden_ne : ((n.factorial * (n + m + k).factorial *
      ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ => Nat.factorial_pos _)))
  rw [eq_div_iff hden_ne]
  have hcomb : (∏ i : Fin r, D i) * ((N.factorial : ℚ) * M.det) =
      (N.factorial : ℚ) * ((signTotal : ℚ) *
        ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((a i : ℚ) - (a j : ℚ))) := by
    have h1 : (∏ i : Fin r, D i) * ((N.factorial : ℚ) * M.det) =
        (N.factorial : ℚ) * P.det := by rw [hP_det1]; ring
    rw [h1, hP_det2, hs_eq]
    push_cast [signTotal]
    ring
  rw [← hz, hD_prod] at hcomb
  have hstep := congrArg (fun x : ℚ => (signTotal : ℚ) * (n.factorial : ℚ) * x) hcomb
  have hleft :
      (signTotal : ℚ) * (n.factorial : ℚ) *
        (((n + m + k).factorial : ℚ) * (∏ j ∈ Finset.Icc 1 k, ((m + j - 1).factorial : ℚ)) *
          (z : ℚ)) =
      ((signTotal * z : ℤ) : ℚ) *
        ((n.factorial * (n + m + k).factorial *
          ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial : ℕ) : ℚ) := by
    push_cast [Nat.cast_prod]
    ring
  have hright :
      (signTotal : ℚ) * (n.factorial : ℚ) *
        ((N.factorial : ℚ) * ((signTotal : ℚ) *
          ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((a i : ℚ) - (a j : ℚ)))) =
      ((n + k).factorial * (n + m * (k + 1)).factorial *
        ∏ j ∈ Finset.Icc 1 k, (j - 1).factorial : ℕ) := by
    have hsq1 : (signTotal : ℚ) * (n.factorial : ℚ) *
        ((N.factorial : ℚ) * ((signTotal : ℚ) *
          ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((a i : ℚ) - (a j : ℚ)))) =
        (signTotal : ℚ) ^ 2 * (N.factorial : ℚ) *
          ((∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), ((a i : ℚ) - (a j : ℚ))) *
            (n.factorial : ℚ)) := by ring
    rw [hsq1, hsignTotal_sq, one_mul, hV_val]
    push_cast [N, Nat.cast_prod]
    ring
  rw [hleft, hright] at hstep
  exact hstep

private lemma nat_dvd_of_rat_int {a b : ℕ} (hb : 0 < b) (h : ∃ z : ℤ, (z : ℚ) = (a : ℚ) / (b : ℚ)) :
    b ∣ a := by
  obtain ⟨z, hz⟩ := h
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
  have hmulQ : (z : ℚ) * (b : ℚ) = (a : ℚ) := by
    rw [hz, div_mul_cancel₀ _ hbQ]
  have hmulZ : z * (b : ℤ) = (a : ℤ) := by exact_mod_cast hmulQ
  have hz_nn : 0 ≤ z := by
    by_contra hneg
    push Not at hneg
    have : z * (b : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (Int.natCast_pos.mpr hb)
    omega
  refine ⟨z.toNat, ?_⟩
  have hnat : z.toNat * b = a := by
    have : ((z.toNat * b : ℕ) : ℤ) = (a : ℤ) := by
      rw [Nat.cast_mul, Int.toNat_of_nonneg hz_nn, hmulZ]
    exact_mod_cast this
  rw [mul_comm]
  exact hnat.symm

private lemma gosper_dvd (m k n : ℕ) : gosperDen m k n ∣ gosperNum m k n :=
  nat_dvd_of_rat_int (gosperDen_pos m k n) (gosperC_is_int m k n)

private lemma gosperC_spec3 (n i : ℕ) (hi : i ≤ n) :
    gosperC 3 i (n - i) =
      ((2 * Nat.choose n i * (n + 2 * i + 3).factorial : ℕ) : ℚ) /
        (((i + 1).factorial * (i + 2).factorial * (n + 3).factorial : ℕ) : ℚ) := by
  rw [gosperC_eq_reduced]
  have hprod_ratio :
      (∏ j ∈ Finset.Icc 1 i, (j - 1).factorial) * (i + 1).factorial * (i + 2).factorial *
        i.factorial =
      2 * (∏ j ∈ Finset.Icc 1 i, (3 + j - 1).factorial) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have hsub1 : i + 1 - 1 = i := by omega
      have hsub2 : 3 + (i + 1) - 1 = i + 3 := by omega
      rw [hsub1, hsub2]
      calc
        i.factorial * (∏ j ∈ Finset.Icc 1 i, (j - 1).factorial) *
            (i + 1 + 1).factorial * (i + 1 + 2).factorial * (i + 1).factorial
            = (i + 3).factorial *
                ((∏ j ∈ Finset.Icc 1 i, (j - 1).factorial) * (i + 1).factorial *
                  (i + 2).factorial * i.factorial) := by ring
        _ = (i + 3).factorial * (2 * ∏ j ∈ Finset.Icc 1 i, (3 + j - 1).factorial) := by
            rw [ih (by omega)]
        _ = 2 * ((i + 3).factorial * ∏ j ∈ Finset.Icc 1 i, (3 + j - 1).factorial) := by ring
  have hd1 : (((n - i).factorial * (n - i + 3 + i).factorial *
      ∏ j ∈ Finset.Icc 1 i, (3 + j - 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ => Nat.factorial_pos _)))
  have hd2 : (((i + 1).factorial * (i + 2).factorial * (n + 3).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)))
  rw [div_eq_div_iff hd1 hd2]
  have hchoose : n.choose i * i.factorial * (n - i).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hi
  have hsub_add : n - i + i = n := Nat.sub_add_cancel hi
  have hsub_add3 : n - i + 3 + i = n + 3 := by omega
  have hsub_3i : n - i + 3 * (i + 1) = n + 2 * i + 3 := by omega
  have hnat :
      (n - i + i).factorial * (n - i + 3 * (i + 1)).factorial *
          (∏ j ∈ Finset.Icc 1 i, (j - 1).factorial) *
          ((i + 1).factorial * (i + 2).factorial * (n + 3).factorial) =
        2 * n.choose i * (n + 2 * i + 3).factorial *
          ((n - i).factorial * (n - i + 3 + i).factorial *
            ∏ j ∈ Finset.Icc 1 i, (3 + j - 1).factorial) := by
    rw [hsub_add, hsub_add3, hsub_3i]
    have hmul := congrArg (fun x => x * (n.choose i * (n + 2 * i + 3).factorial *
      (n - i).factorial * (n + 3).factorial)) hprod_ratio
    have hl :
        ((∏ j ∈ Finset.Icc 1 i, (j - 1).factorial) * (i + 1).factorial * (i + 2).factorial *
            i.factorial) *
          (n.choose i * (n + 2 * i + 3).factorial * (n - i).factorial * (n + 3).factorial) =
        (n.choose i * i.factorial * (n - i).factorial) * (n + 2 * i + 3).factorial *
          (∏ j ∈ Finset.Icc 1 i, (j - 1).factorial) *
          ((i + 1).factorial * (i + 2).factorial * (n + 3).factorial) := by ring
    rw [hl, hchoose] at hmul
    have hr :
        (2 * ∏ j ∈ Finset.Icc 1 i, (3 + j - 1).factorial) *
          (n.choose i * (n + 2 * i + 3).factorial * (n - i).factorial * (n + 3).factorial) =
        2 * n.choose i * (n + 2 * i + 3).factorial *
          ((n - i).factorial * (n + 3).factorial *
            ∏ j ∈ Finset.Icc 1 i, (3 + j - 1).factorial) := by ring
    rw [hr] at hmul
    exact hmul
  exact_mod_cast hnat

private lemma parent_m3 (n i : ℕ) (hi : i ≤ n) :
    ((i + 1).factorial * (i + 2).factorial * (n + 3).factorial) ∣
      (2 * Nat.choose n i * (n + 2 * i + 3).factorial) := by
  apply nat_dvd_of_rat_int
  · exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)
  · obtain ⟨z, hz⟩ := gosperC_is_int 3 i (n - i)
    exact ⟨z, hz.trans (gosperC_spec3 n i hi)⟩

private lemma hookProd_pos (m k n : ℕ) : 0 < hookProd m k n := by
  unfold hookProd hookLen
  refine Nat.mul_pos ?_ ?_
  · refine Finset.prod_pos fun c hc => ?_
    simp only [Finset.mem_range] at hc
    split_ifs <;> omega
  · refine Finset.prod_pos fun r hr => Finset.prod_pos fun c hc => ?_
    simp only [Finset.mem_Icc] at hr
    simp only [Finset.mem_range] at hc
    simp only [show r ≠ 0 by omega, ↓reduceIte]
    omega

private lemma hookProd_mul_eq (m k n : ℕ) :
    hookProd m k n * ((n + k).factorial * ∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) =
      n.factorial * (n + m + k).factorial * ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial := by
  unfold hookProd
  have hrow0 :
      (∏ c ∈ Finset.range (n + m), hookLen m k n 0 c) * (n + k).factorial =
        n.factorial * (n + m + k).factorial := by
    have hsplit : Finset.range (n + m) = Finset.range m ∪ Finset.Ico m (n + m) := by
      ext c; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m (n + m)) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_range, Finset.mem_Ico] at hc1 hc2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hpart1 : (∏ c ∈ Finset.range m, hookLen m k n 0 c) * (n + k).factorial =
        (n + m + k).factorial := by
      have heq : ∏ c ∈ Finset.range m, hookLen m k n 0 c =
          ∏ j ∈ Finset.Icc 1 m, ((n + k) + j) := by
        refine Finset.prod_nbij' (fun c => m - c) (fun j => m - j) ?_ ?_ ?_ ?_ ?_
        · intro c hc; simp only [Finset.mem_range] at hc; simp only [Finset.mem_Icc]; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro c hc; simp only [Finset.mem_range] at hc; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro c hc
          simp only [Finset.mem_range] at hc
          simp only [hookLen, ↓reduceIte, hc]
          omega
      rw [heq, mul_comm, prod_Icc_add_factorial (n + k) m]
      congr 1; omega
    have hpart2 : ∏ c ∈ Finset.Ico m (n + m), hookLen m k n 0 c = n.factorial := by
      have heq : ∏ c ∈ Finset.Ico m (n + m), hookLen m k n 0 c =
          ∏ j ∈ Finset.Icc 1 n, j := by
        refine Finset.prod_nbij' (fun c => n + m - c) (fun j => n + m - j) ?_ ?_ ?_ ?_ ?_
        · intro c hc; simp only [Finset.mem_Ico] at hc; simp only [Finset.mem_Icc]; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_Ico]; omega
        · intro c hc; simp only [Finset.mem_Ico] at hc; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro c hc
          simp only [Finset.mem_Ico] at hc
          simp only [hookLen, ↓reduceIte, show ¬ (c < m) by omega]
      rw [heq]
      have h0 := prod_Icc_add_factorial 0 n
      simpa using h0
    rw [hpart2]
    calc
      (∏ c ∈ Finset.range m, hookLen m k n 0 c) * n.factorial * (n + k).factorial
          = n.factorial * ((∏ c ∈ Finset.range m, hookLen m k n 0 c) * (n + k).factorial) := by
            ring
      _ = n.factorial * (n + m + k).factorial := by rw [hpart1]
  have hrows :
      (∏ r ∈ Finset.Icc 1 k, ∏ c ∈ Finset.range m, hookLen m k n r c) *
        (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) =
      ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial := by
    have hbij :
        ∏ r ∈ Finset.Icc 1 k, ∏ c ∈ Finset.range m, hookLen m k n r c =
        ∏ j ∈ Finset.Icc 1 k, ∏ t ∈ Finset.Icc 1 m, ((j - 1) + t) := by
      refine Finset.prod_nbij' (fun r => k + 1 - r) (fun j => k + 1 - j) ?_ ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro r hr; simp only [Finset.mem_Icc] at hr; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        refine Finset.prod_nbij' (fun c => m - c) (fun t => m - t) ?_ ?_ ?_ ?_ ?_
        · intro c hc; simp only [Finset.mem_range] at hc; simp only [Finset.mem_Icc]; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
        · intro c hc; simp only [Finset.mem_range] at hc; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht; omega
        · intro c hc
          simp only [Finset.mem_range] at hc
          simp only [hookLen, show r ≠ 0 by omega, ↓reduceIte]
          omega
    rw [hbij, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    rw [mul_comm, prod_Icc_add_factorial (j - 1) m]
    congr 1; omega
  calc
    (∏ c ∈ Finset.range (n + m), hookLen m k n 0 c) *
        (∏ r ∈ Finset.Icc 1 k, ∏ c ∈ Finset.range m, hookLen m k n r c) *
        ((n + k).factorial * ∏ j ∈ Finset.Icc 1 k, (j - 1).factorial)
        = ((∏ c ∈ Finset.range (n + m), hookLen m k n 0 c) * (n + k).factorial) *
            ((∏ r ∈ Finset.Icc 1 k, ∏ c ∈ Finset.range m, hookLen m k n r c) *
              ∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) := by ring
    _ = n.factorial * (n + m + k).factorial * ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial := by
      rw [hrow0, hrows]

private lemma hook_equiv_and_dvd (m k n : ℕ) :
    gosperC m k n = ((n + m * (k + 1)).factorial : ℚ) / (hookProd m k n : ℚ) ∧
    hookProd m k n ∣ (n + m * (k + 1)).factorial := by
  have heq : gosperC m k n = ((n + m * (k + 1)).factorial : ℚ) / (hookProd m k n : ℚ) := by
    rw [gosperC_eq_reduced]
    have hd1 : ((n.factorial * (n + m + k).factorial *
        ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos
        (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Finset.prod_pos fun _ _ => Nat.factorial_pos _)))
    have hd2 : (hookProd m k n : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (hookProd_pos m k n))
    rw [div_eq_div_iff hd1 hd2]
    have hnat :
        (n + k).factorial * (n + m * (k + 1)).factorial *
            (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) * hookProd m k n =
          (n + m * (k + 1)).factorial *
            (n.factorial * (n + m + k).factorial *
              ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial) := by
      rw [← hookProd_mul_eq m k n]
      ring
    exact_mod_cast hnat
  refine ⟨heq, nat_dvd_of_rat_int (hookProd_pos m k n) ?_⟩
  obtain ⟨z, hz⟩ := gosperC_is_int m k n
  exact ⟨z, hz.trans heq⟩

private lemma fact_prod_symm (m k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) * (∏ i ∈ Finset.range m, (k + i).factorial) =
      (∏ i ∈ Finset.range m, i.factorial) * (∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial) := by
  have h1 : ∏ j ∈ Finset.Icc 1 k, (j - 1).factorial = ∏ t ∈ Finset.range k, t.factorial := by
    refine Finset.prod_nbij' (fun j => j - 1) (fun t => t + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
    · intro t ht; simp only [Finset.mem_range] at ht; simp only [Finset.mem_Icc]; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro t _; omega
    · intro _ _; rfl
  have h2 : ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial =
      ∏ t ∈ Finset.range k, (m + t).factorial := by
    refine Finset.prod_nbij' (fun j => j - 1) (fun t => t + 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
    · intro t ht; simp only [Finset.mem_range] at ht; simp only [Finset.mem_Icc]; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro t _; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj; congr 1; omega
  rw [h1, h2, ← Finset.prod_range_add (fun t => t.factorial) k m,
    ← Finset.prod_range_add (fun t => t.factorial) m k, add_comm k m]

private lemma mihailovs_formula (m k n : ℕ) :
    gosperC m k n =
      ((n + m * k + m).factorial : ℚ) / (n.factorial : ℚ) *
        ∏ i ∈ Finset.range m,
          (i.factorial : ℚ) / (((k + i).factorial : ℚ) * ((n + k + i + 1 : ℕ) : ℚ)) := by
  rw [gosperC_eq_reduced, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    div_mul_div_comm]
  have hd1 : ((n.factorial * (n + m + k).factorial *
      ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Finset.prod_pos fun _ _ => Nat.factorial_pos _)))
  have hd2 : (n.factorial : ℚ) *
      ((∏ i ∈ Finset.range m, ((k + i).factorial : ℚ)) *
        ∏ i ∈ Finset.range m, ((n + k + i + 1 : ℕ) : ℚ)) ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (mul_ne_zero ?_ ?_)
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
        Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_div_iff hd1 hd2]
  have hprod_lin : (n + k).factorial * ∏ i ∈ Finset.range m, (n + k + i + 1) =
      (n + m + k).factorial := by
    have hbij : ∏ i ∈ Finset.range m, (n + k + i + 1) = ∏ j ∈ Finset.Icc 1 m, ((n + k) + j) := by
      refine Finset.prod_nbij' (fun i => i + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
      · intro _ _; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
      · intro _ _; omega
    rw [hbij, prod_Icc_add_factorial (n + k) m]
    congr 1; omega
  have hsym := fact_prod_symm m k
  have hmul : n + m * (k + 1) = n + m * k + m := by ring
  have hnat :
      (n + k).factorial * (n + m * (k + 1)).factorial *
          (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) *
          (n.factorial *
            ((∏ i ∈ Finset.range m, (k + i).factorial) *
              ∏ i ∈ Finset.range m, (n + k + i + 1))) =
        (n + m * k + m).factorial * (∏ i ∈ Finset.range m, i.factorial) *
          (n.factorial * (n + m + k).factorial *
            ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial) := by
    rw [hmul]
    calc
      (n + k).factorial * (n + m * k + m).factorial *
          (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) *
          (n.factorial *
            ((∏ i ∈ Finset.range m, (k + i).factorial) *
              ∏ i ∈ Finset.range m, (n + k + i + 1)))
          = (n + m * k + m).factorial * n.factorial *
              ((n + k).factorial * ∏ i ∈ Finset.range m, (n + k + i + 1)) *
              ((∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) *
                ∏ i ∈ Finset.range m, (k + i).factorial) := by ring
      _ = (n + m * k + m).factorial * n.factorial * (n + m + k).factorial *
              ((∏ i ∈ Finset.range m, i.factorial) *
                ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial) := by rw [hprod_lin, hsym]
      _ = (n + m * k + m).factorial * (∏ i ∈ Finset.range m, i.factorial) *
            (n.factorial * (n + m + k).factorial *
              ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial) := by ring
  have hQ : (((n + k).factorial * (n + m * (k + 1)).factorial *
        (∏ j ∈ Finset.Icc 1 k, (j - 1).factorial) *
        (n.factorial *
          ((∏ i ∈ Finset.range m, (k + i).factorial) *
            ∏ i ∈ Finset.range m, (n + k + i + 1))) : ℕ) : ℚ) =
      (((n + m * k + m).factorial * (∏ i ∈ Finset.range m, i.factorial) *
        (n.factorial * (n + m + k).factorial *
          ∏ j ∈ Finset.Icc 1 k, (m + j - 1).factorial) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  simpa only [Nat.cast_mul, Nat.cast_prod] using hQ

end A087659C2

theorem OMA.solution : type_of% @OMA.S_oeis_a087659_c2.main :=
  ⟨A087659C2.parent_m3, A087659C2.gosper_dvd, A087659C2.gosperC_spec3,
    A087659C2.hook_equiv_and_dvd, A087659C2.mihailovs_formula⟩
