import OMAStatements.S_mo_351790_c2

/-!
Proof of `OMA.S_mo_351790_c2.main`.
Credit: @pankajarm; parent statement statements/mo-351790.lean by @caa1982 (pull request 23173);
parent proof proofs/mo-351790.lean by @Stefano299 (pull request 26314).
-/

namespace OMA.S_mo_351790_c2

open Matrix

private lemma pm_one_sq {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma pm_one_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma equalAbsSO_one : ∃ Q : Matrix (Fin 1) (Fin 1) ℝ, IsEqualAbsSO Q := by
  refine ⟨1, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro i j k l
    rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k, Fin.eq_zero l]
  · intro i _ j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp

private lemma not_equalAbsSO_two : ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, IsEqualAbsSO Q := by
  rintro ⟨Q, hQ, hdet, habs, hpos⟩
  have h1 : (1 : Fin 2).val + 1 = 2 := rfl
  have hp0 := hpos 1 h1 0
  have hp1 := hpos 1 h1 1
  set c : ℝ := Q 1 1
  have hc : 0 < c := hp1.1
  have h01 : Q 0 1 = c := by
    have h := habs 0 1 1 1
    rw [abs_of_pos hp0.1, abs_of_pos hc] at h
    exact h
  have h10 : Q 1 0 = c := by
    have h := habs 1 0 1 1
    rw [abs_of_pos hp0.2, abs_of_pos hc] at h
    exact h
  have horth : (Qᵀ * Q) 0 1 = 0 := by
    rw [hQ]
    simp
  rw [Matrix.mul_apply, Fin.sum_univ_two] at horth
  simp only [transpose_apply] at horth
  rw [h01, h10] at horth
  have h00 : Q 0 0 = -c := by
    nlinarith
  rw [Matrix.det_fin_two, h00, h01, h10] at hdet
  nlinarith

private lemma exists_hadamard_of_equalAbs_orth {n : ℕ} (hn : 1 ≤ n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1)
    (habs : ∀ i j k l, |Q i j| = |Q k l|) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamard H := by
  let i0 : Fin n := ⟨0, by omega⟩
  set c : ℝ := |Q i0 i0|
  have habs_c : ∀ i j, |Q i j| = c := fun i j => habs i j i0 i0
  have hsq_c : ∀ i j, Q i j ^ 2 = c ^ 2 := by
    intro i j
    rw [← sq_abs, habs_c i j]
  have hnc2 : (n : ℝ) * c ^ 2 = 1 := by
    have hdiag : (Qᵀ * Q) i0 i0 = 1 := by
      rw [hQ]
      simp
    rw [Matrix.mul_apply] at hdiag
    have hsum : ∑ i : Fin n, Qᵀ i0 i * Q i i0 = (n : ℝ) * c ^ 2 := by
      calc ∑ i : Fin n, Qᵀ i0 i * Q i i0
          = ∑ i : Fin n, Q i i0 ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [transpose_apply, sq]
        _ = ∑ _i : Fin n, c ^ 2 := Finset.sum_congr rfl fun i _ => hsq_c i i0
        _ = (n : ℝ) * c ^ 2 := by simp
    linarith
  have hc_pos : 0 < c := by
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0] at hnc2
      norm_num at hnc2
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hc_ne)
  let H : Matrix (Fin n) (Fin n) ℤ := fun i j => if 0 ≤ Q i j then 1 else -1
  have hH_pm : ∀ i j, H i j = 1 ∨ H i j = -1 := by
    intro i j
    dsimp only [H]
    split_ifs <;> simp
  have hQ_eq : ∀ i j, Q i j = c * (H i j : ℝ) := by
    intro i j
    dsimp only [H]
    split_ifs with h
    · simp only [Int.cast_one, mul_one]
      rw [← abs_of_nonneg h, habs_c i j]
    · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      have hlt : Q i j < 0 := lt_of_not_ge h
      have := abs_of_neg hlt
      rw [habs_c i j] at this
      linarith
  refine ⟨H, hH_pm, ?_⟩
  ext j k
  have hreal : c ^ 2 * (((Hᵀ * H) j k : ℤ) : ℝ) = c ^ 2 * ((((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) j k : ℤ) : ℝ) := by
    have hlhs : c ^ 2 * (((Hᵀ * H) j k : ℤ) : ℝ) = (Qᵀ * Q) j k := by
      simp only [Matrix.mul_apply, transpose_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hQ_eq i j, hQ_eq i k]
      ring
    rw [hlhs, hQ]
    by_cases hjk : j = k
    · subst hjk
      simp [one_apply]
      linarith
    · simp [one_apply, hjk]
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc_pos)
  have hreal' : (((Hᵀ * H) j k : ℤ) : ℝ) = ((((n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) j k : ℤ) : ℝ) :=
    mul_left_cancel₀ hc2_ne hreal
  exact_mod_cast hreal'

private lemma hadamard_dvd_four {n : ℕ} (hn : 3 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsHadamard H) : 4 ∣ n := by
  obtain ⟨hpm, horth⟩ := hH
  let c0 : Fin n := ⟨0, by omega⟩
  let c1 : Fin n := ⟨1, by omega⟩
  let c2 : Fin n := ⟨2, by omega⟩
  have h01 : c0 ≠ c1 := by
    intro h
    have := congrArg Fin.val h
    simp [c0, c1] at this
  have h02 : c0 ≠ c2 := by
    intro h
    have := congrArg Fin.val h
    simp [c0, c2] at this
  have h12 : c1 ≠ c2 := by
    intro h
    have := congrArg Fin.val h
    simp [c1, c2] at this
  have hdot : ∀ a b : Fin n, ∑ i : Fin n, H i a * H i b = if a = b then (n : ℤ) else 0 := by
    intro a b
    have h := congrFun (congrFun horth a) b
    simpa [Matrix.mul_apply, transpose_apply, one_apply] using h
  have hsum_eq : ∑ i : Fin n, (H i c0 + H i c1) * (H i c0 + H i c2) = (n : ℤ) := by
    have hexp : ∀ i : Fin n, (H i c0 + H i c1) * (H i c0 + H i c2) =
        H i c0 * H i c0 + H i c0 * H i c2 + H i c1 * H i c0 + H i c1 * H i c2 := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    rw [hdot c0 c0, hdot c0 c2, hdot c1 c0, hdot c1 c2]
    simp [h01.symm, h02, h12]
  have hdvd_term : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (4 : ℤ) ∣ (H i c0 + H i c1) * (H i c0 + H i c2) := by
    intro i _
    rcases hpm i c0 with h0 | h0 <;> rcases hpm i c1 with h1 | h1 <;>
      rcases hpm i c2 with h2 | h2 <;> simp [h0, h1, h2]
  have hdvdZ : (4 : ℤ) ∣ (n : ℤ) := by
    rw [← hsum_eq]
    exact Finset.dvd_sum hdvd_term
  exact Int.natCast_dvd_natCast.mp hdvdZ

private lemma exists_equalAbsSO_of_hadamard {n : ℕ} (hn : 3 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsHadamard H) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsEqualAbsSO Q := by
  obtain ⟨hpm, horth⟩ := hH
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_eq : ∀ i : Fin n, i.val + 1 = n ↔ i = last := by
    intro i
    constructor
    · intro h
      ext
      dsimp only [last]
      omega
    · rintro rfl
      dsimp only [last]
      omega
  -- Step 1, normalize the last row to all +1
  let H1 : Matrix (Fin n) (Fin n) ℤ := fun i j => H i j * H last j
  have hH1_pm : ∀ i j, H1 i j = 1 ∨ H1 i j = -1 := fun i j =>
    pm_one_mul (hpm i j) (hpm last j)
  have hH1_last_row : ∀ j, H1 last j = 1 := fun j => pm_one_sq (hpm last j)
  have hH1_orth : H1ᵀ * H1 = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext j k
    have h := congrFun (congrFun horth j) k
    simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, one_apply, zsmul_eq_mul] at h ⊢
    have hfac : ∑ i : Fin n, H1 i j * H1 i k =
        (H last j * H last k) * ∑ i : Fin n, H i j * H i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [H1]
      ring
    rw [hfac, h]
    by_cases hjk : j = k
    · subst hjk
      simp [pm_one_sq (hpm last j)]
    · simp [hjk]
  -- Step 2, normalize the last column to all +1 (preserving the last row)
  let H2 : Matrix (Fin n) (Fin n) ℤ := fun i j => H1 i last * H1 i j
  have hH2_pm : ∀ i j, H2 i j = 1 ∨ H2 i j = -1 := fun i j =>
    pm_one_mul (hH1_pm i last) (hH1_pm i j)
  have hH2_last_row : ∀ j, H2 last j = 1 := by
    intro j
    dsimp only [H2]
    rw [hH1_last_row last, hH1_last_row j, one_mul]
  have hH2_last_col : ∀ i, H2 i last = 1 := fun i => pm_one_sq (hH1_pm i last)
  have hH2_orth : H2ᵀ * H2 = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext j k
    have h := congrFun (congrFun hH1_orth j) k
    simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, one_apply, zsmul_eq_mul] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [H2]
    have hsq : H1 i last * H1 i last = 1 := pm_one_sq (hH1_pm i last)
    calc H1 i last * H1 i j * (H1 i last * H1 i k)
        = (H1 i last * H1 i last) * (H1 i j * H1 i k) := by ring
      _ = H1 i j * H1 i k := by rw [hsq, one_mul]
  -- Step 3, scale H2 by (sqrt n)⁻¹ into O(n)
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hc_pos : 0 < c := by positivity
  have hcsq : c ^ 2 * (n : ℝ) = 1 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hn_pos), inv_mul_cancel₀ (ne_of_gt hn_pos)]
  let Q2 : Matrix (Fin n) (Fin n) ℝ := fun i j => c * (H2 i j : ℝ)
  have hQ2_orth : Q2ᵀ * Q2 = 1 := by
    ext j k
    have h := congrFun (congrFun hH2_orth j) k
    have hR : ∑ i : Fin n, (H2 i j : ℝ) * (H2 i k : ℝ) = if j = k then (n : ℝ) else 0 := by
      have h' : ((∑ i : Fin n, H2 i j * H2 i k : ℤ) : ℝ) =
          (((if j = k then (n : ℤ) else 0) : ℤ) : ℝ) := by
        exact_mod_cast (by simpa [Matrix.mul_apply, transpose_apply, one_apply] using h)
      simpa [Int.cast_sum, Int.cast_mul, apply_ite] using h'
    rw [Matrix.mul_apply]
    have hcalc : ∑ i : Fin n, Q2ᵀ j i * Q2 i k =
        c ^ 2 * ∑ i : Fin n, (H2 i j : ℝ) * (H2 i k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [transpose_apply]
      dsimp only [Q2]
      ring
    rw [hcalc, hR]
    by_cases hjk : j = k
    · subst hjk
      simp [one_apply, hcsq]
    · simp [one_apply, hjk]
  have hQ2_abs : ∀ i j, |Q2 i j| = c := by
    intro i j
    dsimp only [Q2]
    rcases hH2_pm i j with h | h <;> simp [h, abs_of_pos hc_pos]
  have hQ2_pos : ∀ i : Fin n, i.val + 1 = n → ∀ j : Fin n, 0 < Q2 j i ∧ 0 < Q2 i j := by
    intro i hi j
    rw [(hlast_eq i).mp hi]
    simp [Q2, hH2_last_col j, hH2_last_row j, hc_pos]
  have hdet_sq : Q2.det * Q2.det = 1 := by
    calc Q2.det * Q2.det
        = Q2ᵀ.det * Q2.det := by rw [det_transpose]
      _ = (Q2ᵀ * Q2).det := (det_mul Q2ᵀ Q2).symm
      _ = (1 : Matrix (Fin n) (Fin n) ℝ).det := by rw [hQ2_orth]
      _ = 1 := det_one
  have hdet_pm : Q2.det = 1 ∨ Q2.det = -1 := by
    have hsq : Q2.det ^ 2 = 1 := by rw [sq, hdet_sq]
    exact sq_eq_one_iff.mp hsq
  rcases hdet_pm with hdet1 | hdetm1
  · exact ⟨Q2, hQ2_orth, hdet1, fun i j k l => by rw [hQ2_abs, hQ2_abs], hQ2_pos⟩
  · -- Step 4, swap rows 0 and 1 (both < last since n ≥ 3) to flip determinant to +1
    let r0 : Fin n := ⟨0, by omega⟩
    let r1 : Fin n := ⟨1, by omega⟩
    have hr01 : r0 ≠ r1 := by
      intro h
      have := congrArg Fin.val h
      simp [r0, r1] at this
    have hr0_last : last ≠ r0 := by
      intro h
      have := congrArg Fin.val h
      dsimp only [last, r0] at this
      omega
    have hr1_last : last ≠ r1 := by
      intro h
      have := congrArg Fin.val h
      dsimp only [last, r1] at this
      omega
    let σ : Equiv.Perm (Fin n) := Equiv.swap r0 r1
    let Q3 : Matrix (Fin n) (Fin n) ℝ := Q2.submatrix σ id
    refine ⟨Q3, ?_, ?_, ?_, ?_⟩
    · ext j k
      have h := congrFun (congrFun hQ2_orth j) k
      rw [← h]
      simp only [Matrix.mul_apply, transpose_apply, Q3, submatrix_apply, id_eq]
      exact Equiv.sum_comp σ (fun i => Q2 i j * Q2 i k)
    · dsimp only [Q3]
      rw [Matrix.det_permute, Equiv.Perm.sign_swap hr01, hdetm1]
      norm_num
    · intro i j k l
      simp only [Q3, submatrix_apply, id_eq, hQ2_abs]
    · intro i hi j
      have hli : i = last := (hlast_eq i).mp hi
      subst hli
      have hσ_last : σ last = last := Equiv.swap_apply_of_ne_of_ne hr0_last hr1_last
      simp only [Q3, submatrix_apply, id_eq, hσ_last]
      exact ⟨(hQ2_pos last ((hlast_eq last).mpr rfl) (σ j)).1,
        (hQ2_pos last ((hlast_eq last).mpr rfl) j).2⟩

private lemma hadamard_one : ∃ H : Matrix (Fin 1) (Fin 1) ℤ, IsHadamard H := by
  refine ⟨1, ?_, ?_⟩
  · intro i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  · simp

private lemma hadamard_congr {m n : ℕ} (h : m = n) :
    (∃ H : Matrix (Fin m) (Fin m) ℤ, IsHadamard H) →
    (∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamard H) := by
  subst h
  exact id

private lemma hadamard_double {n : ℕ}
    (h : ∃ H : Matrix (Fin n) (Fin n) ℤ, IsHadamard H) :
    ∃ H : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ, IsHadamard H := by
  obtain ⟨H, hpm, horth⟩ := h
  let e : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv
  let s : Fin 2 → Fin 2 → ℤ := fun a b => if a = 1 ∧ b = 1 then -1 else 1
  have hs_pm : ∀ a b, s a b = 1 ∨ s a b = -1 := by
    intro a b
    dsimp only [s]
    split_ifs <;> simp
  have hs_orth : ∀ b1 b2 : Fin 2, ∑ a : Fin 2, s a b1 * s a b2 = if b1 = b2 then 2 else 0 := by
    decide
  let H' : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ := fun i j =>
    s (e.symm i).1 (e.symm j).1 * H (e.symm i).2 (e.symm j).2
  refine ⟨H', fun i j => pm_one_mul (hs_pm _ _) (hpm _ _), ?_⟩
  ext j k
  rw [Matrix.mul_apply]
  have hre : ∑ i : Fin (2 * n), H'ᵀ j i * H' i k =
      ∑ p : Fin 2 × Fin n, H' (e p) j * H' (e p) k := by
    simpa [transpose_apply] using (Equiv.sum_comp e (fun i => H' i j * H' i k)).symm
  rw [hre]
  simp only [H', Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hsplit : ∑ a : Fin 2, ∑ r : Fin n,
      (s a (e.symm j).1 * H r (e.symm j).2) * (s a (e.symm k).1 * H r (e.symm k).2) =
      (∑ a : Fin 2, s a (e.symm j).1 * s a (e.symm k).1) *
      (∑ r : Fin n, H r (e.symm j).2 * H r (e.symm k).2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsplit, hs_orth]
  have hH_dot : ∑ r : Fin n, H r (e.symm j).2 * H r (e.symm k).2 =
      if (e.symm j).2 = (e.symm k).2 then (n : ℤ) else 0 := by
    have hdot := congrFun (congrFun horth (e.symm j).2) (e.symm k).2
    simpa [Matrix.mul_apply, transpose_apply, one_apply] using hdot
  rw [hH_dot]
  by_cases hjk : j = k
  · subst hjk
    simp [one_apply]
  · have hne : e.symm j ≠ e.symm k := fun heq => hjk (e.symm.injective heq)
    have hne_or : (e.symm j).1 ≠ (e.symm k).1 ∨ (e.symm j).2 ≠ (e.symm k).2 := by
      by_cases h1 : (e.symm j).1 = (e.symm k).1
      · right
        intro h2
        exact hne (Prod.ext h1 h2)
      · exact Or.inl h1
    rcases hne_or with h1 | h2
    · simp [one_apply, hjk, h1]
    · simp [one_apply, hjk, h2]

private lemma hadamard_pow_two : ∀ k : ℕ, ∃ H : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ, IsHadamard H
  | 0 => hadamard_one
  | k + 1 => hadamard_congr (pow_succ' 2 k).symm (hadamard_double (hadamard_pow_two k))

private def paley12 : Matrix (Fin 12) (Fin 12) ℤ := fun i j =>
  if i.val = 0 ∨ j.val = 0 then 1
  else
    let d := (i.val + 11 - j.val) % 11
    if d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 9 then 1 else -1

private lemma paley12_hadamard : IsHadamard paley12 := by
  refine ⟨?_, ?_⟩
  · intro i j
    dsimp only [paley12]
    split_ifs <;> simp
  · ext i j
    revert i j
    decide +kernel

private lemma hadamard_twelve_mul_pow_two :
    ∀ k : ℕ, ∃ H : Matrix (Fin (12 * 2 ^ k)) (Fin (12 * 2 ^ k)) ℤ, IsHadamard H
  | 0 => ⟨paley12, paley12_hadamard⟩
  | k + 1 =>
    hadamard_congr (by ring : 2 * (12 * 2 ^ k) = 12 * 2 ^ (k + 1))
      (hadamard_double (hadamard_twelve_mul_pow_two k))

end OMA.S_mo_351790_c2

open OMA.S_mo_351790_c2

theorem OMA.solution : type_of% @OMA.S_mo_351790_c2.main := by
  have hpow2 : ∀ k ≥ 2, ∃ Q : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ, IsEqualAbsSO Q := by
    intro k hk
    have hge3 : 3 ≤ 2 ^ k := by
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    obtain ⟨H, hH⟩ := hadamard_pow_two k
    exact exists_equalAbsSO_of_hadamard hge3 hH
  have h12pow2 : ∀ k : ℕ, ∃ Q : Matrix (Fin (12 * 2 ^ k)) (Fin (12 * 2 ^ k)) ℝ, IsEqualAbsSO Q := by
    intro k
    have hge3 : 3 ≤ 12 * 2 ^ k := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    obtain ⟨H, hH⟩ := hadamard_twelve_mul_pow_two k
    exact exists_equalAbsSO_of_hadamard hge3 hH
  refine ⟨?_, ⟨equalAbsSO_one, not_equalAbsSO_two, ?_⟩, ?_, ⟨hpow2, h12pow2⟩⟩
  · obtain ⟨Q, hQ, hdet, habs, hpos⟩ := hpow2 3 (by omega)
    exact ⟨Q, hQ, hdet, fun i j => habs i j 0 0, fun i => hpos 7 rfl i⟩
  · intro n hn
    constructor
    · rintro ⟨Q, hQ, _, habs, _⟩
      exact exists_hadamard_of_equalAbs_orth (by omega) hQ habs
    · rintro ⟨H, hH⟩
      exact exists_equalAbsSO_of_hadamard hn hH
  · intro n hn ⟨Q, hQ, habs⟩
    obtain ⟨H, hH⟩ := exists_hadamard_of_equalAbs_orth (by omega) hQ habs
    exact hadamard_dvd_four hn hH
