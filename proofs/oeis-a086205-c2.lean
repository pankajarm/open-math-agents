import OMAStatements.S_oeis_a086205_c2

/-!
# Proof of `oeis-a086205-c2`

- Part 1 (`parent_bala_det`): Bala's `z`-shift determinant invariance, preserved from
  `proofs/oeis-a086205.lean` (first proof PR 38269 by `@Genbox`, shortened on main by
  `@Ixionnyu` in PR 385207).
- Part 2 (`weyl_schur_identity`, `staircase_schur_poly`): Induction on `n` proving the Weyl
  character / alternant identity `schurPoly lam * vdm n = altPoly lam` in
  `MvPolynomial (Fin n) ℤ` for every antitone shape `lam : Fin n → ℕ`, via the exact
  Gelfand-Tsetlin interlacing bijection and elementary lower-unitriangular column operations.
  Canceling the nonzero Vandermonde polynomial `vdm n` yields
  `schurPoly (staircase n) = (∏ i, X i) * ∏_{i < j} (X i + X j)`, whose specialization at
  `X_i = 1` proves Meeussen's conjecture `(staircaseSSYT n).card = 2 ^ (n * (n - 1) / 2)`
  and whose specialization at `X_i = i + 1` yields `a n`.
- Part 3 (`a_closed_prod1`, `a_closed_prod2`, `a_rec1`, `a_rec2`): Exact Vandermonde
  evaluation of `a n = det (binomial(i^2, j))_{1 ≤ i, j ≤ n}` via falling-factorial
  upper-unitriangular factorization, establishing both closed product formulas, the Schur
  evaluation identity, and Bala's two recurrences.

Credit: `@pankajarm`; extending `oeis-a086205` by `@goncalomsdias` (statement, PR 37409),
`@Genbox` (first proof, PR 38269), and `@Ixionnyu` (shortener on main, PR 385207).
-/

namespace A086205C2

open Finset MvPolynomial OMA.S_oeis_a086205_c2

/-! ### Part 1: Parent `z`-shift determinant invariance -/

private lemma gchoose_eq (x : ℂ) (j : ℕ) : gchoose x j = Ring.choose x j := by
  rw [Ring.choose_eq_smul, gchoose]
  have h : (descPochhammer ℂ j).eval x = (descPochhammer ℤ j).smeval x := by
    rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      descPochhammer_map]
  rw [h, div_eq_inv_mul, Algebra.smul_def]
  simp

private lemma parent_bala_det (n : ℕ) (z : ℂ) :
    Matrix.det (Matrix.of fun i j : Fin (n + 1) => gchoose ((i.val : ℂ) ^ 2 + z) j.val)
      = (a n : ℂ) := by
  set P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i k => (((i.val ^ 2).choose k.val : ℕ) : ℂ) with hP
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun k j => if k.val ≤ j.val then gchoose z (j.val - k.val) else 0 with hU
  have hM : (Matrix.of fun i j : Fin (n + 1) => gchoose ((i.val : ℂ) ^ 2 + z) j.val) = P * U := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, hP, hU]
    rw [← Nat.cast_pow, gchoose_eq, Ring.add_choose_eq _ (Commute.all _ _),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Fin.sum_univ_eq_sum_range (fun k => ((i.val ^ 2).choose k : ℂ) *
      (if k ≤ j.val then gchoose z (j.val - k) else 0)) (n + 1)]
    simp only [Ring.choose_natCast, gchoose_eq, mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_range, mem_filter]
    omega
  have hU1 : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU, gchoose_eq]
    · intro i j hij
      simp only [hU, Matrix.of_apply]
      rw [if_neg]
      exact not_le.mpr hij
  rw [hM, Matrix.det_mul, hU1, mul_one, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hP]
  unfold a
  have h := RingHom.map_det (Int.castRingHom ℂ)
    (Matrix.of fun i j : Fin n => (((i.val + 1) ^ 2).choose (j.val + 1) : ℤ))
  rw [eq_intCast] at h
  rw [h]
  congr 1

/-! ### Part 2: Weyl character identity for SSYTs via Gelfand-Tsetlin branching -/

private def ssytSet {n : ℕ} (lam : Fin n → ℕ) : Finset ((i : Fin n) → Fin (lam i) → Fin n) :=
  Finset.univ.filter fun T =>
    (∀ (i : Fin n) (j₁ j₂ : Fin (lam i)), j₁ ≤ j₂ → T i j₁ ≤ T i j₂) ∧
    (∀ (i₁ i₂ : Fin n) (j₁ : Fin (lam i₁)) (j₂ : Fin (lam i₂)),
      i₁ < i₂ → j₁.val = j₂.val → T i₁ j₁ < T i₂ j₂)

private noncomputable def schurPoly {n : ℕ} (lam : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ T ∈ ssytSet lam, ∏ i : Fin n, ∏ j : Fin (lam i), X (T i j)

private noncomputable def altPoly {n : ℕ} (lam : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  Matrix.det (Matrix.of fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (lam j + (n - 1 - j.val)))

private noncomputable def vdm (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  Matrix.det (Matrix.of fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - j.val))

private lemma geom_telescope {R : Type*} [CommRing R] (u v : R) {c b : ℕ} (hcb : c ≤ b) :
    (u - v) * ∑ m ∈ Finset.Ico c b, u ^ m * v ^ (b - 1 - m) = u ^ b - u ^ c * v ^ (b - c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hcb
  clear hcb
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show c + (d + 1) = (c + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have hrew : ∀ m ∈ Finset.Ico c (c + d),
        u ^ m * v ^ (c + d + 1 - 1 - m) = v * (u ^ m * v ^ (c + d - 1 - m)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [show c + d + 1 - 1 - m = (c + d - 1 - m) + 1 by omega, pow_succ]
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, mul_add]
    have h1 : (u - v) * (v * ∑ m ∈ Finset.Ico c (c + d), u ^ m * v ^ (c + d - 1 - m)) =
        v * ((u - v) * ∑ m ∈ Finset.Ico c (c + d), u ^ m * v ^ (c + d - 1 - m)) := by ring
    rw [h1, ih]
    simp only [show c + d + 1 - 1 - (c + d) = 0 by omega, pow_zero, mul_one,
      show c + d + 1 - c = (c + d - c) + 1 by omega, pow_succ]
    ring

private lemma det_col_sum {n : ℕ} {R : Type*} [CommRing R]
    (s : Fin n → Finset ℕ) (f : Fin n → ℕ → Fin n → R) :
    Matrix.det (Matrix.of fun i j : Fin n => ∑ m ∈ s j, f j m i) =
      ∑ m ∈ Fintype.piFinset s, Matrix.det (Matrix.of fun i j : Fin n => f j (m j) i) := by
  simp only [Matrix.det_apply, Matrix.of_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ∏ j : Fin n, ∑ m ∈ s j, f j m (σ j) =
        ∑ m ∈ Fintype.piFinset s, ∏ j : Fin n, f j (m j) (σ j) := by
    intro σ
    rw [Finset.prod_sum, Finset.sum_univ_pi]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only
    exact Finset.prod_attach Finset.univ (fun j => f j (m j) (σ j))
  simp_rw [hprod, Finset.smul_sum]
  exact Finset.sum_comm

private lemma det_alt_step {n : ℕ} {R : Type*} [CommRing R]
    (x : Fin (n + 1) → R) (a : Fin (n + 1) → ℕ)
    (ha : ∀ j : Fin n, a j.succ < a j.castSucc) :
    Matrix.det (Matrix.of fun i j : Fin (n + 1) => x i ^ a j) =
      (∏ i : Fin n, (x i.castSucc - x (Fin.last n))) * x (Fin.last n) ^ a (Fin.last n) *
        ∑ m ∈ Fintype.piFinset (fun j : Fin n => Finset.Ico (a j.succ) (a j.castSucc)),
          (∏ j : Fin n, x (Fin.last n) ^ (a j.castSucc - 1 - m j)) *
            Matrix.det (Matrix.of fun i j : Fin n => x i.castSucc ^ m j) := by
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => x i ^ a j
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun k j =>
      if k = j then 1
      else if k.val = j.val + 1 then -(x (Fin.last n) ^ (a j - a k))
      else 0
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [U]
    · intro i j hij
      simp only [U, Matrix.of_apply]
      have hne : i ≠ j := ne_of_lt hij
      have hns : ¬ (i.val = j.val + 1) := by
        have : i.val < j.val := hij
        omega
      simp [hne, hns]
  have hAU_last : ∀ j : Fin n, (A * U) (Fin.last n) j.castSucc = 0 := by
    intro j
    simp only [Matrix.mul_apply, A, U, Matrix.of_apply]
    have hne : j.castSucc ≠ j.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [Finset.sum_eq_add j.castSucc j.succ hne]
    · simp only [↓reduceIte, hne.symm, Fin.val_succ, Fin.val_castSucc, mul_one]
      have hle : a j.succ ≤ a j.castSucc := le_of_lt (ha j)
      rw [mul_neg, ← pow_add, Nat.add_sub_of_le hle, add_neg_cancel]
    · intro k _ ⟨hk1, hk2⟩
      simp only [hk1, ↓reduceIte]
      have h1 : ¬ (k.val = j.castSucc.val + 1) := by
        intro h; apply hk2; ext; simpa using h
      simp only [h1, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAU_last_last : (A * U) (Fin.last n) (Fin.last n) = x (Fin.last n) ^ a (Fin.last n) := by
    simp only [Matrix.mul_apply, A, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.last n)]
    · simp
    · intro k _ hk
      simp only [hk, ↓reduceIte]
      have hns : ¬ (k.val = (Fin.last n).val + 1) := by
        have := k.isLt; simp only [Fin.val_last]; omega
      simp only [hns, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hAU_upper : ∀ i j : Fin n,
      (A * U) i.castSucc j.castSucc =
        (x i.castSucc - x (Fin.last n)) *
          ∑ m ∈ Finset.Ico (a j.succ) (a j.castSucc),
            x i.castSucc ^ m * x (Fin.last n) ^ (a j.castSucc - 1 - m) := by
    intro i j
    simp only [Matrix.mul_apply, A, U, Matrix.of_apply]
    have hne : j.castSucc ≠ j.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [Finset.sum_eq_add j.castSucc j.succ hne]
    · simp only [↓reduceIte, hne.symm, Fin.val_succ, Fin.val_castSucc, mul_one]
      rw [geom_telescope (x i.castSucc) (x (Fin.last n)) (le_of_lt (ha j)), mul_neg, sub_eq_add_neg]
    · intro k _ ⟨hk1, hk2⟩
      simp only [hk1, ↓reduceIte]
      have h1 : ¬ (k.val = j.castSucc.val + 1) := by
        intro h; apply hk2; ext; simpa using h
      simp only [h1, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdet1 : A.det = (A * U).det := by rw [Matrix.det_mul, hU_det, mul_one]
  rw [hdet1, Matrix.det_succ_row (A * U) (Fin.last n)]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp only [Fin.val_last, show n + n = 2 * n by omega, pow_mul, neg_one_sq, one_pow,
      one_mul, hAU_last_last]
    have hsub : (A * U).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
        Matrix.diagonal (fun i : Fin n => x i.castSucc - x (Fin.last n)) *
          Matrix.of (fun i j : Fin n =>
            ∑ m ∈ Finset.Ico (a j.succ) (a j.castSucc),
              x i.castSucc ^ m * x (Fin.last n) ^ (a j.castSucc - 1 - m)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.diagonal_mul,
        Matrix.of_apply, hAU_upper]
    rw [hsub, Matrix.det_mul, Matrix.det_diagonal, det_col_sum]
    have hcol : ∀ m ∈ Fintype.piFinset (fun j : Fin n => Finset.Ico (a j.succ) (a j.castSucc)),
        Matrix.det (Matrix.of fun i j : Fin n =>
          x i.castSucc ^ m j * x (Fin.last n) ^ (a j.castSucc - 1 - m j)) =
        (∏ j : Fin n, x (Fin.last n) ^ (a j.castSucc - 1 - m j)) *
          Matrix.det (Matrix.of fun i j : Fin n => x i.castSucc ^ m j) := by
      intro m _
      have hm : (Matrix.of fun i j : Fin n =>
          x i.castSucc ^ m j * x (Fin.last n) ^ (a j.castSucc - 1 - m j)) =
          (Matrix.of fun i j : Fin n => x i.castSucc ^ m j) *
            Matrix.diagonal (fun j : Fin n => x (Fin.last n) ^ (a j.castSucc - 1 - m j)) := by
        ext i j
        simp [Matrix.mul_diagonal]
      rw [hm, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
    rw [Finset.sum_congr rfl hcol]
    ring
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    rw [hAU_last j', mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma ssyt_col_ge {n : ℕ} {lam : Fin n → ℕ}
    {T : (i : Fin n) → Fin (lam i) → Fin n} (hT : T ∈ ssytSet lam) (hlam : Antitone lam) :
    ∀ (i : Fin n) (j : Fin (lam i)), i.val ≤ (T i j).val := by
  simp only [ssytSet, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ m =>
    intro i
    induction i using Fin.induction with
    | zero => intro j; exact Nat.zero_le _
    | succ i ih =>
      intro j
      have hle : lam i.succ ≤ lam i.castSucc := hlam (Fin.castSucc_le_succ i)
      let j' : Fin (lam i.castSucc) := ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
      have hlt := hT.2 i.castSucc i.succ j' j (Fin.castSucc_lt_succ (i := i)) rfl
      have h1 := ih j'
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 hlt)

private lemma schur_branching {n : ℕ} (lam : Fin (n + 1) → ℕ) (hlam : Antitone lam) :
    schurPoly lam =
      ∑ mu ∈ Fintype.piFinset (fun i : Fin n => Finset.Icc (lam i.succ) (lam i.castSucc)),
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℤ) ^
          (lam (Fin.last n) + ∑ i : Fin n, (lam i.castSucc - mu i)) *
          MvPolynomial.rename Fin.castSucc (schurPoly mu) := by
  set I := Fintype.piFinset (fun i : Fin n => Finset.Icc (lam i.succ) (lam i.castSucc))
  have hmu_anti : ∀ mu ∈ I, Antitone mu := by
    intro mu hmu i₁ i₂ hle
    simp only [I, Fintype.mem_piFinset, Finset.mem_Icc] at hmu
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have h1 : mu i₂ ≤ lam i₂.castSucc := (hmu i₂).2
      have h2 : lam i₂.castSucc ≤ lam i₁.succ := hlam (by exact hlt)
      have h3 : lam i₁.succ ≤ mu i₁ := (hmu i₁).1
      exact le_trans h1 (le_trans h2 h3)
  let drop : ((i : Fin (n + 1)) → Fin (lam i) → Fin (n + 1)) → (Fin n → ℕ) :=
    fun T i => (Finset.univ.filter fun j : Fin (lam i.castSucc) => (T i.castSucc j).val < n).card
  have hdrop_mem : ∀ T ∈ ssytSet lam, drop T ∈ I := by
    intro T hT
    simp only [I, Fintype.mem_piFinset, Finset.mem_Icc, drop]
    intro i
    constructor
    · have hsub : Finset.univ.image (fun j : Fin (lam i.succ) =>
          (⟨j.val, lt_of_lt_of_le j.isLt (hlam (Fin.castSucc_le_succ i))⟩ : Fin (lam i.castSucc))) ⊆
          Finset.univ.filter (fun j : Fin (lam i.castSucc) => (T i.castSucc j).val < n) := by
        intro j hj
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨j₂, rfl⟩ := hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hT' := (Finset.mem_filter.mp hT).2
        have hlt := hT'.2 i.castSucc i.succ
          ⟨j₂.val, lt_of_lt_of_le j₂.isLt (hlam (Fin.castSucc_le_succ i))⟩ j₂
          (Fin.castSucc_lt_succ (i := i)) rfl
        have hle := (T i.succ j₂).isLt
        exact lt_of_lt_of_le hlt (Nat.le_of_lt_succ hle)
      calc lam i.succ = (Finset.univ : Finset (Fin (lam i.succ))).card := by simp
        _ = (Finset.univ.image (fun j : Fin (lam i.succ) =>
              (⟨j.val, lt_of_lt_of_le j.isLt (hlam (Fin.castSucc_le_succ i))⟩ :
                Fin (lam i.castSucc)))).card := by
            rw [Finset.card_image_of_injective]
            intro a b h
            exact Fin.ext (by simpa using congrArg Fin.val h)
        _ ≤ _ := Finset.card_le_card hsub
    · calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (lam i.castSucc))).card :=
            Finset.card_filter_le _ _
        _ = lam i.castSucc := by simp
  have hdrop_iff : ∀ T ∈ ssytSet lam, ∀ (i : Fin n) (j : Fin (lam i.castSucc)),
      (T i.castSucc j).val < n ↔ j.val < drop T i := by
    intro T hT i j
    have hmono := (Finset.mem_filter.mp hT).2.1 i.castSucc
    have hprefix : Finset.univ.filter (fun k : Fin (lam i.castSucc) => (T i.castSucc k).val < n) =
        Finset.univ.filter (fun k : Fin (lam i.castSucc) => k.val < drop T i) := by
      have hcard_eq : (Finset.univ.filter (fun k : Fin (lam i.castSucc) => k.val < drop T i)).card =
          drop T i := by
        have hle : drop T i ≤ lam i.castSucc := by
          have := hdrop_mem T hT
          simp only [I, Fintype.mem_piFinset, Finset.mem_Icc] at this
          exact (this i).2
        have himg : Finset.univ.filter (fun k : Fin (lam i.castSucc) => k.val < drop T i) =
            (Finset.univ : Finset (Fin (drop T i))).image
              (fun k => ⟨k.val, lt_of_lt_of_le k.isLt hle⟩) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hk; exact ⟨⟨k.val, hk⟩, rfl⟩
          · rintro ⟨a, rfl⟩; exact a.isLt
        rw [himg, Finset.card_image_of_injective]
        · simp
        · intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
      by_contra hne
      have hsub_or : ∀ (S₁ S₂ : Finset (Fin (lam i.castSucc))),
          (∀ a b, a ≤ b → b ∈ S₁ → a ∈ S₁) →
          (∀ a b, a ≤ b → b ∈ S₂ → a ∈ S₂) →
          S₁.card = S₂.card → S₁ = S₂ := by
        intro S₁ S₂ h1 h2 hc
        by_contra hne'
        have hex : (∃ a ∈ S₁, a ∉ S₂) ∧ (∃ b ∈ S₂, b ∉ S₁) := by
          constructor
          · by_contra h
            push Not at h
            exact hne' (Finset.eq_of_subset_of_card_le h (le_of_eq hc.symm))
          · by_contra h
            push Not at h
            exact hne' (Finset.eq_of_subset_of_card_le h (le_of_eq hc)).symm
        obtain ⟨⟨a, ha1, ha2⟩, ⟨b, hb2, hb1⟩⟩ := hex
        rcases le_total a b with hab | hba
        · exact ha2 (h2 a b hab hb2)
        · exact hb1 (h1 b a hba ha1)
      apply hne
      apply hsub_or
      · intro a b hab hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact lt_of_le_of_lt (hmono a b hab) hb
      · intro a b hab hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact lt_of_le_of_lt hab hb
      · exact hcard_eq.symm
    have hmem := Finset.ext_iff.mp hprefix j
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmem
  -- Partition ssytSet lam by fibers over drop T ∈ I
  have hpart : schurPoly lam =
      ∑ mu ∈ I, ∑ T ∈ (ssytSet lam).filter (fun T => drop T = mu),
        ∏ i : Fin (n + 1), ∏ j : Fin (lam i), X (T i j) := by
    unfold schurPoly
    rw [← Finset.sum_fiberwise_of_maps_to hdrop_mem]
  rw [hpart]
  refine Finset.sum_congr rfl fun mu hmu => ?_
  have hmu_bounds : ∀ i : Fin n, lam i.succ ≤ mu i ∧ mu i ≤ lam i.castSucc := by
    simpa only [I, Fintype.mem_piFinset, Finset.mem_Icc] using hmu
  -- Rewrite RHS sum over ssytSet mu
  rw [schurPoly, map_sum, Finset.mul_sum]
  -- Bijection between ssytSet mu and fiber (ssytSet lam).filter (drop = mu)
  let extT : ((i : Fin n) → Fin (mu i) → Fin n) → ((i : Fin (n + 1)) → Fin (lam i) → Fin (n + 1)) :=
    fun T' i =>
      Fin.lastCases
        (fun _ => Fin.last n)
        (fun k j => if h : j.val < mu k then (T' k ⟨j.val, h⟩).castSucc else Fin.last n)
        i
  symm
  refine Finset.sum_nbij extT ?_ ?_ ?_ ?_
  · intro T' hT'
    have hT'p := (Finset.mem_filter.mp hT').2
    simp only [Finset.mem_filter, ssytSet, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · intro j₁ j₂ _; simp [extT]
      · intro k j₁ j₂ hle
        simp only [extT, Fin.lastCases_castSucc]
        by_cases h2 : j₂.val < mu k
        · have h1 : j₁.val < mu k := lt_of_le_of_lt hle h2
          simp only [h1, h2, ↓reduceDIte]
          exact Fin.castSucc_le_castSucc_iff.mpr (hT'p.1 k ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩ hle)
        · simp only [h2, ↓reduceDIte]
          exact Fin.le_last _
    · intro i₁ i₂
      refine Fin.lastCases ?_ ?_ i₂
      · intro j₁ j₂ hlt hjeq
        obtain ⟨k₁, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hlt)
        simp only [extT, Fin.lastCases_last, Fin.lastCases_castSucc]
        have hlt1 : j₁.val < mu k₁ := by
          have h1 : j₂.val < lam (Fin.last n) := j₂.isLt
          have h2 : lam (Fin.last n) ≤ lam k₁.succ := hlam (Fin.le_last _)
          have h3 : lam k₁.succ ≤ mu k₁ := (hmu_bounds k₁).1
          omega
        simp only [hlt1, ↓reduceDIte]
        exact Fin.castSucc_lt_last _
      · intro k₂ j₁ j₂ hlt hjeq
        obtain ⟨k₁, rfl⟩ := Fin.exists_castSucc_eq.mpr
          (ne_of_lt (lt_trans hlt (Fin.castSucc_lt_last k₂)))
        have hklt : k₁ < k₂ := Fin.castSucc_lt_castSucc_iff.mp hlt
        simp only [extT, Fin.lastCases_castSucc]
        have h1 : j₁.val < mu k₁ := by
          have ha : j₂.val < lam k₂.castSucc := j₂.isLt
          have hb : lam k₂.castSucc ≤ lam k₁.succ := hlam (by exact hklt)
          have hc : lam k₁.succ ≤ mu k₁ := (hmu_bounds k₁).1
          omega
        simp only [h1, ↓reduceDIte]
        by_cases h2 : j₂.val < mu k₂
        · simp only [h2, ↓reduceDIte]
          exact Fin.castSucc_lt_castSucc_iff.mpr
            (hT'p.2 k₁ k₂ ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩ hklt hjeq)
        · simp only [h2, ↓reduceDIte]
          exact Fin.castSucc_lt_last _
    · funext k
      simp only [drop, extT, Fin.lastCases_castSucc]
      have hfil : Finset.univ.filter (fun j : Fin (lam k.castSucc) =>
          (if h : j.val < mu k then (T' k ⟨j.val, h⟩).castSucc else Fin.last n).val < n) =
          Finset.univ.filter (fun j : Fin (lam k.castSucc) => j.val < mu k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hj : j.val < mu k
        · simp [hj, (T' k ⟨j.val, hj⟩).isLt]
        · simp [hj]
      rw [hfil]
      have hle := (hmu_bounds k).2
      have himg : Finset.univ.filter (fun j : Fin (lam k.castSucc) => j.val < mu k) =
          (Finset.univ : Finset (Fin (mu k))).image
            (fun j => ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
        · rintro ⟨a, rfl⟩; exact a.isLt
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro T₁ _ T₂ _ heq
    funext k j
    have h1 := congrFun (congrFun heq k.castSucc) ⟨j.val, lt_of_lt_of_le j.isLt (hmu_bounds k).2⟩
    simp only [extT, Fin.lastCases_castSucc, j.isLt, ↓reduceDIte] at h1
    exact Fin.castSucc_injective n h1
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter] at hT
    obtain ⟨hTssyt, hTdrop⟩ := hT
    let T' : (i : Fin n) → Fin (mu i) → Fin n := fun k j =>
      ⟨(T k.castSucc ⟨j.val, lt_of_lt_of_le j.isLt (hmu_bounds k).2⟩).val,
        (hdrop_iff T hTssyt k ⟨j.val, lt_of_lt_of_le j.isLt (hmu_bounds k).2⟩).mpr
          (by rw [hTdrop]; exact j.isLt)⟩
    refine ⟨T', ?_, ?_⟩
    · simp only [Finset.mem_coe, ssytSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hTp := (Finset.mem_filter.mp hTssyt).2
      refine ⟨?_, ?_⟩
      · intro k j₁ j₂ hle
        exact hTp.1 k.castSucc
          ⟨j₁.val, lt_of_lt_of_le j₁.isLt (hmu_bounds k).2⟩
          ⟨j₂.val, lt_of_lt_of_le j₂.isLt (hmu_bounds k).2⟩ hle
      · intro k₁ k₂ j₁ j₂ hlt hjeq
        exact hTp.2 k₁.castSucc k₂.castSucc
          ⟨j₁.val, lt_of_lt_of_le j₁.isLt (hmu_bounds k₁).2⟩
          ⟨j₂.val, lt_of_lt_of_le j₂.isLt (hmu_bounds k₂).2⟩
          (Fin.castSucc_lt_castSucc_iff.mpr hlt) hjeq
    · funext i
      refine Fin.lastCases ?_ ?_ i
      · funext j
        simp only [extT, Fin.lastCases_last]
        have hge := ssyt_col_ge hTssyt hlam (Fin.last n) j
        ext
        have hlt := (T (Fin.last n) j).isLt
        simp only [Fin.val_last] at hge ⊢
        omega
      · intro k
        funext j
        simp only [extT, Fin.lastCases_castSucc]
        by_cases hj : j.val < mu k
        · simp only [hj, ↓reduceDIte, T']
          rfl
        · simp only [hj, ↓reduceDIte]
          have hnot : ¬ ((T k.castSucc j).val < n) := by
            rw [hdrop_iff T hTssyt k j, hTdrop]
            exact hj
          ext
          have hlt := (T k.castSucc j).isLt
          simp only [Fin.val_last]
          omega
  · intro T' _
    rw [Fin.prod_univ_castSucc]
    simp only [extT, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hrow : ∀ k : Fin n,
        ∏ j : Fin (lam k.castSucc),
          (X (if h : j.val < mu k then (T' k ⟨j.val, h⟩).castSucc else Fin.last n) :
            MvPolynomial (Fin (n + 1)) ℤ) =
        (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℤ) ^ (lam k.castSucc - mu k) *
          ∏ j : Fin (mu k), X (Fin.castSucc (T' k j)) := by
      intro k
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin (lam k.castSucc) => j.val < mu k)]
      have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (lam k.castSucc) => j.val < mu k),
          (X (if h : j.val < mu k then (T' k ⟨j.val, h⟩).castSucc else Fin.last n) :
            MvPolynomial (Fin (n + 1)) ℤ) =
          ∏ j : Fin (mu k), X (Fin.castSucc (T' k j)) := by
        symm
        refine Finset.prod_nbij (fun j : Fin (mu k) =>
            (⟨j.val, lt_of_lt_of_le j.isLt (hmu_bounds k).2⟩ : Fin (lam k.castSucc)))
          ?_ ?_ ?_ ?_
        · intro j _; simp [j.isLt]
        · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro j _; simp [j.isLt]
      have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin (lam k.castSucc) => ¬ j.val < mu k),
          (X (if h : j.val < mu k then (T' k ⟨j.val, h⟩).castSucc else Fin.last n) :
            MvPolynomial (Fin (n + 1)) ℤ) =
          (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℤ) ^ (lam k.castSucc - mu k) := by
        have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin (lam k.castSucc) => ¬ j.val < mu k),
            (X (if h : j.val < mu k then (T' k ⟨j.val, h⟩).castSucc else Fin.last n) :
              MvPolynomial (Fin (n + 1)) ℤ) = X (Fin.last n) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [hj]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
        congr 1
        have hle := (hmu_bounds k).2
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin (lam k.castSucc) => j.val < mu k))
            (Finset.univ.filter (fun j : Fin (lam k.castSucc) => ¬ j.val < mu k)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion :
            (Finset.univ.filter (fun j : Fin (lam k.castSucc) => j.val < mu k)) ∪
            (Finset.univ.filter (fun j : Fin (lam k.castSucc) => ¬ j.val < mu k)) =
            Finset.univ := by
          ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (iff_true _).mpr (em _)
        have hadd : (Finset.univ.filter (fun j : Fin (lam k.castSucc) => j.val < mu k)).card +
            (Finset.univ.filter (fun j : Fin (lam k.castSucc) => ¬ j.val < mu k)).card =
            lam k.castSucc := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have hlt_card : (Finset.univ.filter (fun j : Fin (lam k.castSucc) => j.val < mu k)).card =
            mu k := by
          have himg : Finset.univ.filter (fun j : Fin (lam k.castSucc) => j.val < mu k) =
              (Finset.univ : Finset (Fin (mu k))).image
                (fun j => ⟨j.val, lt_of_lt_of_le j.isLt hle⟩) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
            · rintro ⟨a, rfl⟩; exact a.isLt
          rw [himg, Finset.card_image_of_injective]
          · simp
          · intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
        omega
      rw [h1, h2, mul_comm]
    simp_rw [hrow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp only [map_prod, rename_X, pow_add]
    ring

private lemma vdm_succ (n : ℕ) :
    vdm (n + 1) =
      (∏ i : Fin n, ((X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) - X (Fin.last n))) *
        MvPolynomial.rename Fin.castSucc (vdm n) := by
  have h := det_alt_step (n := n)
    (fun i : Fin (n + 1) => (X i : MvPolynomial (Fin (n + 1)) ℤ))
    (fun j : Fin (n + 1) => n - j.val)
    (fun j => by simp only [Fin.val_succ, Fin.val_castSucc]; have := j.isLt; omega)
  have hv1 : vdm (n + 1) =
      Matrix.det (Matrix.of fun i j : Fin (n + 1) =>
        (X i : MvPolynomial (Fin (n + 1)) ℤ) ^ (n - j.val)) := by
    rfl
  rw [hv1, h]
  have hico : ∀ j : Fin n, Finset.Ico (n - j.succ.val) (n - j.castSucc.val) = {n - 1 - j.val} := by
    intro j
    ext m
    simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.val_succ, Fin.val_castSucc]
    have := j.isLt
    omega
  simp_rw [hico]
  have hpi : Fintype.piFinset (fun j : Fin n => ({n - 1 - j.val} : Finset ℕ)) =
      {fun j : Fin n => n - 1 - j.val} := by
    ext m
    simp only [Fintype.mem_piFinset, Finset.mem_singleton, funext_iff]
  rw [hpi, Finset.sum_singleton]
  have hzero : ∀ j : Fin n, n - j.castSucc.val - 1 - (n - 1 - j.val) = 0 := by
    intro j; simp only [Fin.val_castSucc]; omega
  simp_rw [hzero]
  simp only [Fin.val_last, Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one, one_mul]
  congr 1
  unfold vdm
  rw [← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [rename_X]

private lemma weyl_schur_identity :
    ∀ (n : ℕ) (lam : Fin n → ℕ), Antitone lam →
      schurPoly lam * vdm n = altPoly lam := by
  intro n
  induction n with
  | zero =>
    intro lam _
    have hss : ssytSet lam = Finset.univ := by
      ext T
      simp only [ssytSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    simp [schurPoly, hss, vdm, altPoly]
  | succ n ih =>
    intro lam hlam
    rw [schur_branching lam hlam, vdm_succ n, Finset.sum_mul]
    have hterm :
        ∀ mu ∈ Fintype.piFinset (fun i : Fin n => Finset.Icc (lam i.succ) (lam i.castSucc)),
          (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℤ) ^
            (lam (Fin.last n) + ∑ i : Fin n, (lam i.castSucc - mu i)) *
            MvPolynomial.rename Fin.castSucc (schurPoly mu) *
            ((∏ i : Fin n, (X i.castSucc - X (Fin.last n))) *
              MvPolynomial.rename Fin.castSucc (vdm n)) =
          (∏ i : Fin n, (X i.castSucc - X (Fin.last n))) *
            (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℤ) ^ lam (Fin.last n) *
            ((∏ j : Fin n, (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℤ) ^ (lam j.castSucc - mu j)) *
              Matrix.det (Matrix.of fun i j : Fin n =>
                (X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) ^ (mu j + (n - 1 - j.val)))) := by
      intro mu hmu
      have hanti : Antitone mu := by
        intro i₁ i₂ hle
        simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hmu
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact le_rfl
        · exact le_trans (hmu i₂).2 (le_trans (hlam hlt) (hmu i₁).1)
      have hih := congrArg (MvPolynomial.rename (R := ℤ) Fin.castSucc) (ih mu hanti)
      rw [map_mul] at hih
      have halt : MvPolynomial.rename (R := ℤ) Fin.castSucc (altPoly mu) =
          Matrix.det (Matrix.of fun i j : Fin n =>
            (X i.castSucc : MvPolynomial (Fin (n + 1)) ℤ) ^ (mu j + (n - 1 - j.val))) := by
        unfold altPoly
        rw [← AlgHom.coe_toRingHom, RingHom.map_det]
        congr 1
        ext i j
        simp [rename_X]
      rw [halt] at hih
      rw [← hih, pow_add, ← Finset.prod_pow_eq_pow_sum]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hstep := det_alt_step (n := n)
      (fun i : Fin (n + 1) => (X i : MvPolynomial (Fin (n + 1)) ℤ))
      (fun j : Fin (n + 1) => lam j + (n - j.val))
      (fun j => by
        have h1 : lam j.succ ≤ lam j.castSucc := hlam (Fin.castSucc_le_succ j)
        simp only [Fin.val_succ, Fin.val_castSucc]
        have := j.isLt
        omega)
    have halt_eq : altPoly lam =
        Matrix.det (Matrix.of fun i j : Fin (n + 1) =>
          (X i : MvPolynomial (Fin (n + 1)) ℤ) ^ (lam j + (n - j.val))) := rfl
    rw [halt_eq, hstep]
    simp only [Fin.val_last, Nat.sub_self, add_zero]
    congr 1
    -- Bijection between mu ∈ Icc (lam j.succ) (lam j.castSucc) and m ∈ Ico (a j.succ) (a j.castSucc)
    refine Finset.sum_nbij (fun mu j => mu j + (n - 1 - j.val)) ?_ ?_ ?_ ?_
    · intro mu hmu
      simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_Ico] at hmu ⊢
      intro j
      have := (hmu j)
      have hj := j.isLt
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    · intro mu₁ _ mu₂ _ h
      funext j
      have hj := congrFun h j
      dsimp only at hj
      omega
    · intro m hm
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Ico] at hm
      refine ⟨fun j => m j - (n - 1 - j.val), ?_, ?_⟩
      · simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
        intro j
        have := hm j
        have hj := j.isLt
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        omega
      · funext j
        have := hm j
        have hj := j.isLt
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        dsimp only
        omega
    · intro mu hmu
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      have hj := j.isLt
      simp only [Fin.val_castSucc]
      omega

private lemma vdm_eq_prod :
    ∀ {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R),
      Matrix.det (Matrix.of fun i j : Fin n => x i ^ (n - 1 - j.val)) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  intro n
  induction n with
  | zero =>
    intro R _ x
    simp
  | succ n ih =>
    intro R _ x
    have h := det_alt_step (n := n) x (fun j : Fin (n + 1) => n - j.val)
      (fun j => by simp only [Fin.val_succ, Fin.val_castSucc]; have := j.isLt; omega)
    have h0 : Matrix.det (Matrix.of fun i j : Fin (n + 1) => x i ^ (n + 1 - 1 - j.val)) =
        Matrix.det (Matrix.of fun i j : Fin (n + 1) => x i ^ (n - j.val)) := rfl
    rw [h0, h]
    have hico : ∀ j : Fin n, Finset.Ico (n - j.succ.val) (n - j.castSucc.val) = {n - 1 - j.val} := by
      intro j
      ext m
      simp only [Finset.mem_Ico, Finset.mem_singleton, Fin.val_succ, Fin.val_castSucc]
      have := j.isLt
      omega
    simp_rw [hico]
    have hpi : Fintype.piFinset (fun j : Fin n => ({n - 1 - j.val} : Finset ℕ)) =
        {fun j : Fin n => n - 1 - j.val} := by
      ext m
      simp only [Fintype.mem_piFinset, Finset.mem_singleton, funext_iff]
    rw [hpi, Finset.sum_singleton]
    have hzero : ∀ j : Fin n, n - j.castSucc.val - 1 - (n - 1 - j.val) = 0 := by
      intro j; simp only [Fin.val_castSucc]; omega
    simp_rw [hzero]
    simp only [Fin.val_last, Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one, one_mul]
    rw [ih (fun i : Fin n => x i.castSucc), ← Finset.prod_mul_distrib, Fin.prod_univ_castSucc]
    have hlast_empty : Finset.Ioi (Fin.last n) = ∅ := by ext j; simp [Fin.le_last]
    rw [hlast_empty, Finset.prod_empty, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmem : Fin.last n ∈ Finset.Ioi i.castSucc := by simp [Fin.castSucc_lt_last]
    rw [← Finset.mul_prod_erase _ _ hmem]
    congr 1
    refine Finset.prod_nbij Fin.castSucc ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ioi, Finset.mem_erase] at hj ⊢
      exact ⟨Fin.castSucc_ne_last j, Fin.castSucc_lt_castSucc_iff.mpr hj⟩
    · intro a _ b _ heq; exact Fin.castSucc_injective n heq
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Ioi] at hj
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj.1
      exact ⟨j', Finset.mem_coe.mpr (Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp hj.2)), rfl⟩
    · intro j _; rfl

private lemma vdm_ne_zero (n : ℕ) : vdm n ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (fun i : Fin n => (i.val : ℤ))) h
  rw [map_zero] at hev
  unfold vdm at hev
  rw [RingHom.map_det] at hev
  have hm : (MvPolynomial.eval fun i : Fin n => (i.val : ℤ)).mapMatrix
      (Matrix.of fun i j : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ (n - 1 - j.val)) =
      Matrix.of fun i j : Fin n => (i.val : ℤ) ^ (n - 1 - j.val) := by
    ext i j; simp
  rw [hm, vdm_eq_prod] at hev
  have hne : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((i.val : ℤ) - (j.val : ℤ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    simp only [Finset.mem_Ioi] at hj
    have : i.val < j.val := hj
    omega
  exact hne hev

private lemma staircase_schur_poly (n : ℕ) :
    schurPoly (fun i : Fin n => n - i.val) =
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin n) ℤ) + X j) := by
  have hanti : Antitone (fun i : Fin n => n - i.val) := by
    intro i₁ i₂ hle; exact Nat.sub_le_sub_left hle n
  have hweyl := weyl_schur_identity n (fun i : Fin n => n - i.val) hanti
  have halt : altPoly (fun i : Fin n => n - i.val) =
      (∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin n) ℤ) + X j)) * vdm n := by
    unfold altPoly
    have hfac : (Matrix.of fun i j : Fin n =>
        (X i : MvPolynomial (Fin n) ℤ) ^ (n - j.val + (n - 1 - j.val))) =
        Matrix.diagonal (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ)) *
          Matrix.of (fun i j : Fin n => ((X i : MvPolynomial (Fin n) ℤ) ^ 2) ^ (n - 1 - j.val)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_mul]
      rw [← pow_mul, ← pow_succ', show n - j.val + (n - 1 - j.val) = 2 * (n - 1 - j.val) + 1 by
        have := j.isLt; omega]
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal, vdm_eq_prod]
    have hdiff : ∀ (i j : Fin n),
        (X i : MvPolynomial (Fin n) ℤ) ^ 2 - (X j : MvPolynomial (Fin n) ℤ) ^ 2 =
          (X i + X j) * (X i - X j) := fun i j => by ring
    simp_rw [hdiff, Finset.prod_mul_distrib]
    unfold vdm
    rw [vdm_eq_prod]
    ring
  rw [halt] at hweyl
  exact mul_right_cancel₀ (vdm_ne_zero n) hweyl

private lemma meeussen_ssyt_count (n : ℕ) :
    (staircaseSSYT n).card = 2 ^ (n * (n - 1) / 2) := by
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : ℤ))) (staircase_schur_poly n)
  have hlhs : MvPolynomial.eval (fun _ : Fin n => (1 : ℤ))
      (schurPoly (fun i : Fin n => n - i.val)) = ((staircaseSSYT n).card : ℤ) := by
    have hset : ssytSet (fun i : Fin n => n - i.val) = staircaseSSYT n := rfl
    simp [schurPoly, hset]
  have hrhs : MvPolynomial.eval (fun _ : Fin n => (1 : ℤ))
      ((∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin n) ℤ) + X j)) =
      (2 : ℤ) ^ (n * (n - 1) / 2) := by
    simp only [map_mul, map_prod, map_add, eval_X, Finset.prod_const_one, one_mul,
      show (1 : ℤ) + 1 = 2 by norm_num, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum : ∑ i : Fin n, (Finset.Ioi i).card = ∑ i ∈ Finset.range n, (n - 1 - i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.card_Ioi]
    rw [hsum]
    clear hsum hlhs hev
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_sub_cancel]
      have hcongr : ∀ i ∈ Finset.range k, k - (i + 1) = k - 1 - i := fun i _ => by omega
      rw [Finset.sum_congr rfl hcongr, ih]
      cases k with
      | zero => simp
      | succ m =>
        have hev1 : ∃ t, (m + 1) * m = 2 * t := by
          rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(2 * t + 1) * t, by ring⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
        have hev2 : ∃ t, (m + 2) * (m + 1) = 2 * t := by
          rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
        obtain ⟨a, ha⟩ := hev1
        obtain ⟨b, hb⟩ := hev2
        rw [show (m + 1) * (m + 1 - 1) = 2 * a by rw [Nat.add_sub_cancel]; exact ha,
          show (m + 1 + 1) * (m + 1) = 2 * b by rw [show m + 1 + 1 = m + 2 by omega]; exact hb]
        have hrel : 2 * a + 2 * (m + 1) = 2 * b := by nlinarith
        omega
  rw [hlhs, hrhs] at hev
  exact_mod_cast hev

/-! ### Part 3: Vandermonde evaluation of `a n`, closed forms, Schur link, and Bala's recurrences -/

private lemma a_eq_vdm_prod (n : ℕ) :
    (a n : ℚ) = ∏ k ∈ Finset.range n, (((2 * k + 1).factorial : ℚ) / (k.factorial : ℚ)) := by
  have ha_rat : (a n : ℚ) =
      Matrix.det (Matrix.of fun i j : Fin n => ((((i.val + 1) ^ 2).choose (j.val + 1) : ℕ) : ℚ)) := by
    unfold a
    have h := RingHom.map_det (Int.castRingHom ℚ)
      (Matrix.of fun i j : Fin n => (((i.val + 1) ^ 2).choose (j.val + 1) : ℤ))
    rw [eq_intCast] at h
    rw [h]
    congr 1
  rw [ha_rat]
  -- Write choose(m, j+1) = m * (∏_{r < j} (m - (r+1))) / (j+1)!
  let p : ℕ → Polynomial ℚ := fun j => ∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C ((r + 1 : ℕ) : ℚ))
  have hp_monic : ∀ j, (p j).Monic := fun j =>
    Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C _
  have hp_deg : ∀ j, (p j).natDegree = j := by
    intro j
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  have hchoose_eval : ∀ (m j : ℕ),
      ((m.choose (j + 1) : ℕ) : ℚ) =
        (m : ℚ) * (p j).eval (m : ℚ) * (((j + 1).factorial : ℚ)⁻¹) := by
    intro m j
    have h1 := Nat.descFactorial_eq_factorial_mul_choose m (j + 1)
    have h1q : ((m.descFactorial (j + 1) : ℕ) : ℚ) =
        ((j + 1).factorial : ℚ) * ((m.choose (j + 1) : ℕ) : ℚ) := by exact_mod_cast h1
    have hdesc : ((m.descFactorial (j + 1) : ℕ) : ℚ) = (m : ℚ) * (p j).eval (m : ℚ) := by
      have hgen : ∀ k : ℕ, ((m.descFactorial k : ℕ) : ℚ) =
          ∏ r ∈ Finset.range k, ((m : ℚ) - (r : ℚ)) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
          by_cases hmk : k ≤ m
          · rw [Nat.cast_sub hmk]; ring
          · have h0 : ∃ r ∈ Finset.range k, (m : ℚ) - (r : ℚ) = 0 :=
              ⟨m, Finset.mem_range.mpr (by omega), sub_self _⟩
            obtain ⟨r, hr, hrz⟩ := h0
            rw [Finset.prod_eq_zero hr hrz, show m - k = 0 by omega]
            simp
      rw [hgen (j + 1), Finset.prod_range_succ']
      simp [p, Polynomial.eval_prod]
      ring
    have hfj : ((j + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [hdesc] at h1q
    field_simp
    linarith
  set D_L : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun i : Fin n => ((i.val + 1 : ℚ) ^ 2))
  set D_R : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun j : Fin n => (((j.val + 1).factorial : ℚ)⁻¹))
  set V : Matrix (Fin n) (Fin n) ℚ := Matrix.vandermonde (fun i : Fin n => ((i.val + 1 : ℚ) ^ 2))
  set U : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of fun k j => if k.val ≤ j.val then (p j.val).coeff k.val else 0
  have hfac : (Matrix.of fun i j : Fin n => ((((i.val + 1) ^ 2).choose (j.val + 1) : ℕ) : ℚ)) =
      D_L * (V * U) * D_R := by
    ext i j
    simp only [Matrix.of_apply]
    rw [show (D_L * (V * U) * D_R) i j =
        ((i.val + 1 : ℚ) ^ 2) * ((V * U) i j) * (((j.val + 1).factorial : ℚ)⁻¹) by
      simp only [D_L, D_R, Matrix.mul_diagonal, Matrix.diagonal_mul]]
    simp only [Matrix.mul_apply, V, U, Matrix.vandermonde, Matrix.of_apply]
    rw [hchoose_eval ((i.val + 1) ^ 2) j.val]
    push_cast
    congr 1
    congr 1
    rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (hp_deg j.val) (Nat.lt_succ_self _))]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ((i.val + 1 : ℚ) ^ 2) ^ k * (if k ≤ j.val then (p j.val).coeff k else 0)) n]
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    have hfil : (Finset.range n).filter (fun k => k ≤ j.val) = Finset.range (j.val + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      have := j.isLt
      omega
    rw [hfil]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp only [U, Matrix.of_apply, le_refl, ↓reduceIte]
      have h1 : ∀ j : Fin n, (p j.val).coeff j.val = 1 := by
        intro j
        have := hp_monic j.val
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg j.val] at this
        exact this
      simp [h1]
    · intro i j hij
      simp only [U, Matrix.of_apply]
      have hnot : ¬ (i.val ≤ j.val) := not_le.mpr hij
      simp [hnot]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, hU_det, mul_one, Matrix.det_vandermonde]
  -- Now prove equality of the explicit rational product by induction on n
  clear hfac hU_det U V D_L D_R hchoose_eval hp_deg hp_monic p ha_rat
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hsplit : ∀ i : Fin n,
        ∏ j ∈ Finset.Ioi i.castSucc, (((j.val + 1 : ℚ) ^ 2) - ((i.castSucc.val + 1 : ℚ) ^ 2)) =
          ((((n + 1 : ℚ) ^ 2) - ((i.val + 1 : ℚ) ^ 2)) *
            ∏ j ∈ Finset.Ioi i, (((j.val + 1 : ℚ) ^ 2) - ((i.val + 1 : ℚ) ^ 2))) := by
      intro i
      have hmem : Fin.last n ∈ Finset.Ioi i.castSucc := by
        simp [Fin.castSucc_lt_last]
      rw [← Finset.mul_prod_erase _ _ hmem]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      symm
      refine Finset.prod_nbij Fin.castSucc ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ioi, Finset.mem_erase] at hj ⊢
        exact ⟨Fin.castSucc_ne_last j, Fin.castSucc_lt_castSucc_iff.mpr hj⟩
      · intro a _ b _ h; exact Fin.castSucc_injective n h
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Ioi] at hj
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj.1
        exact ⟨j', Finset.mem_coe.mpr (Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp hj.2)), rfl⟩
      · intro j _; rfl
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib]
    have hlast_empty : Finset.Ioi (Fin.last n) = ∅ := by
      ext j; simp [Fin.le_last]
    rw [hlast_empty, Finset.prod_empty, mul_one]
    have hdiff_prod :
        ∏ i : Fin n, (((n + 1 : ℚ) ^ 2) - ((i.val + 1 : ℚ) ^ 2)) =
          (n.factorial : ℚ) * (((2 * n + 1).factorial : ℚ) / ((n + 1).factorial : ℚ)) := by
      have hfac2 : ∀ i : Fin n,
          ((n + 1 : ℚ) ^ 2) - ((i.val + 1 : ℚ) ^ 2) =
            ((n - i.val : ℕ) : ℚ) * (((n + 2 + i.val : ℕ) : ℚ)) := by
        intro i
        have hi : i.val ≤ n := le_of_lt i.isLt
        rw [Nat.cast_sub hi]
        push_cast
        ring
      simp_rw [hfac2]
      rw [Finset.prod_mul_distrib]
      have hp1 : ∏ i : Fin n, ((n - i.val : ℕ) : ℚ) = (n.factorial : ℚ) := by
        have hnat : ∏ i : Fin n, (n - i.val) = n.factorial := by
          rw [Fin.prod_univ_eq_prod_range (fun i => n - i) n]
          clear hlast_empty hfac2 hsplit ih
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_range_succ', Nat.sub_zero, Nat.factorial_succ]
            have hcongr : ∀ x ∈ Finset.range m, m + 1 - (x + 1) = m - x := fun x _ => by omega
            rw [Finset.prod_congr rfl hcongr, ih, mul_comm]
        exact_mod_cast hnat
      have hp2 : (∏ i : Fin n, ((n + 2 + i.val : ℕ) : ℚ)) * ((n + 1).factorial : ℚ) =
          ((2 * n + 1).factorial : ℚ) := by
        have hnat : (∏ i : Fin n, (n + 2 + i.val)) * (n + 1).factorial = (2 * n + 1).factorial := by
          rw [Fin.prod_univ_eq_prod_range (fun i => n + 2 + i) n]
          have hgen : ∀ a b : ℕ, (∏ i ∈ Finset.range b, (a + 1 + i)) * a.factorial =
              (a + b).factorial := by
            intro a b
            induction b with
            | zero => simp
            | succ b ih =>
              rw [Finset.prod_range_succ, show a + (b + 1) = (a + b) + 1 by omega,
                Nat.factorial_succ, ← ih]
              ring
          simpa [show n + 1 + 1 = n + 2 by omega, show n + 1 + n = 2 * n + 1 by omega] using
            hgen (n + 1) n
        exact_mod_cast hnat
      have hfn1 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
      rw [hp1, ← hp2]
      field_simp
    rw [hdiff_prod]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.factorial_succ]
    push_cast
    have hfn : (n.factorial : ℚ) ≠ 0 := by positivity
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp

private lemma a_closed_prod2 (n : ℕ) :
    (a n : ℚ) = ∏ k ∈ Finset.range (n + 1), (((n + k).factorial : ℚ) / ((2 * k).factorial : ℚ)) := by
  rw [a_eq_vdm_prod]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    conv_rhs => rw [Finset.prod_range_succ]
    have hstep :
        ∏ k ∈ Finset.range (n + 1), (((n + 1 + k).factorial : ℚ) / ((2 * k).factorial : ℚ)) =
          (∏ k ∈ Finset.range (n + 1), (((n + k).factorial : ℚ) / ((2 * k).factorial : ℚ))) *
            ∏ k ∈ Finset.range (n + 1), ((n + 1 + k : ℕ) : ℚ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [show n + 1 + k = (n + k) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    rw [hstep]
    have hprod_rf : (∏ k ∈ Finset.range (n + 1), ((n + 1 + k : ℕ) : ℚ)) * (n.factorial : ℚ) =
        ((2 * n + 1).factorial : ℚ) := by
      have hnat : (∏ k ∈ Finset.range (n + 1), (n + 1 + k)) * n.factorial = (2 * n + 1).factorial := by
        have hgen : ∀ a b : ℕ, (∏ k ∈ Finset.range b, (a + 1 + k)) * a.factorial =
            (a + b).factorial := by
          intro a b
          induction b with
          | zero => simp
          | succ b ih =>
            rw [Finset.prod_range_succ, show a + (b + 1) = (a + b) + 1 by omega,
              Nat.factorial_succ, ← ih]
            ring
        simpa [show n + (n + 1) = 2 * n + 1 by omega] using hgen n (n + 1)
      exact_mod_cast hnat
    have hfn : (n.factorial : ℚ) ≠ 0 := by positivity
    have hf2 : ((2 * (n + 1)).factorial : ℚ) ≠ 0 := by positivity
    rw [show n + 1 + (n + 1) = 2 * (n + 1) by omega, div_self hf2, mul_one]
    field_simp
    rw [← hprod_rf]
    ring

private lemma schur_eval_eq_a (n : ℕ) :
    (∑ T ∈ staircaseSSYT n,
      ∏ i : Fin n, ∏ j : Fin (n - i.val), ((T i j).val + 1 : ℤ)) = a n := by
  have hev := congrArg (MvPolynomial.eval (fun i : Fin n => ((i.val + 1 : ℕ) : ℤ)))
    (staircase_schur_poly n)
  have hlhs : MvPolynomial.eval (fun i : Fin n => ((i.val + 1 : ℕ) : ℤ))
      (schurPoly (fun i : Fin n => n - i.val)) =
      ∑ T ∈ staircaseSSYT n, ∏ i : Fin n, ∏ j : Fin (n - i.val), ((T i j).val + 1 : ℤ) := by
    have hset : ssytSet (fun i : Fin n => n - i.val) = staircaseSSYT n := rfl
    simp [schurPoly, hset]
  rw [hlhs] at hev
  rw [hev]
  suffices hq : ((MvPolynomial.eval (fun i : Fin n => ((i.val + 1 : ℕ) : ℤ))
      ((∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin n) ℤ) + X j)) : ℤ) : ℚ) =
      (a n : ℚ) by
    exact_mod_cast hq
  rw [a_eq_vdm_prod]
  simp only [map_mul, map_prod, map_add, eval_X, Int.cast_mul, Int.cast_prod, Int.cast_add,
    Int.cast_natCast]
  clear hev hlhs
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hsplit : ∀ i : Fin n,
        ∏ j ∈ Finset.Ioi i.castSucc, (((i.castSucc.val + 1 : ℕ) : ℚ) + ((j.val + 1 : ℕ) : ℚ)) =
          ((((i.val + 1 : ℕ) : ℚ) + ((n + 1 : ℕ) : ℚ)) *
            ∏ j ∈ Finset.Ioi i, (((i.val + 1 : ℕ) : ℚ) + ((j.val + 1 : ℕ) : ℚ))) := by
      intro i
      have hmem : Fin.last n ∈ Finset.Ioi i.castSucc := by simp [Fin.castSucc_lt_last]
      rw [← Finset.mul_prod_erase _ _ hmem]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      symm
      refine Finset.prod_nbij Fin.castSucc ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ioi, Finset.mem_erase] at hj ⊢
        exact ⟨Fin.castSucc_ne_last j, Fin.castSucc_lt_castSucc_iff.mpr hj⟩
      · intro a _ b _ h; exact Fin.castSucc_injective n h
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_Ioi] at hj
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj.1
        exact ⟨j', Finset.mem_coe.mpr (Finset.mem_Ioi.mpr (Fin.castSucc_lt_castSucc_iff.mp hj.2)), rfl⟩
      · intro j _; rfl
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib]
    have hlast_empty : Finset.Ioi (Fin.last n) = ∅ := by ext j; simp [Fin.le_last]
    rw [hlast_empty, Finset.prod_empty, mul_one]
    have hrf : ((n + 1 : ℕ) : ℚ) * (∏ i : Fin n, (((i.val + 1 : ℕ) : ℚ) + ((n + 1 : ℕ) : ℚ))) *
        (n.factorial : ℚ) = ((2 * n + 1).factorial : ℚ) := by
      have hnat : (n + 1) * (∏ i : Fin n, ((i.val + 1) + (n + 1))) * n.factorial =
          (2 * n + 1).factorial := by
        rw [Fin.prod_univ_eq_prod_range (fun i => (i + 1) + (n + 1)) n]
        have hgen : ∀ a b : ℕ, (∏ i ∈ Finset.range b, (a + 1 + i)) * a.factorial =
            (a + b).factorial := by
          intro a b
          induction b with
          | zero => simp
          | succ b ih =>
            rw [Finset.prod_range_succ, show a + (b + 1) = (a + b) + 1 by omega,
              Nat.factorial_succ, ← ih]
            ring
        have hcongr : ∀ i ∈ Finset.range n, (i + 1) + (n + 1) = (n + 1) + 1 + i := fun i _ => by omega
        rw [Finset.prod_congr rfl hcongr]
        have h2 := hgen (n + 1) n
        rw [Nat.factorial_succ, show n + 1 + n = 2 * n + 1 by omega] at h2
        linarith
      exact_mod_cast hnat
    have hfn : (n.factorial : ℚ) ≠ 0 := by positivity
    simp only [Fin.val_castSucc, Fin.val_last]
    field_simp
    rw [← hrf]

private lemma a_step (n : ℕ) :
    (a (n + 1) : ℚ) = (a n : ℚ) * (((2 * n + 1).factorial : ℚ) / (n.factorial : ℚ)) := by
  rw [a_eq_vdm_prod (n + 1), a_eq_vdm_prod n, Finset.prod_range_succ]

private lemma a_rec1 (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) * a (n - 1) = (4 * (n : ℤ) + 2) * a n ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  suffices hq : ((a (m + 2) * a m : ℤ) : ℚ) = (((4 * ((m + 1 : ℕ) : ℤ) + 2) * a (m + 1) ^ 2 : ℤ) : ℚ) by
    exact_mod_cast hq
  push_cast
  rw [a_step (m + 1), a_step m]
  have h1 : (2 * (m + 1) + 1).factorial = (2 * m + 3) * (2 * m + 2) * (2 * m + 1).factorial := by
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
    ring
  rw [h1, Nat.factorial_succ m]
  push_cast
  have hfm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma a_rec2 (n : ℕ) (hn : 1 ≤ n) :
    a n ^ 3 * a (n + 2) + a (n - 1) * a (n + 1) ^ 3 =
      (8 * (n : ℤ) + 8) * (a n * a (n + 1)) ^ 2 := by
  have h1 := a_rec1 n hn
  have h2 := a_rec1 (n + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h2
  push_cast at h2
  linear_combination a n ^ 2 * h2 + a (n + 1) ^ 2 * h1

end A086205C2

theorem OMA.solution : type_of% @OMA.S_oeis_a086205_c2.main :=
  ⟨A086205C2.parent_bala_det, A086205C2.meeussen_ssyt_count, A086205C2.a_eq_vdm_prod,
   A086205C2.a_closed_prod2, A086205C2.schur_eval_eq_a, A086205C2.a_rec1, A086205C2.a_rec2⟩
