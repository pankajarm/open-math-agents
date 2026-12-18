import OMAStatements.S_mo_227129

open OMA.S_mo_227129

private lemma exists_right_inv_of_surj_res {A : Type} [CommRing A] [IsLocalRing A] :
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) A),
      (∀ x : Fin m → IsLocalRing.ResidueField A,
        ∃ y : Fin n → IsLocalRing.ResidueField A,
          Matrix.mulVec (M.map (IsLocalRing.residue A)) y = x) →
      ∃ Z : Matrix (Fin n) (Fin m) A, M * Z = 1 := by
  intro m
  induction m with
  | zero =>
    intro n M _
    refine ⟨0, ?_⟩
    ext i _
    exact Fin.elim0 i
  | succ m ih =>
    intro n M hsurj
    -- Find a unit entry in row 0
    have hunit0 : ∃ j : Fin n, IsUnit (M 0 j) := by
      obtain ⟨y, hy⟩ := hsurj (fun i => if i = 0 then 1 else 0)
      have h0 := congrFun hy 0
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ↓reduceIte] at h0
      by_contra hall
      push Not at hall
      have hzero : ∀ j : Fin n, IsLocalRing.residue A (M 0 j) = 0 := fun j =>
        Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr (hall j))
      have hsum : ∑ j : Fin n, IsLocalRing.residue A (M 0 j) * y j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hzero j, zero_mul]
      rw [hsum] at h0
      exact zero_ne_one h0
    obtain ⟨j₀, hj₀⟩ := hunit0
    obtain ⟨u, hu⟩ := hj₀
    -- Eliminate row 0 using column j₀: define M' : Fin m × Fin n → A
    let c : Fin m → A := fun i => M i.succ j₀ * u.inv
    let M' : Matrix (Fin m) (Fin n) A := fun i j => M i.succ j - c i * M 0 j
    have hsurj' : ∀ x : Fin m → IsLocalRing.ResidueField A,
        ∃ y : Fin n → IsLocalRing.ResidueField A,
          Matrix.mulVec (M'.map (IsLocalRing.residue A)) y = x := by
      intro x
      obtain ⟨y, hy⟩ := hsurj (Fin.cons 0 x)
      refine ⟨y, ?_⟩
      ext i
      have h0 := congrFun hy 0
      have hi := congrFun hy i.succ
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.cons_zero, Fin.cons_succ] at h0 hi ⊢
      simp only [M', map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        mul_assoc, h0, mul_zero, sub_zero]
      exact hi
    obtain ⟨Z', hZ'⟩ := ih n M' hsurj'
    -- Now build Z : Matrix (Fin n) (Fin (m + 1)) A
    -- First, col 0 of Z is e_{j₀} * u⁻¹ (so M * col0 = (1, c))
    -- Wait: M * Z' has row 0 = v (some row vector), and rows 1..m = M' * Z' + c * v = I_m + c * v!
    -- So set Z_tail := Z' - col0 * (row 0 of M * Z'), then:
    --   row 0 of M * Z_tail = v - 1 * v = 0
    --   rows 1..m of M * Z_tail = (I_m + c * v) - c * v = I_m!
    -- And set Z_col0 := col0 - Z_tail * c, then:
    --   row 0 of M * Z_col0 = 1 - 0 = 1
    --   rows 1..m of M * Z_col0 = c - I_m * c = 0!
    let col0 : Fin n → A := fun j => if j = j₀ then u.inv else 0
    let v : Fin m → A := fun k => ∑ j : Fin n, M 0 j * Z' j k
    let Ztail : Matrix (Fin n) (Fin m) A := fun j k => Z' j k - col0 j * v k
    let Zcol0 : Fin n → A := fun j => col0 j - ∑ k : Fin m, Ztail j k * c k
    let Z : Matrix (Fin n) (Fin (m + 1)) A := fun j => Fin.cons (Zcol0 j) (Ztail j)
    have hMcol0_0 : ∑ j : Fin n, M 0 j * col0 j = 1 := by
      simp only [col0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        ← hu, u.val_inv]
    have hMcol0_succ : ∀ i : Fin m, ∑ j : Fin n, M i.succ j * col0 j = c i := by
      intro i
      simp only [col0, c, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hMZtail_0 : ∀ k : Fin m, ∑ j : Fin n, M 0 j * Ztail j k = 0 := by
      intro k
      simp only [Ztail, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul,
        hMcol0_0, one_mul, v, sub_self]
    have hMZtail_succ : ∀ i k : Fin m, ∑ j : Fin n, M i.succ j * Ztail j k = (1 : Matrix (Fin m) (Fin m) A) i k := by
      intro i k
      have h' := congrFun (congrFun hZ' i) k
      rw [Matrix.mul_apply] at h'
      simp only [M', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h'
      simp only [Ztail, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul,
        hMcol0_succ i]
      exact h'
    refine ⟨Z, ?_⟩
    ext i k
    simp only [Matrix.mul_apply]
    refine Fin.cases ?_ ?_ k
    · simp only [Z, Fin.cons_zero, Zcol0, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul]
      refine Fin.cases ?_ ?_ i
      · simp only [hMcol0_0, hMZtail_0, zero_mul, Finset.sum_const_zero, sub_zero,
          Matrix.one_apply_eq]
      · intro i'
        simp only [hMcol0_succ i', hMZtail_succ i', Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self,
          Matrix.one_apply_ne (Fin.succ_ne_zero i')]
    · intro k'
      simp only [Z, Fin.cons_succ]
      refine Fin.cases ?_ ?_ i
      · rw [hMZtail_0 k', Matrix.one_apply_ne (Fin.succ_ne_zero k').symm]
      · intro i'
        rw [hMZtail_succ i' k']
        simp [Matrix.one_apply]

private lemma local_contracting_homotopy {A : Type} [CommRing A] [IsLocalRing A] :
    ∀ (r₁ r₀ r₂ : ℕ) (D₀ : Matrix (Fin r₁) (Fin r₀) A) (D₁ : Matrix (Fin r₂) (Fin r₁) A),
      D₁ * D₀ = 0 →
      MiddleExact (D₀.map (IsLocalRing.residue A)) (D₁.map (IsLocalRing.residue A)) →
      ∃ (Z : Matrix (Fin r₀) (Fin r₁) A) (S : Matrix (Fin r₁) (Fin r₂) A),
        D₀ * Z + S * D₁ = 1 := by
  intro r₁
  induction r₁ with
  | zero =>
    intro r₀ r₂ D₀ D₁ _ _
    refine ⟨0, 0, ?_⟩
    ext i _
    exact Fin.elim0 i
  | succ r₁ ih =>
    intro r₀ r₂ D₀ D₁ hcomp hexact
    by_cases hunit : ∃ (i₀ : Fin r₂) (j₀ : Fin (r₁ + 1)), IsUnit (D₁ i₀ j₀)
    · obtain ⟨i₀, j₀, u, hu⟩ := hunit
      -- Remove index j₀ from Fin (r₁ + 1) via j₀.succAbove : Fin r₁ → Fin (r₁ + 1)
      let D₀' : Matrix (Fin r₁) (Fin r₀) A := fun j k => D₀ (j₀.succAbove j) k
      let D₁' : Matrix (Fin r₂) (Fin r₁) A := fun i j =>
        D₁ i (j₀.succAbove j) - D₁ i j₀ * u.inv * D₁ i₀ (j₀.succAbove j)
      have hcomp' : D₁' * D₀' = 0 := by
        ext i k
        rw [Matrix.mul_apply]
        simp only [Matrix.zero_apply, D₁', D₀', sub_mul, Finset.sum_sub_distrib,
          mul_assoc, ← Finset.mul_sum]
        have h1 := congrFun (congrFun hcomp i) k
        have h2 := congrFun (congrFun hcomp i₀) k
        simp only [Matrix.mul_apply, Matrix.zero_apply] at h1 h2
        rw [Fin.sum_univ_succAbove _ j₀] at h1 h2
        have hsum1 : ∑ j : Fin r₁, D₁ i (j₀.succAbove j) * D₀ (j₀.succAbove j) k =
            -(D₁ i j₀ * D₀ j₀ k) := eq_neg_of_add_eq_zero_right h1
        have hsum2 : ∑ j : Fin r₁, D₁ i₀ (j₀.succAbove j) * D₀ (j₀.succAbove j) k =
            -(D₁ i₀ j₀ * D₀ j₀ k) := eq_neg_of_add_eq_zero_right h2
        rw [hsum1, hsum2, ← hu]
        simp [mul_assoc]
      have hexact' : MiddleExact (D₀'.map (IsLocalRing.residue A)) (D₁'.map (IsLocalRing.residue A)) := by
        intro x' hx'
        let res := IsLocalRing.residue A
        -- Extend x' to x : Fin (r₁ + 1) → k by setting x j₀ so that (D₁_k *ᵥ x) i₀ = 0
        let x0 : IsLocalRing.ResidueField A :=
          -(res u.inv * ∑ j : Fin r₁, res (D₁ i₀ (j₀.succAbove j)) * x' j)
        let x : Fin (r₁ + 1) → IsLocalRing.ResidueField A := j₀.insertNth x0 x'
        have hx : Matrix.mulVec (D₁.map res) x = 0 := by
          ext i
          have hxi := congrFun hx' i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hxi
          simp only [D₁', map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
            ← Finset.mul_sum] at hxi
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
          rw [Fin.sum_univ_succAbove _ j₀]
          simp only [x, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, x0]
          rw [mul_neg, ← mul_assoc, ← sub_eq_neg_add, mul_assoc]
          exact hxi
        obtain ⟨y, hy⟩ := hexact x hx
        refine ⟨y, ?_⟩
        ext j
        have hyj := congrFun hy (j₀.succAbove j)
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, x,
          Fin.insertNth_apply_succAbove] at hyj ⊢
        simpa [D₀'] using hyj
      obtain ⟨Z', S', hZS'⟩ := ih r₀ r₂ D₀' D₁' hcomp' hexact'
      -- Lift Z', S' back to Fin (r₁ + 1)
      -- Let E : Matrix (Fin (r₁ + 1)) (Fin r₁) A be the inclusion j₀.succAbove
      -- Wait: D₀ * Z' has rows j₀.succAbove j equal to D₀' * Z' = 1 - S' * D₁'
      -- Define P_j₀ : row j₀ of (1 - S' * D₁') is handled by u⁻¹ * row i₀ of D₁!
      -- Specifically:
      -- Let r : Fin (r₁ + 1) → A := fun j => u.inv * D₁ i₀ j (so r j₀ = 1)
      -- Let q : Fin (r₁ + 1) → A := fun j => if j = j₀ then 1 else 0
      -- Note: (q ⊗ r) = S₀ * D₁ where S₀ j i := if j = j₀ ∧ i = i₀ then u.inv else 0!
      -- And D₁' = D₁ * (1 - q ⊗ r) restricted to j₀.succAbove!
      -- Let Z_j k := Z' j (remove j₀) - ...
      let R : Matrix (Fin r₁) (Fin (r₁ + 1)) A := fun j k =>
        if k = j₀.succAbove j then 1 else 0
      let Q : Matrix (Fin (r₁ + 1)) (Fin r₁) A := fun k j =>
        if k = j₀.succAbove j then 1 else 0
      -- Let P₀ := 1 - S₀ * D₁ where S₀ k i := if k = j₀ ∧ i = i₀ then u.inv else 0
      -- Then P₀ j₀ k = 0 for all k, and for k = j₀.succAbove j, P₀ k l = δ_{k,l}!
      -- Wait: D₀ * Z' * R has (j₀.succAbove j, l) entry = (D₀' * Z' * R) j l!
      -- Even simpler: let T : Matrix (Fin (r₁ + 1)) (Fin (r₁ + 1)) A be
      --   T = Q * (1 - S' * D₁') * R? No, let's compute directly:
      -- Set S₁ k i := if k = j₀ then (if i = i₀ then u.inv else 0) else 0
      -- Set S₂ k i := if h : k = j₀ then 0 else ... (i.e. Q * S' - Q * S' * D₁_col_j₀ * u⁻¹ * e_{i₀}^T)
      -- Wait: (S' * D₁') j l = ∑ i, S' j i * (D₁ i (j₀.succAbove l) - D₁ i j₀ * u.inv * D₁ i₀ (j₀.succAbove l))
      --   = (S'' * D₁) j (j₀.succAbove l) where S'' j i := S' j i - (∑ i', S' j i' * D₁ i' j₀ * u.inv) * (if i = i₀ then 1 else 0)!
      -- CHECK: (S'' * D₁) j j₀ = ∑ i, S' j i * D₁ i j₀ - (∑ i', S' j i' * D₁ i' j₀ * u.inv) * D₁ i₀ j₀ = 0!
      -- AND (S'' * D₁) j (j₀.succAbove l) = (S' * D₁') j l!
      -- SO (D₀' * Z' * R + S'' * D₁) = R!!
      -- NOW look at row j₀ of (D₀ * (Z' * R) + Q * S'' * D₁):
      --   Row j₀ of Q * S'' * D₁ is 0.
      --   Row j₀ of D₀ * (Z' * R) is some row vector w : Fin (r₁ + 1) → A with w j₀ = 0!
      --   And what is w (j₀.succAbove l)? Wait: D₁ i₀ * (D₀ * Z' * R) = 0 (since D₁ * D₀ = 0)!
      --   So D₁ i₀ j₀ * w l + ∑ j, D₁ i₀ (j₀.succAbove j) * (D₀' * Z' * R) j l = 0!
      --   Hence w l = - u.inv * ∑ j, D₁ i₀ (j₀.succAbove j) * (R j l - (S'' * D₁) j l)
      --            = - u.inv * (D₁ i₀ l - D₁ i₀ j₀ * δ_{l, j₀}) + (u.inv * ∑ j, D₁ i₀ (j₀.succAbove j) * S'' j) * D₁ l
      --   SO w l + (S_top * D₁) l = δ_{j₀, l}!!
      let S'' : Matrix (Fin r₁) (Fin r₂) A := fun j i =>
        S' j i - (if i = i₀ then ∑ i' : Fin r₂, S' j i' * D₁ i' j₀ * u.inv else 0)
      have hS''_j0 : ∀ j : Fin r₁, ∑ i : Fin r₂, S'' j i * D₁ i j₀ = 0 := by
        intro j
        simp only [S'', sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_mul, mul_assoc, ← hu, u.inv_val, mul_one,
          sub_self]
      have hS''_succ : ∀ j l : Fin r₁,
          ∑ i : Fin r₂, S'' j i * D₁ i (j₀.succAbove l) = (S' * D₁') j l := by
        intro j l
        rw [Matrix.mul_apply]
        simp only [S'', D₁', sub_mul, mul_sub, Finset.sum_sub_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_mul, mul_assoc]
      let Z : Matrix (Fin r₀) (Fin (r₁ + 1)) A := Z' * R
      let sTop : Fin r₂ → A := fun i =>
        (if i = i₀ then u.inv else 0) -
          u.inv * ∑ j : Fin r₁, D₁ i₀ (j₀.succAbove j) * S'' j i
      let S : Matrix (Fin (r₁ + 1)) (Fin r₂) A := fun k i =>
        if k = j₀ then sTop i else ∑ j : Fin r₁, Q k j * S'' j i
      refine ⟨Z, S, ?_⟩
      ext k l
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      simp only [Z, Q, S]
      by_cases hk : k = j₀
      · rw [hk]
        simp only [↓reduceIte, sTop, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
        -- Goal: (D₀ * (Z' * R)) j₀ l + (u.inv * D₁ i₀ l - u.inv * ∑ i, ∑ j, D₁ i₀ (j₀.succAbove j) * S'' j i * D₁ i l) = δ_{j₀, l}
        have hcomp_l : ∑ m : Fin (r₁ + 1), D₁ i₀ m * ((D₀ * (Z' * R)) m l) = 0 := by
          have : (D₁ * (D₀ * (Z' * R))) i₀ l = 0 := by
            rw [← Matrix.mul_assoc, hcomp, Matrix.zero_mul]; rfl
          simpa [Matrix.mul_apply] using this
        rw [Fin.sum_univ_succAbove _ j₀] at hcomp_l
        have hDZ_succ : ∀ j : Fin r₁, (D₀ * (Z' * R)) (j₀.succAbove j) l =
            R j l - ∑ i : Fin r₂, S'' j i * D₁ i l := by
          intro j
          by_cases hl : l = j₀
          · subst hl
            have hZR0 : ∀ x, (Z' * R) x l = 0 := fun x => by
              rw [Matrix.mul_apply]; simp [R]
            simp [Matrix.mul_apply, hZR0, R, hS''_j0 j]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
            have h1 := congrFun (congrFun hZS' j) l'
            simp only [Matrix.add_apply] at h1
            have h2 : (D₀ * (Z' * R)) (j₀.succAbove j) (j₀.succAbove l') = (D₀' * Z') j l' := by
              rw [Matrix.mul_apply, Matrix.mul_apply]
              simp only [D₀']
              refine Finset.sum_congr rfl fun a _ => ?_
              congr 1
              rw [Matrix.mul_apply]
              simp only [R]
              rw [Finset.sum_eq_single l']
              · simp
              · intro b _ hbl; simp [Fin.succAbove_right_inj.not.mpr hbl.symm]
              · intro h; exact absurd (Finset.mem_univ l') h
            rw [h2, hS''_succ j l']
            have hR : R j (j₀.succAbove l') = (1 : Matrix (Fin r₁) (Fin r₁) A) j l' := by
              simp [R, Matrix.one_apply, Fin.succAbove_right_inj, eq_comm]
            rw [hR, ← h1]
            abel
        have hDZ_j0 : D₁ i₀ j₀ * (D₀ * (Z' * R)) j₀ l =
            -(∑ j : Fin r₁, D₁ i₀ (j₀.succAbove j) * (R j l - ∑ i : Fin r₂, S'' j i * D₁ i l)) := by
          have := eq_neg_of_add_eq_zero_left hcomp_l
          rw [this]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [hDZ_succ j]
        have hval : (D₀ * (Z' * R)) j₀ l =
            -u.inv * ∑ j : Fin r₁, D₁ i₀ (j₀.succAbove j) * (R j l - ∑ i : Fin r₂, S'' j i * D₁ i l) := by
          have := congrArg (u.inv * ·) hDZ_j0
          rw [← mul_assoc, ← hu, u.inv_val, one_mul] at this
          simpa [neg_mul] using this
        have hsum_comm : ∑ i : Fin r₂, ∑ j : Fin r₁, D₁ i₀ (j₀.succAbove j) * (S'' j i * D₁ i l) =
            ∑ j : Fin r₁, D₁ i₀ (j₀.succAbove j) * ∑ i : Fin r₂, S'' j i * D₁ i l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
        have hsum_R : ∑ j : Fin r₁, D₁ i₀ (j₀.succAbove j) * R j l =
            if l = j₀ then 0 else D₁ i₀ l := by
          by_cases hl : l = j₀
          · subst hl; simp [R, Fin.succAbove_ne]
          · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
            rw [if_neg (Fin.succAbove_ne j₀ l')]
            simp only [R, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single l']
            · simp
            · intro b _ hbl; simp [Fin.succAbove_right_inj.not.mpr hbl.symm]
            · intro h; exact absurd (Finset.mem_univ l') h
        change (D₀ * (Z' * R)) j₀ l + (u.inv * D₁ i₀ l -
          u.inv * ∑ i : Fin r₂, ∑ j : Fin r₁, D₁ i₀ (j₀.succAbove j) * (S'' j i * D₁ i l)) =
          (1 : Matrix (Fin (r₁ + 1)) (Fin (r₁ + 1)) A) j₀ l
        rw [hval, hsum_comm]
        simp only [mul_sub, Finset.sum_sub_distrib, hsum_R, neg_mul]
        by_cases hl : l = j₀
        · subst hl
          simp only [↓reduceIte, Matrix.one_apply_eq, ← hu, u.inv_val, mul_zero, neg_zero,
            sub_zero, zero_add]
          abel
        · simp only [hl, ↓reduceIte, Matrix.one_apply_ne (Ne.symm hl)]
          abel
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp only [Fin.succAbove_ne j₀ j, ↓reduceIte]
        have hS_row : ∑ i : Fin r₂, (∑ j' : Fin r₁, (if j₀.succAbove j = j₀.succAbove j' then (1 : A) else 0) * S'' j' i) * D₁ i l =
            ∑ i : Fin r₂, S'' j i * D₁ i l := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hj'; simp [Fin.succAbove_right_inj.not.mpr hj'.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hS_row]
        by_cases hl : l = j₀
        · subst hl
          have hZR0 : ∀ x, (Z' * R) x l = 0 := fun x => by
            rw [Matrix.mul_apply]
            simp [R]
          simp [hZR0, hS''_j0 j, Matrix.one_apply_ne (Fin.succAbove_ne l j)]
        · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hl
          have h1 := congrFun (congrFun hZS' j) l'
          simp only [Matrix.add_apply] at h1
          have h2 : ∑ x : Fin r₀, D₀ (j₀.succAbove j) x * (Z' * R) x (j₀.succAbove l') =
              (D₀' * Z') j l' := by
            rw [Matrix.mul_apply]
            simp only [D₀']
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            rw [Matrix.mul_apply]
            simp only [R]
            rw [Finset.sum_eq_single l']
            · simp
            · intro b _ hbl; simp [Fin.succAbove_right_inj.not.mpr hbl.symm]
            · intro h; exact absurd (Finset.mem_univ l') h
          rw [h2, hS''_succ j l']
          simpa [Matrix.one_apply, Fin.succAbove_right_inj] using h1
    · push Not at hunit
      have hD1_res : D₁.map (IsLocalRing.residue A) = 0 := by
        ext i j
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr (hunit i j))
      have hsurj : ∀ x : Fin (r₁ + 1) → IsLocalRing.ResidueField A,
          ∃ y : Fin r₀ → IsLocalRing.ResidueField A,
            Matrix.mulVec (D₀.map (IsLocalRing.residue A)) y = x := by
        intro x
        exact hexact x (by rw [hD1_res, Matrix.zero_mulVec])
      obtain ⟨Z, hZ⟩ := exists_right_inv_of_surj_res (r₁ + 1) r₀ D₀ hsurj
      exact ⟨Z, 0, by simp [hZ]⟩

private lemma middleExact_of_homotopy {B : Type} [CommRing B] {r₀ r₁ r₂ : ℕ}
    (D₀ : Matrix (Fin r₁) (Fin r₀) B) (D₁ : Matrix (Fin r₂) (Fin r₁) B)
    (Z : Matrix (Fin r₀) (Fin r₁) B) (S : Matrix (Fin r₁) (Fin r₂) B)
    (h : D₀ * Z + S * D₁ = 1) :
    MiddleExact D₀ D₁ := by
  intro x hx
  refine ⟨Matrix.mulVec Z x, ?_⟩
  have h1 : Matrix.mulVec (D₀ * Z + S * D₁) x = x := by
    rw [h, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero,
    add_zero] at h1
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_227129.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ r₀ r₁ r₂ D₀ D₁ hcomp hexact
    obtain ⟨Z, S, hZS⟩ := local_contracting_homotopy r₁ r₀ r₂ D₀ D₁ hcomp hexact
    refine ⟨⟨Z, S, hZS⟩, fun B _ φ => ?_⟩
    have hZSφ : D₀.map φ * Z.map φ + S.map φ * D₁.map φ = 1 := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add (hf := φ.map_add), hZS,
        Matrix.map_one φ (map_zero φ) (map_one φ)]
    exact middleExact_of_homotopy _ _ _ _ hZSφ
  · intro R _ p _ r₀ r₁ r₂ D₀ D₁ hcomp hexact
    let A := Localization.AtPrime p
    let f : R →+* A := algebraMap R A
    have hcompA : D₁.map f * D₀.map f = 0 := by
      rw [← Matrix.map_mul, hcomp, Matrix.map_zero f (map_zero f)]
    have hexactA : MiddleExact ((D₀.map f).map (IsLocalRing.residue A))
        ((D₁.map f).map (IsLocalRing.residue A)) := by
      simpa [Matrix.map_map, primeResidue, f] using hexact
    obtain ⟨Z, S, hZS⟩ := local_contracting_homotopy r₁ r₀ r₂ (D₀.map f) (D₁.map f) hcompA hexactA
    -- Clear denominators of Z and S over Localization.AtPrime p
    have hZ_rep : ∀ (i : Fin r₀) (j : Fin r₁),
        ∃ (a : R) (s : p.primeCompl), f s.1 * Z i j = f a := by
      intro i j
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj p.primeCompl (Z i j)
      exact ⟨a, s, mul_comm (Z i j) (f s.1) ▸ h⟩
    have hS_rep : ∀ (i : Fin r₁) (j : Fin r₂),
        ∃ (a : R) (s : p.primeCompl), f s.1 * S i j = f a := by
      intro i j
      obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj p.primeCompl (S i j)
      exact ⟨a, s, mul_comm (S i j) (f s.1) ▸ h⟩
    choose aZ sZ hZeq using hZ_rep
    choose aS sS hSeq using hS_rep
    let gZ : p.primeCompl := ∏ i : Fin r₀, ∏ j : Fin r₁, sZ i j
    let gS : p.primeCompl := ∏ i : Fin r₁, ∏ j : Fin r₂, sS i j
    let g₁ : p.primeCompl := gZ * gS
    have hZ_div : ∀ (i : Fin r₀) (j : Fin r₁), ∃ b : R, f g₁.1 * Z i j = f b := by
      intro i j
      have hdvd : (sZ i j).1 ∣ g₁.1 := by
        have h1 : sZ i j ∣ gZ :=
          dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        have h2 : sZ i j ∣ g₁ := dvd_mul_of_dvd_left h1 gS
        obtain ⟨c, hc⟩ := h2
        exact ⟨c.1, congrArg Subtype.val hc⟩
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c * aZ i j, ?_⟩
      rw [hc, map_mul, mul_comm (f (sZ i j).1), mul_assoc, hZeq i j, ← map_mul]
    have hS_div : ∀ (i : Fin r₁) (j : Fin r₂), ∃ b : R, f g₁.1 * S i j = f b := by
      intro i j
      have hdvd : (sS i j).1 ∣ g₁.1 := by
        have h1 : sS i j ∣ gS :=
          dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        have h2 : sS i j ∣ g₁ := dvd_mul_of_dvd_right h1 gZ
        obtain ⟨c, hc⟩ := h2
        exact ⟨c.1, congrArg Subtype.val hc⟩
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨c * aS i j, ?_⟩
      rw [hc, map_mul, mul_comm (f (sS i j).1), mul_assoc, hSeq i j, ← map_mul]
    choose Z' hZ' using hZ_div
    choose S' hS' using hS_div
    let Z'M : Matrix (Fin r₀) (Fin r₁) R := Z'
    let S'M : Matrix (Fin r₁) (Fin r₂) R := S'
    let E : Matrix (Fin r₁) (Fin r₁) R := D₀ * Z'M + S'M * D₁ - g₁.1 • (1 : Matrix (Fin r₁) (Fin r₁) R)
    have hE_zero : ∀ i j : Fin r₁, f (E i j) = 0 := by
      intro i j
      have h1 := congrFun (congrFun hZS i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply] at h1
      have hmul := congrArg (f g₁.1 * ·) h1
      rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
      have hL : ∑ k : Fin r₀, f g₁.1 * (f (D₀ i k) * Z k j) = f ((D₀ * Z'M) i j) := by
        simp only [Matrix.mul_apply, map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_left_comm, hZ' k j]
      have hR : ∑ k : Fin r₂, f g₁.1 * (S i k * f (D₁ k j)) = f ((S'M * D₁) i j) := by
        simp only [Matrix.mul_apply, map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, hS' i k]
      rw [hL, hR] at hmul
      simp only [E, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        map_sub, map_add, map_mul]
      have h1_eq : f ((1 : Matrix (Fin r₁) (Fin r₁) R) i j) = (1 : Matrix (Fin r₁) (Fin r₁) A) i j := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij]
      rw [h1_eq, hmul, sub_self]
    have hE_kill : ∀ i j : Fin r₁, ∃ t : p.primeCompl, t.1 * E i j = 0 := fun i j =>
      (IsLocalization.map_eq_zero_iff p.primeCompl A (E i j)).mp (hE_zero i j)
    choose tE htE using hE_kill
    let g₂ : p.primeCompl := ∏ i : Fin r₁, ∏ j : Fin r₁, tE i j
    let g : p.primeCompl := g₂ * g₁
    let Z'' : Matrix (Fin r₀) (Fin r₁) R := g₂.1 • Z'M
    let S'' : Matrix (Fin r₁) (Fin r₂) R := g₂.1 • S'M
    have hhomR : D₀ * Z'' + S'' * D₁ = g.1 • (1 : Matrix (Fin r₁) (Fin r₁) R) := by
      ext i j
      have hdvd : (tE i j).1 ∣ g₂.1 := by
        have h1 : tE i j ∣ g₂ :=
          dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        obtain ⟨c, hc⟩ := h1
        exact ⟨c.1, congrArg Subtype.val hc⟩
      obtain ⟨c, hc⟩ := hdvd
      have hkill : g₂.1 * E i j = 0 := by
        rw [hc, mul_comm (tE i j).1, mul_assoc, htE i j, mul_zero]
      simp only [E, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        smul_eq_mul, mul_sub, mul_add, sub_eq_zero] at hkill
      rw [Finset.mul_sum, Finset.mul_sum] at hkill
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Z'', S'', g,
        Submonoid.coe_mul, smul_eq_mul]
      simpa [mul_left_comm, mul_assoc] using hkill
    refine ⟨g.1, g.2, ?_, ?_⟩
    · intro x hx
      refine ⟨Matrix.mulVec Z'' x, ?_⟩
      have h1 : Matrix.mulVec (D₀ * Z'' + S'' * D₁) x = g.1 • x := by
        rw [hhomR, Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx,
        Matrix.mulVec_zero, add_zero] at h1
      exact h1
    · intro B _ ψ hunit
      obtain ⟨u, hu⟩ := hunit
      refine middleExact_of_homotopy (D₀.map ψ) (D₁.map ψ) (u.inv • Z''.map ψ) (u.inv • S''.map ψ) ?_
      have h1 : D₀.map ψ * Z''.map ψ + S''.map ψ * D₁.map ψ =
          ψ g.1 • (1 : Matrix (Fin r₁) (Fin r₁) B) := by
        rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add (hf := ψ.map_add), hhomR]
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h1, smul_smul, ← hu, u.inv_val,
        one_smul]
  · let D₀ : Matrix (Fin 1) (Fin 0) ℤ := fun _ j => Fin.elim0 j
    let D₁ : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2
    refine ⟨D₀, D₁, ?_, ?_, ?_⟩
    · ext _ j; exact Fin.elim0 j
    · intro x hx
      refine ⟨Fin.elim0, ?_⟩
      ext i
      have hi := congrFun hx 0
      simp only [Matrix.mulVec, dotProduct, D₁, Fin.sum_univ_one, Pi.zero_apply] at hi
      have h0 : x 0 = 0 := by omega
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      simp [Matrix.mulVec, dotProduct, h0]
    · intro hex
      obtain ⟨y, hy⟩ := hex (fun _ => 1) (by
        ext i
        simp only [Matrix.mulVec, dotProduct, D₁, Fin.sum_univ_one, Pi.zero_apply]
        decide +revert)
      have h0 := congrFun hy 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_zero] at h0
      exact absurd h0 (by decide)
