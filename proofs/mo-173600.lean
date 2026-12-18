import OMAStatements.S_mo_173600

open OMA.S_mo_173600 Polynomial Finset

-- Helper: Gaussian elimination for homogeneous linear systems with m < n over a field
private lemma exists_nonzero_ker {k : Type} [Field k] :
    ∀ (m n : ℕ), m < n → ∀ (M : Fin m → Fin n → k),
      ∃ x : Fin n → k, x ≠ 0 ∧ ∀ i : Fin m, ∑ j : Fin n, M i j * x j = 0 := by
  intro m
  induction m with
  | zero =>
    intro n hn M
    refine ⟨fun j => if j = ⟨0, hn⟩ then 1 else 0, ?_, fun i => Fin.elim0 i⟩
    intro h
    have h0 := congrFun h ⟨0, hn⟩
    simp at h0
  | succ m ih =>
    intro n hn M
    classical
    by_cases hrow : ∃ j0 : Fin n, M 0 j0 ≠ 0
    · rcases hrow with ⟨j0, hj0⟩
      -- Remove column j0 via Fin (n - 1) ↪ Fin n
      have hn1 : 1 ≤ n := by omega
      let emb : Fin (n - 1) → Fin n := fun j =>
        if h : j.val < j0.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
      have hemb_ne : ∀ j : Fin (n - 1), emb j ≠ j0 := by
        intro j
        dsimp only [emb]
        split_ifs with h
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
      have hemb_inj : Function.Injective emb := by
        intro a b hab
        dsimp only [emb] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; exact this)
        · exfalso; have := congrArg Fin.val hab; simp at this; omega
        · exfalso; have := congrArg Fin.val hab; simp at this; omega
        · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
      have hemb_surj : ∀ j : Fin n, j ≠ j0 → ∃ j' : Fin (n - 1), emb j' = j := by
        intro j hj
        by_cases hlt : j.val < j0.val
        · refine ⟨⟨j.val, by omega⟩, ?_⟩
          simp [emb, hlt]
        · have hgt : j0.val < j.val := by
            have : j.val ≠ j0.val := fun h => hj (Fin.ext h)
            omega
          refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
          have hnot : ¬ (j.val - 1 < j0.val) := by omega
          simp only [emb, dif_neg hnot]
          exact Fin.ext (by simp; omega)
      -- Eliminated m × (n - 1) matrix
      let M' : Fin m → Fin (n - 1) → k := fun i j =>
        M i.succ (emb j) - M i.succ j0 * (M 0 j0)⁻¹ * M 0 (emb j)
      obtain ⟨y, hy_ne, hy_sol⟩ := ih (n - 1) (by omega) M'
      -- Define x : Fin n → k
      let x0 : k := -((M 0 j0)⁻¹ * ∑ j' : Fin (n - 1), M 0 (emb j') * y j')
      let x : Fin n → k := fun j =>
        if h : j = j0 then x0 else y (hemb_surj j h).choose
      have hx_emb : ∀ j' : Fin (n - 1), x (emb j') = y j' := by
        intro j'
        simp only [x, dif_neg (hemb_ne j')]
        congr 1
        exact hemb_inj (hemb_surj (emb j') (hemb_ne j')).choose_spec
      have hx_j0 : x j0 = x0 := by simp [x]
      have hsum_split : ∀ (f : Fin n → k),
          ∑ j : Fin n, f j = f j0 + ∑ j' : Fin (n - 1), f (emb j') := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        congr 1
        symm
        apply Finset.sum_bij (fun j' _ => emb j')
        · intro j' _; exact Finset.mem_erase.mpr ⟨hemb_ne j', Finset.mem_univ _⟩
        · intro a _ b _ h; exact hemb_inj h
        · intro j hj
          obtain ⟨j', rfl⟩ := hemb_surj j (Finset.mem_erase.mp hj).1
          exact ⟨j', Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      refine ⟨x, ?_, ?_⟩
      · intro hx0
        apply hy_ne
        funext j'
        have := congrFun hx0 (emb j')
        rwa [hx_emb j'] at this
      · intro i
        rw [hsum_split]
        simp_rw [hx_j0, hx_emb]
        refine Fin.cases ?_ ?_ i
        · dsimp only [x0]
          rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hj0, one_mul, neg_add_cancel]
        · intro i'
          have hsol := hy_sol i'
          dsimp only [M'] at hsol
          have h1 : M i'.succ j0 * x0 + ∑ j' : Fin (n - 1), M i'.succ (emb j') * y j' =
              ∑ j' : Fin (n - 1), (M i'.succ (emb j') - M i'.succ j0 * (M 0 j0)⁻¹ * M 0 (emb j')) * y j' := by
            dsimp only [x0]
            simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            ring
          rw [h1, hsol]
    · push_neg at hrow
      -- Row 0 is identically 0; apply IH to rows 1..m
      obtain ⟨x, hx_ne, hx_sol⟩ := ih n (by omega) (fun i j => M i.succ j)
      refine ⟨x, hx_ne, ?_⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · apply Finset.sum_eq_zero
        intro j _
        rw [hrow j, zero_mul]
      · exact hx_sol

-- Helper for Part 3: k^2 + 1 ≤ 2^k for k ≥ 5
private lemma sq_add_one_le_two_pow (k : ℕ) (hk : 5 ≤ k) : k ^ 2 + 1 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 4
    · subst hm; decide
    · have hm5 : 5 ≤ m := by omega
      have h1 := ih hm5
      have h2 : 2 * m + 1 ≤ m ^ 2 + 1 := by nlinarith
      calc (m + 1) ^ 2 + 1 = (m ^ 2 + 1) + (2 * m + 1) := by ring
        _ ≤ 2 * (m ^ 2 + 1) := by omega
        _ ≤ 2 * 2 ^ m := by omega
        _ = 2 ^ (m + 1) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_173600.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1a: Leibniz rule
    intro k _ a b
    apply Prod.ext
    · simp only [qf1Diff, qf1Mul]; ring
    · rfl
  · -- Part 1b: Exactness at deg -1
    intro k _ q hq
    simp only [qf1Diff] at hq
    have hX2 : (Polynomial.X : Polynomial k) ^ 2 ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
    exact (mul_eq_zero.mp hq).resolve_left hX2
  · -- Part 1c: Image characterization
    intro k _ p
    constructor
    · rintro ⟨q, rfl⟩
      simp only [qf1Diff, eval_mul, eval_pow, eval_X, zero_pow (by decide : 2 ≠ 0), zero_mul,
        true_and]
      rw [coeff_X_pow_mul']
      simp
    · rintro ⟨h0, h1⟩
      have hp0 : p.coeff 0 = 0 := by
        rw [eval_eq_sum, Polynomial.sum_def] at h0
        by_cases hmem0 : 0 ∈ p.support
        · rw [Finset.sum_eq_single 0] at h0
          · simpa using h0
          · intro b _ hb0; simp [zero_pow hb0]
          · intro h; exact absurd hmem0 h
        · simpa [mem_support_iff] using hmem0
      refine ⟨∑ i ∈ p.support, C (p.coeff i) * X ^ (i - 2), ?_⟩
      simp only [qf1Diff]
      ext m
      rw [Finset.mul_sum, finset_sum_coeff]
      by_cases hm0 : m = 0
      · subst hm0
        rw [hp0]
        apply Finset.sum_eq_zero
        intro i _
        rw [← mul_assoc, mul_comm (X ^ 2), mul_assoc, coeff_C_mul, coeff_X_pow_mul']
        simp
      · by_cases hm1 : m = 1
        · subst hm1
          rw [h1]
          apply Finset.sum_eq_zero
          intro i _
          rw [← mul_assoc, mul_comm (X ^ 2), mul_assoc, coeff_C_mul, coeff_X_pow_mul']
          simp
        · have hm2 : 2 ≤ m := by omega
          by_cases hmem : m ∈ p.support
          · rw [Finset.sum_eq_single m]
            · rw [← mul_assoc, mul_comm (X ^ 2), mul_assoc, coeff_C_mul, coeff_X_pow_mul',
                if_pos hm2, coeff_X_pow, if_pos rfl, mul_one]
            · intro i _ hne
              rw [← mul_assoc, mul_comm (X ^ 2), mul_assoc, coeff_C_mul, coeff_X_pow_mul',
                if_pos hm2, coeff_X_pow]
              by_cases hi2 : 2 ≤ i
              · have : m - 2 ≠ i - 2 := by omega
                simp [this]
              · have hi0 : i = 0 ∨ i = 1 := by omega
                rcases hi0 with rfl | rfl
                · simp [hp0]
                · simp [h1]
            · intro hnot; exact absurd hmem hnot
          · have hpm : p.coeff m = 0 := by simpa [mem_support_iff] using hmem
            rw [hpm]
            apply Finset.sum_eq_zero
            intro i hi
            rw [← mul_assoc, mul_comm (X ^ 2), mul_assoc, coeff_C_mul, coeff_X_pow_mul',
              if_pos hm2, coeff_X_pow]
            by_cases hi2 : 2 ≤ i
            · have hne : i ≠ m := fun h => hmem (h ▸ hi)
              have : m - 2 ≠ i - 2 := by omega
              simp [this]
            · have hi0 : i = 0 ∨ i = 1 := by omega
              rcases hi0 with rfl | rfl
              · simp [hp0]
              · simp [h1]
  · -- Part 2a: s < 3 generators cannot span k³
    intro k _ s hs a b c
    -- Apply exists_nonzero_ker with m = s, n = 3 to find nonzero normal vector (n0, n1, n2)
    let M : Fin s → Fin 3 → k := fun i j =>
      match j with
      | ⟨0, _⟩ => a i
      | ⟨1, _⟩ => b i
      | ⟨2, _⟩ => c i
    obtain ⟨nv, hnv_ne, hnv_orth⟩ := exists_nonzero_ker s 3 hs M
    have hex : ∃ j : Fin 3, nv j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hnv_ne (funext h)
    rcases hex with ⟨j, hj⟩
    -- Take t = Pi.single j 1 so ∑ nv_r * t_r = nv j ≠ 0
    refine ⟨if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0, ?_⟩
    intro lam ⟨h0, h1, h2⟩
    have hdot : nv 0 * (∑ i : Fin s, lam i * a i) + nv 1 * (∑ i : Fin s, lam i * b i) +
        nv 2 * (∑ i : Fin s, lam i * c i) = 0 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      have hi := hnv_orth i
      simp only [Fin.sum_univ_three, M] at hi
      calc nv 0 * (lam i * a i) + nv 1 * (lam i * b i) + nv 2 * (lam i * c i)
          = lam i * (a i * nv 0 + b i * nv 1 + c i * nv 2) := by ring
        _ = 0 := by rw [hi, mul_zero]
    rw [h0, h1, h2] at hdot
    fin_cases j
    · simp at hdot; exact hj hdot
    · simp at hdot; exact hj hdot
    · simp at hdot; exact hj hdot
  · -- Part 2b: s ≥ 3 ⇒ weight-3 syzygy map has nonzero kernel
    intro k _ s hs a b c
    -- Restrict to first 3 indices: 4 equations in 6 unknowns
    let i0 : Fin s := ⟨0, by omega⟩
    let i1 : Fin s := ⟨1, by omega⟩
    let i2 : Fin s := ⟨2, by omega⟩
    let M : Fin 4 → Fin 6 → k := fun row col =>
      match row, col with
      | ⟨0, _⟩, ⟨0, _⟩ => a i0
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨0, _⟩, ⟨2, _⟩ => a i1
      | ⟨0, _⟩, ⟨3, _⟩ => 0
      | ⟨0, _⟩, ⟨4, _⟩ => a i2
      | ⟨0, _⟩, ⟨5, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => b i0
      | ⟨1, _⟩, ⟨1, _⟩ => a i0
      | ⟨1, _⟩, ⟨2, _⟩ => b i1
      | ⟨1, _⟩, ⟨3, _⟩ => a i1
      | ⟨1, _⟩, ⟨4, _⟩ => b i2
      | ⟨1, _⟩, ⟨5, _⟩ => a i2
      | ⟨2, _⟩, ⟨0, _⟩ => c i0
      | ⟨2, _⟩, ⟨1, _⟩ => b i0
      | ⟨2, _⟩, ⟨2, _⟩ => c i1
      | ⟨2, _⟩, ⟨3, _⟩ => b i1
      | ⟨2, _⟩, ⟨4, _⟩ => c i2
      | ⟨2, _⟩, ⟨5, _⟩ => b i2
      | ⟨3, _⟩, ⟨0, _⟩ => 0
      | ⟨3, _⟩, ⟨1, _⟩ => c i0
      | ⟨3, _⟩, ⟨2, _⟩ => 0
      | ⟨3, _⟩, ⟨3, _⟩ => c i1
      | ⟨3, _⟩, ⟨4, _⟩ => 0
      | ⟨3, _⟩, ⟨5, _⟩ => c i2
    obtain ⟨x, hx_ne, hx_sol⟩ := exists_nonzero_ker 4 6 (by decide) M
    let α : Fin s → k × k := fun i =>
      if i.val = 0 then (x 0, x 1)
      else if i.val = 1 then (x 2, x 3)
      else if i.val = 2 then (x 4, x 5)
      else (0, 0)
    have hsum3 : ∀ (f : Fin s → k), (∀ i : Fin s, 3 ≤ i.val → f i = 0) →
        ∑ i : Fin s, f i = f i0 + f i1 + f i2 := by
      intro f hf
      classical
      have hsub : ({i0, i1, i2} : Finset (Fin s)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
        have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]
        ring
      · intro i _ hnot
        apply hf i
        by_contra hlt
        have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
        apply hnot
        rcases hcases with h | h | h
        · simp [show i = i0 from Fin.ext h]
        · simp [show i = i1 from Fin.ext h]
        · simp [show i = i2 from Fin.ext h]
    refine ⟨α, ?_, ?_⟩
    · intro hα0
      apply hx_ne
      funext j
      have h0 := congrFun hα0 i0
      have h1 := congrFun hα0 i1
      have h2 := congrFun hα0 i2
      simp only [α, i0, i1, i2, ite_true, ite_false, Nat.reduceEqDiff, Pi.zero_apply,
        Prod.mk_eq_zero] at h0 h1 h2
      fin_cases j
      · exact h0.1
      · exact h0.2
      · exact h1.1
      · exact h1.2
      · exact h2.1
      · exact h2.2
    · funext row
      fin_cases row
      · simp only [syzygyMap, Pi.zero_apply]
        rw [hsum3 _ (fun i hi => by simp [α, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega])]
        have h0 := hx_sol 0
        simp only [Fin.sum_univ_six, M, α, i0, i1, i2] at h0 ⊢
        simp only [ite_true, ite_false, zero_mul, add_zero, zero_add, Nat.reduceEqDiff] at h0 ⊢
        rw [← h0]; ring
      · simp only [syzygyMap, Pi.zero_apply]
        rw [hsum3 _ (fun i hi => by simp [α, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega])]
        have h1 := hx_sol 1
        simp only [Fin.sum_univ_six, M, α, i0, i1, i2] at h1 ⊢
        simp only [ite_true, ite_false, zero_mul, add_zero, zero_add, Nat.reduceEqDiff] at h1 ⊢
        rw [← h1]; ring
      · simp only [syzygyMap, Pi.zero_apply]
        rw [hsum3 _ (fun i hi => by simp [α, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega])]
        have h2 := hx_sol 2
        simp only [Fin.sum_univ_six, M, α, i0, i1, i2] at h2 ⊢
        simp only [ite_true, ite_false, zero_mul, add_zero, zero_add, Nat.reduceEqDiff] at h2 ⊢
        rw [← h2]; ring
      · simp only [syzygyMap, Pi.zero_apply]
        rw [hsum3 _ (fun i hi => by simp [α, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega])]
        have h3 := hx_sol 3
        simp only [Fin.sum_univ_six, M, α, i0, i1, i2] at h3 ⊢
        simp only [ite_true, ite_false, zero_mul, add_zero, zero_add, Nat.reduceEqDiff] at h3 ⊢
        rw [← h3]; ring
  · -- Part 3: Exponential Betti growth
    intro C d
    let k : ℕ := max 5 (C + d + 1)
    have hk5 : 5 ≤ k := le_max_left _ _
    have hkCd : C + d + 1 ≤ k := le_max_right _ _
    have hpow_ge : k ^ 2 + 1 ≤ 2 ^ k := sq_add_one_le_two_pow k hk5
    refine ⟨2 ^ k - 1, ?_⟩
    have hn1 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel (by omega)
    rw [hn1, ← pow_mul]
    have hC_lt : C < 2 ^ C := Nat.lt_two_pow_self
    have hexp : C + k * d ≤ 2 ^ k - 1 := by
      have : C + k * d ≤ k ^ 2 := by nlinarith
      omega
    calc C * 2 ^ (k * d) < 2 ^ C * 2 ^ (k * d) :=
          Nat.mul_lt_mul_of_pos_right hC_lt (Nat.two_pow_pos _)
      _ = 2 ^ (C + k * d) := (pow_add 2 C (k * d)).symm
      _ ≤ 2 ^ (2 ^ k - 1) := Nat.pow_le_pow_right (by decide) hexp
  · -- Part 4: Regular-pair Koszul complex exactness
    intro R _ f g hreg
    constructor
    · intro z hz
      have h2 : f * z = 0 := congrArg Prod.snd hz
      exact hreg.1 z h2
    · intro p
      constructor
      · intro hp
        have hfg : f * (-p.1) = g * p.2 := by
          have : f * p.1 + g * p.2 = 0 := hp
          calc f * (-p.1) = -(f * p.1 + g * p.2) + g * p.2 := by ring
            _ = g * p.2 := by rw [this, neg_zero, zero_add]
        obtain ⟨z, hz1, hz2⟩ := hreg.2 (-p.1) p.2 hfg
        refine ⟨z, Prod.ext ?_ hz2.symm⟩
        calc -g * z = -(g * z) := by ring
          _ = -(-p.1) := by rw [← hz1]
          _ = p.1 := neg_neg p.1
      · rintro ⟨z, rfl⟩
        simp only [koszulD1, koszulD2]
        ring
