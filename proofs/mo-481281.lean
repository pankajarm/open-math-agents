import OMAStatements.S_mo_481281

open OMA.S_mo_481281

namespace OMA.P_mo_481281

/-! ### Part 1: Divided difference operators, nil-Hecke relations, and twisted Leibniz rule -/

private lemma rename_adjTransp_monomial (i : ℕ) (m : ℕ →₀ ℕ) (c : ℤ) :
    MvPolynomial.rename (adjTransp i) (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (m (i + 1))) (i + 1) (m i)) c := by
  rw [MvPolynomial.rename_monomial]
  refine congrArg (fun x => MvPolynomial.monomial x c) ?_
  ext k
  rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply]
  change m ((adjTransp i).symm k) = _
  rw [adjTransp, Equiv.symm_swap]
  by_cases hk1 : k = i + 1
  · subst hk1
    simp [Equiv.swap_apply_right]
  · by_cases hk0 : k = i
    · subst hk0
      simp [Equiv.swap_apply_left, hk1]
    · simp [Equiv.swap_apply_of_ne_of_ne hk0 hk1, hk0, hk1]

private lemma X_mul_monomial_update (i : ℕ) (m : ℕ →₀ ℕ) (v : ℕ) :
    (MvPolynomial.X i : MvPolynomial ℕ ℤ) * MvPolynomial.monomial (Finsupp.update m i v) 1 =
      MvPolynomial.monomial (Finsupp.update m i (v + 1)) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  refine congrArg (fun x => MvPolynomial.monomial x (1 : ℤ)) ?_
  ext k
  by_cases hk : k = i
  · subst hk; simp [Nat.add_comm]
  · simp [hk]

private lemma X_mul_monomial_update2 (i : ℕ) (m : ℕ →₀ ℕ) (u v : ℕ) :
    (MvPolynomial.X i : MvPolynomial ℕ ℤ) *
        MvPolynomial.monomial (Finsupp.update (Finsupp.update m i u) (i + 1) v) 1 =
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (u + 1)) (i + 1) v) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  refine congrArg (fun x => MvPolynomial.monomial x (1 : ℤ)) ?_
  ext k
  by_cases hk1 : k = i + 1
  · subst hk1; simp
  · by_cases hk0 : k = i
    · subst hk0; simp [Nat.add_comm]
    · simp [hk0, hk1]

private lemma X_succ_mul_monomial_update2 (i : ℕ) (m : ℕ →₀ ℕ) (u v : ℕ) :
    (MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) *
        MvPolynomial.monomial (Finsupp.update (Finsupp.update m i u) (i + 1) v) 1 =
      MvPolynomial.monomial (Finsupp.update (Finsupp.update m i u) (i + 1) (v + 1)) 1 := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  refine congrArg (fun x => MvPolynomial.monomial x (1 : ℤ)) ?_
  ext k
  by_cases hk1 : k = i + 1
  · subst hk1; simp [Nat.add_comm]
  · simp [hk1]

private lemma sum_sub_telescope {G : Type*} [AddCommGroup G] (f : ℕ → G) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_sub_telescope f n]
    abel

private lemma divDiffMonomial_fund (i : ℕ) (m : ℕ →₀ ℕ) :
    (MvPolynomial.X i - MvPolynomial.X (i + 1)) * divDiffMonomial i m =
      MvPolynomial.monomial m 1 - MvPolynomial.rename (adjTransp i) (MvPolynomial.monomial m 1) := by
  rw [rename_adjTransp_monomial]
  unfold divDiffMonomial
  set a := m i
  set b := m (i + 1)
  by_cases hba : b < a
  · simp only [hba, ↓reduceIte, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.range (a - b),
        ((MvPolynomial.X i - MvPolynomial.X (i + 1)) : MvPolynomial ℕ ℤ) *
          MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a - 1 - k)) (i + 1) (b + k)) 1 =
        MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a - k)) (i + 1) (b + k)) 1 -
          MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a - (k + 1))) (i + 1) (b + (k + 1))) 1 := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [sub_mul, X_mul_monomial_update2, X_succ_mul_monomial_update2]
      have h1 : a - 1 - k + 1 = a - k := by omega
      have h2 : a - 1 - k = a - (k + 1) := by omega
      rw [h1, h2, Nat.add_assoc]
    rw [Finset.sum_congr rfl hterm]
    rw [sum_sub_telescope (fun k => MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a - k)) (i + 1) (b + k)) (1 : ℤ))]
    congr 1
    · refine congrArg (fun x => MvPolynomial.monomial x (1 : ℤ)) ?_; ext k
      by_cases hk1 : k = i + 1
      · subst hk1; simp [b]
      · by_cases hk0 : k = i
        · subst hk0; simp [a, hk1]
        · simp [hk0, hk1]
    · refine congrArg (fun x => MvPolynomial.monomial x (1 : ℤ)) ?_; ext k
      by_cases hk1 : k = i + 1
      · subst hk1; simp; omega
      · by_cases hk0 : k = i
        · subst hk0; simp [hk1]; omega
        · simp [hk0, hk1]
  · by_cases hab : a < b
    · simp only [hba, hab, ↓reduceIte, mul_neg, Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range (b - a),
          ((MvPolynomial.X i - MvPolynomial.X (i + 1)) : MvPolynomial ℕ ℤ) *
            MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + k)) (i + 1) (b - 1 - k)) 1 =
          MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + (k + 1))) (i + 1) (b - (k + 1))) 1 -
            MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + k)) (i + 1) (b - k)) 1 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [sub_mul, X_mul_monomial_update2, X_succ_mul_monomial_update2]
        have h1 : b - 1 - k = b - (k + 1) := by omega
        have h2 : b - 1 - k + 1 = b - k := by omega
        rw [h2, h1, Nat.add_assoc]
      rw [Finset.sum_congr rfl hterm]
      have htele :
          - ∑ k ∈ Finset.range (b - a),
            (MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + (k + 1))) (i + 1) (b - (k + 1))) (1 : ℤ) -
              MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + k)) (i + 1) (b - k)) 1) =
          ∑ k ∈ Finset.range (b - a),
            (MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + k)) (i + 1) (b - k)) (1 : ℤ) -
              MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + (k + 1))) (i + 1) (b - (k + 1))) 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _; abel
      rw [htele]
      rw [sum_sub_telescope (fun k => MvPolynomial.monomial (Finsupp.update (Finsupp.update m i (a + k)) (i + 1) (b - k)) (1 : ℤ))]
      congr 1
      · refine congrArg (fun x => MvPolynomial.monomial x (1 : ℤ)) ?_; ext k
        by_cases hk1 : k = i + 1
        · subst hk1; simp [b]
        · by_cases hk0 : k = i
          · subst hk0; simp [a, hk1]
          · simp [hk0, hk1]
      · refine congrArg (fun x => MvPolynomial.monomial x (1 : ℤ)) ?_; ext k
        by_cases hk1 : k = i + 1
        · subst hk1; simp; omega
        · by_cases hk0 : k = i
          · subst hk0; simp [hk1]; omega
          · simp [hk0, hk1]
    · have heq : a = b := by omega
      simp only [hba, hab, ↓reduceIte, mul_zero]
      have hm : Finsupp.update (Finsupp.update m i b) (i + 1) a = m := by
        ext k
        by_cases hk1 : k = i + 1
        · subst hk1; simp [heq, b]
        · by_cases hk0 : k = i
          · subst hk0; simp [heq, a, b, hk1]
          · simp [hk0, hk1]
      rw [hm, sub_self]

private lemma divDiff_fund (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    (MvPolynomial.X i - MvPolynomial.X (i + 1)) * divDiff i f =
      f - MvPolynomial.rename (adjTransp i) f := by
  unfold divDiff
  rw [Finset.mul_sum]
  have hterm : ∀ m ∈ f.support,
      (MvPolynomial.X i - MvPolynomial.X (i + 1)) * (MvPolynomial.C (f.coeff m) * divDiffMonomial i m) =
        MvPolynomial.monomial m (f.coeff m) - MvPolynomial.rename (adjTransp i) (MvPolynomial.monomial m (f.coeff m)) := by
    intro m _
    rw [← mul_assoc, mul_comm (MvPolynomial.X i - MvPolynomial.X (i + 1)) (MvPolynomial.C (f.coeff m)),
      mul_assoc, divDiffMonomial_fund, mul_sub]
    have h1 : MvPolynomial.C (f.coeff m) * MvPolynomial.monomial m 1 = MvPolynomial.monomial m (f.coeff m) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    have h2 : MvPolynomial.C (f.coeff m) * MvPolynomial.rename (adjTransp i) (MvPolynomial.monomial m 1) =
        MvPolynomial.rename (adjTransp i) (MvPolynomial.monomial m (f.coeff m)) := by
      rw [← h1, map_mul, MvPolynomial.rename_C]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum]
  have hf : ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) = f := by
    exact (MvPolynomial.as_sum f).symm
  rw [hf]

private lemma X_sub_X_ne_zero (i j : ℕ) (hij : i ≠ j) :
    (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial ℕ ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h
  have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun heq =>
    hij.symm ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp heq)
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero, MvPolynomial.coeff_X', MvPolynomial.coeff_X', if_pos rfl, if_neg hne] at h1
  omega

private lemma rename_adjTransp_invol (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    MvPolynomial.rename (adjTransp i) (MvPolynomial.rename (adjTransp i) f) = f := by
  rw [MvPolynomial.rename_rename]
  have h : (adjTransp i ∘ adjTransp i) = id := by
    ext k; simp [adjTransp]
  rw [h, MvPolynomial.rename_id, AlgHom.id_apply]

private lemma rename_adjTransp_X_sub (i : ℕ) :
    MvPolynomial.rename (adjTransp i) (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) =
      -(MvPolynomial.X i - MvPolynomial.X (i + 1)) := by
  simp [adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right]

private lemma rename_adjTransp_divDiff (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    MvPolynomial.rename (adjTransp i) (divDiff i f) = divDiff i f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
  have h1 := congrArg (MvPolynomial.rename (adjTransp i)) (divDiff_fund i f)
  rw [map_mul, rename_adjTransp_X_sub, map_sub, rename_adjTransp_invol, neg_mul] at h1
  have h1' : (MvPolynomial.X i - MvPolynomial.X (i + 1)) * MvPolynomial.rename (adjTransp i) (divDiff i f) =
      f - MvPolynomial.rename (adjTransp i) f := by
    have := congrArg Neg.neg h1
    simp only [neg_neg, neg_sub] at this
    exact this
  rw [h1', divDiff_fund]

private lemma divDiff_sq_zero (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    divDiff i (divDiff i f) = 0 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
  rw [divDiff_fund, rename_adjTransp_divDiff, sub_self, mul_zero]

private lemma divDiff_comm (i j : ℕ) (f : MvPolynomial ℕ ℤ) (hij : i + 2 ≤ j) :
    divDiff i (divDiff j f) = divDiff j (divDiff i f) := by
  have hi : (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) ≠ 0 :=
    X_sub_X_ne_zero i (i + 1) (by omega)
  have hj : (MvPolynomial.X j - MvPolynomial.X (j + 1) : MvPolynomial ℕ ℤ) ≠ 0 :=
    X_sub_X_ne_zero j (j + 1) (by omega)
  apply mul_left_cancel₀ hi
  apply mul_left_cancel₀ hj
  have hcomm_adj : adjTransp i ∘ adjTransp j = adjTransp j ∘ adjTransp i := by
    ext k; simp only [Function.comp_apply, adjTransp]
    by_cases h1 : k = i
    · rw [h1]; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1),
        Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1)]
    · by_cases h2 : k = i + 1
      · rw [h2]; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1),
          Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1)]
      · by_cases h3 : k = j
        · rw [h3]; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1),
            Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1)]
        · by_cases h4 : k = j + 1
          · rw [h4]; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1),
              Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1)]
          · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  have hri : MvPolynomial.rename (adjTransp j) (MvPolynomial.X i - MvPolynomial.X (i + 1) : MvPolynomial ℕ ℤ) =
      MvPolynomial.X i - MvPolynomial.X (i + 1) := by
    simp [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1),
      Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1)]
  have hrj : MvPolynomial.rename (adjTransp i) (MvPolynomial.X j - MvPolynomial.X (j + 1) : MvPolynomial ℕ ℤ) =
      MvPolynomial.X j - MvPolynomial.X (j + 1) := by
    simp [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1),
      Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1)]
  have hL : (MvPolynomial.X j - MvPolynomial.X (j + 1)) * ((MvPolynomial.X i - MvPolynomial.X (i + 1)) * divDiff i (divDiff j f)) =
      f - MvPolynomial.rename (adjTransp j) f - MvPolynomial.rename (adjTransp i) f +
        MvPolynomial.rename (adjTransp i ∘ adjTransp j) f := by
    rw [divDiff_fund, mul_sub, divDiff_fund]
    have h1 := congrArg (MvPolynomial.rename (adjTransp i)) (divDiff_fund j f)
    rw [map_mul, hrj, map_sub, MvPolynomial.rename_rename] at h1
    rw [h1]
    ring
  have hR : (MvPolynomial.X j - MvPolynomial.X (j + 1)) * ((MvPolynomial.X i - MvPolynomial.X (i + 1)) * divDiff j (divDiff i f)) =
      f - MvPolynomial.rename (adjTransp i) f - MvPolynomial.rename (adjTransp j) f +
        MvPolynomial.rename (adjTransp j ∘ adjTransp i) f := by
    rw [mul_left_comm, divDiff_fund, mul_sub, divDiff_fund]
    have h1 := congrArg (MvPolynomial.rename (adjTransp j)) (divDiff_fund i f)
    rw [map_mul, hri, map_sub, MvPolynomial.rename_rename] at h1
    rw [h1]
    ring
  rw [hL, hR, hcomm_adj]
  ring

private lemma divDiff_braid (i : ℕ) (f : MvPolynomial ℕ ℤ) :
    divDiff i (divDiff (i + 1) (divDiff i f)) =
      divDiff (i + 1) (divDiff i (divDiff (i + 1) f)) := by
  set x0 : MvPolynomial ℕ ℤ := MvPolynomial.X i
  set x1 : MvPolynomial ℕ ℤ := MvPolynomial.X (i + 1)
  set x2 : MvPolynomial ℕ ℤ := MvPolynomial.X (i + 2)
  set s0 := adjTransp i
  set s1 := adjTransp (i + 1)
  have h01 : x0 - x1 ≠ 0 := X_sub_X_ne_zero i (i + 1) (by omega)
  have h12 : x1 - x2 ≠ 0 := X_sub_X_ne_zero (i + 1) (i + 2) (by omega)
  have h02 : x0 - x2 ≠ 0 := X_sub_X_ne_zero i (i + 2) (by omega)
  apply mul_left_cancel₀ h01
  apply mul_left_cancel₀ h12
  apply mul_left_cancel₀ h02
  have hs0_x0 : MvPolynomial.rename s0 x0 = x1 := by simp [s0, x0, x1, adjTransp, Equiv.swap_apply_left]
  have hs0_x1 : MvPolynomial.rename s0 x1 = x0 := by simp [s0, x0, x1, adjTransp, Equiv.swap_apply_right]
  have hs0_x2 : MvPolynomial.rename s0 x2 = x2 := by
    simp [s0, x2, adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1)]
  have hs1_x0 : MvPolynomial.rename s1 x0 = x0 := by
    simp [s1, x0, adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2)]
  have hs1_x1 : MvPolynomial.rename s1 x1 = x2 := by simp [s1, x1, x2, adjTransp, Equiv.swap_apply_left]
  have hs1_x2 : MvPolynomial.rename s1 x2 = x1 := by simp [s1, x1, x2, adjTransp, Equiv.swap_apply_right]
  have hbraid_perm : s0 ∘ s1 ∘ s0 = s1 ∘ s0 ∘ s1 := by
    ext k; simp only [Function.comp_apply, s0, s1, adjTransp]
    by_cases h0 : k = i
    · rw [h0]
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2),
        Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1)]
    · by_cases h1 : k = i + 1
      · rw [h1]
        simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2),
          Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1)]
      · by_cases h2 : k = i + 2
        · rw [h2]
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2),
            Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1)]
        · simp [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hfund0 : ∀ g, (x0 - x1) * divDiff i g = g - MvPolynomial.rename s0 g := divDiff_fund i
  have hfund1 : ∀ g, (x1 - x2) * divDiff (i + 1) g = g - MvPolynomial.rename s1 g := divDiff_fund (i + 1)
  have hL : (x0 - x2) * ((x1 - x2) * ((x0 - x1) * divDiff i (divDiff (i + 1) (divDiff i f)))) =
      f - MvPolynomial.rename s0 f - MvPolynomial.rename s1 f +
        MvPolynomial.rename (s0 ∘ s1) f + MvPolynomial.rename (s1 ∘ s0) f -
        MvPolynomial.rename (s0 ∘ s1 ∘ s0) f := by
    rw [hfund0]
    have h1 := hfund1 (divDiff i f)
    have h2 := congrArg (MvPolynomial.rename s0) h1
    rw [map_mul, map_sub, hs0_x1, hs0_x2, map_sub, MvPolynomial.rename_rename] at h2
    have h3 := hfund0 f
    have h4 := congrArg (MvPolynomial.rename s1) h3
    rw [map_mul, map_sub, hs1_x0, hs1_x1, map_sub, MvPolynomial.rename_rename] at h4
    have h5 := congrArg (MvPolynomial.rename s0) h4
    rw [map_mul, map_sub, hs0_x0, hs0_x2, map_sub, MvPolynomial.rename_rename, MvPolynomial.rename_rename, MvPolynomial.rename_rename] at h5
    have h6 := rename_adjTransp_divDiff i f
    have h7 := congrArg (MvPolynomial.rename s0) h3
    rw [map_mul, map_sub, hs0_x0, hs0_x1, map_sub, rename_adjTransp_invol] at h7
    have hstep1 : (x0 - x2) * ((x1 - x2) * (divDiff (i + 1) (divDiff i f) - MvPolynomial.rename s0 (divDiff (i + 1) (divDiff i f)))) =
        (x0 - x2) * (divDiff i f - MvPolynomial.rename s1 (divDiff i f)) -
        (x1 - x2) * (MvPolynomial.rename s0 (divDiff i f) - MvPolynomial.rename (s0 ∘ s1) (divDiff i f)) := by
      calc
        (x0 - x2) * ((x1 - x2) * (divDiff (i + 1) (divDiff i f) - MvPolynomial.rename s0 (divDiff (i + 1) (divDiff i f))))
            = (x0 - x2) * ((x1 - x2) * divDiff (i + 1) (divDiff i f)) -
              (x1 - x2) * ((x0 - x2) * MvPolynomial.rename s0 (divDiff (i + 1) (divDiff i f))) := by ring
        _ = (x0 - x2) * (divDiff i f - MvPolynomial.rename s1 (divDiff i f)) -
            (x1 - x2) * (MvPolynomial.rename s0 (divDiff i f) - MvPolynomial.rename (s0 ∘ s1) (divDiff i f)) := by rw [h1, h2]
    rw [hstep1, h6]
    calc
      (x0 - x2) * (divDiff i f - MvPolynomial.rename s1 (divDiff i f)) -
          (x1 - x2) * (divDiff i f - MvPolynomial.rename (s0 ∘ s1) (divDiff i f))
          = ((x0 - x1) * divDiff i f) - ((x0 - x2) * MvPolynomial.rename s1 (divDiff i f)) +
            ((x1 - x2) * MvPolynomial.rename (s0 ∘ s1) (divDiff i f)) := by ring
      _ = (f - MvPolynomial.rename s0 f) - (MvPolynomial.rename s1 f - MvPolynomial.rename (s1 ∘ s0) f) +
          (MvPolynomial.rename (s0 ∘ s1) f - MvPolynomial.rename (s0 ∘ s1 ∘ s0) f) := by rw [h3, h4, h5]
      _ = _ := by ring
  have hR : (x0 - x2) * ((x1 - x2) * ((x0 - x1) * divDiff (i + 1) (divDiff i (divDiff (i + 1) f)))) =
      f - MvPolynomial.rename s0 f - MvPolynomial.rename s1 f +
        MvPolynomial.rename (s0 ∘ s1) f + MvPolynomial.rename (s1 ∘ s0) f -
        MvPolynomial.rename (s1 ∘ s0 ∘ s1) f := by
    have h1 := hfund1 (divDiff i (divDiff (i + 1) f))
    have h2 := hfund0 (divDiff (i + 1) f)
    have h3 := congrArg (MvPolynomial.rename s1) h2
    rw [map_mul, map_sub, hs1_x0, hs1_x1, map_sub, MvPolynomial.rename_rename] at h3
    have h4 := hfund1 f
    have h5 := congrArg (MvPolynomial.rename s0) h4
    rw [map_mul, map_sub, hs0_x1, hs0_x2, map_sub, MvPolynomial.rename_rename] at h5
    have h6 := congrArg (MvPolynomial.rename s1) h5
    rw [map_mul, map_sub, hs1_x0, hs1_x2, map_sub, MvPolynomial.rename_rename, MvPolynomial.rename_rename, MvPolynomial.rename_rename] at h6
    have h7 := rename_adjTransp_divDiff (i + 1) f
    have hstep1 : (x0 - x2) * ((x1 - x2) * ((x0 - x1) * divDiff (i + 1) (divDiff i (divDiff (i + 1) f)))) =
        (x0 - x2) * (divDiff (i + 1) f - MvPolynomial.rename s0 (divDiff (i + 1) f)) -
        (x0 - x1) * (MvPolynomial.rename s1 (divDiff (i + 1) f) - MvPolynomial.rename (s1 ∘ s0) (divDiff (i + 1) f)) := by
      calc
        (x0 - x2) * ((x1 - x2) * ((x0 - x1) * divDiff (i + 1) (divDiff i (divDiff (i + 1) f))))
            = (x0 - x2) * ((x0 - x1) * ((x1 - x2) * divDiff (i + 1) (divDiff i (divDiff (i + 1) f)))) := by ring
        _ = (x0 - x2) * ((x0 - x1) * (divDiff i (divDiff (i + 1) f) - MvPolynomial.rename s1 (divDiff i (divDiff (i + 1) f)))) := by rw [h1]
        _ = (x0 - x2) * ((x0 - x1) * divDiff i (divDiff (i + 1) f)) -
            (x0 - x1) * ((x0 - x2) * MvPolynomial.rename s1 (divDiff i (divDiff (i + 1) f))) := by ring
        _ = (x0 - x2) * (divDiff (i + 1) f - MvPolynomial.rename s0 (divDiff (i + 1) f)) -
            (x0 - x1) * (MvPolynomial.rename s1 (divDiff (i + 1) f) - MvPolynomial.rename (s1 ∘ s0) (divDiff (i + 1) f)) := by rw [h2, h3]
    rw [hstep1, h7]
    calc
      (x0 - x2) * (divDiff (i + 1) f - MvPolynomial.rename s0 (divDiff (i + 1) f)) -
          (x0 - x1) * (divDiff (i + 1) f - MvPolynomial.rename (s1 ∘ s0) (divDiff (i + 1) f))
          = ((x1 - x2) * divDiff (i + 1) f) - ((x0 - x2) * MvPolynomial.rename s0 (divDiff (i + 1) f)) +
            ((x0 - x1) * MvPolynomial.rename (s1 ∘ s0) (divDiff (i + 1) f)) := by ring
      _ = (f - MvPolynomial.rename s1 f) - (MvPolynomial.rename s0 f - MvPolynomial.rename (s0 ∘ s1) f) +
          (MvPolynomial.rename (s1 ∘ s0) f - MvPolynomial.rename (s1 ∘ s0 ∘ s1) f) := by rw [h4, h5, h6]
      _ = _ := by ring
  rw [hL, hR, hbraid_perm]

private lemma divDiff_mul (i : ℕ) (f g : MvPolynomial ℕ ℤ) :
    divDiff i (f * g) = divDiff i f * g + MvPolynomial.rename (adjTransp i) f * divDiff i g := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
  rw [divDiff_fund, map_mul, mul_add, ← mul_assoc, divDiff_fund,
    mul_left_comm (MvPolynomial.X i - MvPolynomial.X (i + 1)), divDiff_fund]
  ring

private lemma divDiff_add (i : ℕ) (f g : MvPolynomial ℕ ℤ) :
    divDiff i (f + g) = divDiff i f + divDiff i g := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
  rw [divDiff_fund, map_add, mul_add, divDiff_fund, divDiff_fund]
  ring

private lemma divDiff_zero (i : ℕ) : divDiff i 0 = 0 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
  rw [divDiff_fund, map_zero, sub_self, mul_zero]

private lemma divDiff_sum {α : Type*} (i : ℕ) (s : Finset α) (f : α → MvPolynomial ℕ ℤ) :
    divDiff i (∑ a ∈ s, f a) = ∑ a ∈ s, divDiff i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divDiff_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, divDiff_add, ih]

private lemma divDiff_one (i : ℕ) : divDiff i 1 = 0 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
  rw [divDiff_fund, map_one, sub_self, mul_zero]

private lemma divDiff_X_self (i : ℕ) : divDiff i (MvPolynomial.X i) = 1 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
  rw [divDiff_fund, mul_one, MvPolynomial.rename_X, adjTransp, Equiv.swap_apply_left]

private lemma divDiff_X_of_ne (i k : ℕ) (h1 : k ≠ i) (h2 : k ≠ i + 1) :
    divDiff i (MvPolynomial.X k) = 0 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
  rw [divDiff_fund, mul_zero, MvPolynomial.rename_X, adjTransp, Equiv.swap_apply_of_ne_of_ne h1 h2, sub_self]

/-! ### Part 2: Inversions, Schubert polynomial recurrence, stability, and identity normalization -/

private lemma fixesGe_mul {n : ℕ} {u v : Equiv.Perm ℕ} (hu : FixesGe n u) (hv : FixesGe n v) :
    FixesGe n (u * v) := by
  intro k hk
  simp [Equiv.Perm.mul_apply, hv k hk, hu k hk]

private lemma fixesGe_adjTransp {n i : ℕ} (hi : i + 1 < n) : FixesGe n (adjTransp i) := by
  intro k hk
  simp [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ i) (by omega : k ≠ i + 1)]

private lemma fixesGe_mono {m n : ℕ} {w : Equiv.Perm ℕ} (hmn : m ≤ n) (hw : FixesGe m w) :
    FixesGe n w := fun k hk => hw k (le_trans hmn hk)

private lemma fixesGe_lt {n : ℕ} {w : Equiv.Perm ℕ} (hw : FixesGe n w) {k : ℕ} (hk : k < n) :
    w k < n := by
  by_contra h
  push_neg at h
  have h1 : w (w k) = w k := hw (w k) h
  have h2 : w k = k := w.injective h1
  omega

private lemma invCount_succ_of_fixesGe {n : ℕ} {w : Equiv.Perm ℕ} (hw : FixesGe n w) :
    invCount (n + 1) w = invCount n w := by
  unfold invCount
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨ha, hb⟩, hab, hwb⟩
    have hbn : b < n := by
      by_contra h
      have hbe : b = n := by omega
      rw [hbe, hw n (le_refl n)] at hwb
      have : w a < n := fixesGe_lt hw (by omega)
      omega
    exact ⟨⟨by omega, hbn⟩, hab, hwb⟩
  · rintro ⟨⟨ha, hb⟩, hab, hwb⟩
    exact ⟨⟨by omega, by omega⟩, hab, hwb⟩

private lemma invCount_mul_adjTransp {n i : ℕ} {w : Equiv.Perm ℕ} (hi : i + 1 < n) :
    (w i < w (i + 1) → invCount n (w * adjTransp i) = invCount n w + 1) ∧
    (w (i + 1) < w i → invCount n (w * adjTransp i) + 1 = invCount n w) := by
  set S1 := (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ w p.2 < w p.1)
  set S2 := (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2 ∧ (w * adjTransp i) p.2 < (w * adjTransp i) p.1)
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (adjTransp i p.1, adjTransp i p.2)
  have hf_invol : ∀ p, f (f p) = p := fun ⟨a, b⟩ => by simp [f, adjTransp]
  have hbij : ∀ p ∈ S1, p ≠ (i, i + 1) → f p ∈ S2 := by
    intro ⟨a, b⟩ hp hne
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp only [f]
    have hinv : (w * adjTransp i) (adjTransp i b) < (w * adjTransp i) (adjTransp i a) := by
      simp [Equiv.Perm.mul_apply, adjTransp, hp.2.2]
    refine ⟨⟨?_, ?_⟩, ?_, hinv⟩
    · exact fixesGe_lt (fixesGe_adjTransp hi) hp.1.1
    · exact fixesGe_lt (fixesGe_adjTransp hi) hp.1.2
    · by_cases ha0 : a = i
      · rw [ha0]
        have hb1 : b ≠ i + 1 := fun h => hne (by rw [ha0, h])
        simp [adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ i) hb1]
        omega
      · by_cases ha1 : a = i + 1
        · rw [ha1]
          simp [adjTransp, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ i) (by omega : b ≠ i + 1)]
          omega
        · by_cases hb0 : b = i
          · rw [hb0]
            simp [adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha0 ha1]
            omega
          · by_cases hb1 : b = i + 1
            · rw [hb1]
              simp [adjTransp, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha0 ha1]
              omega
            · simp [adjTransp, Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_of_ne_of_ne hb0 hb1, hp.2.1]
  have hbij2 : ∀ p ∈ S2, p ≠ (i, i + 1) → f p ∈ S1 := by
    intro ⟨a, b⟩ hp hne
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp only [f]
    refine ⟨⟨fixesGe_lt (fixesGe_adjTransp hi) hp.1.1, fixesGe_lt (fixesGe_adjTransp hi) hp.1.2⟩, ?_, hp.2.2⟩
    by_cases ha0 : a = i
    · rw [ha0]
      have hb1 : b ≠ i + 1 := fun h => hne (by rw [ha0, h])
      simp [adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ i) hb1]
      omega
    · by_cases ha1 : a = i + 1
      · rw [ha1]
        simp [adjTransp, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ i) (by omega : b ≠ i + 1)]
        omega
      · by_cases hb0 : b = i
        · rw [hb0]
          simp [adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha0 ha1]
          omega
        · by_cases hb1 : b = i + 1
          · rw [hb1]
            simp [adjTransp, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha0 ha1]
            omega
          · simp [adjTransp, Equiv.swap_apply_of_ne_of_ne ha0 ha1, Equiv.swap_apply_of_ne_of_ne hb0 hb1, hp.2.1]
  have hcard_erase : (S1.erase (i, i + 1)).card = (S2.erase (i, i + 1)).card := by
    refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_erase] at hp ⊢
      refine ⟨?_, hbij p hp.2 hp.1⟩
      intro hf
      have := congrArg f hf
      rw [hf_invol] at this
      simp [f, adjTransp] at this
      have hlt := (Finset.mem_filter.mp hp.2).2.1
      rw [this] at hlt; omega
    · intro p1 _ p2 _ h
      have := congrArg f h; simpa [hf_invol] using this
    · intro q hq
      rw [Finset.mem_erase] at hq
      refine ⟨f q, Finset.mem_erase.mpr ⟨?_, hbij2 q hq.2 hq.1⟩, hf_invol q⟩
      intro hf
      have := congrArg f hf
      rw [hf_invol] at this
      simp [f, adjTransp] at this
      have hlt := (Finset.mem_filter.mp hq.2).2.1
      rw [this] at hlt; omega
  constructor
  · intro hlt
    have h1 : (i, i + 1) ∉ S1 := by simp [S1]; omega
    have h2 : (i, i + 1) ∈ S2 := by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨⟨by omega, hi⟩, by omega, hlt⟩
    change S2.card = S1.card + 1
    rw [← Finset.card_erase_add_one h2, ← hcard_erase, Finset.erase_eq_of_notMem h1]
  · intro hgt
    have h1 : (i, i + 1) ∈ S1 := by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, hi⟩, by omega, hgt⟩
    have h2 : (i, i + 1) ∉ S2 := by
      rw [Finset.mem_filter]
      simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    change S2.card + 1 = S1.card
    rw [← Finset.card_erase_add_one h1, hcard_erase, Finset.erase_eq_of_notMem h2]

private lemma card_lt_pairs (n : ℕ) :
    ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 < p.2)).card = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsplit : (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 < p.2) =
        (Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2) ∪
          (Finset.range m).image (fun a => (a, m)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        by_cases hbm : b = m
        · right; exact ⟨a, by omega, rfl, hbm.symm⟩
        · left; exact ⟨⟨by omega, by omega⟩, hab⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨x, hx, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hab⟩
        · exact ⟨⟨by omega, by omega⟩, hx⟩
    have hdisj : Disjoint ((Finset.range m ×ˢ Finset.range m).filter (fun p => p.1 < p.2))
        ((Finset.range m).image (fun a => (a, m))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨x, _, _, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    cases m with
    | zero => simp
    | succ k =>
      have h1 : (k + 1) * k / 2 + (k + 1) = (k + 2) * (k + 1) / 2 := by
        have h2 : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by ring
        rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      simpa using h1

private lemma invCount_le (n : ℕ) (w : Equiv.Perm ℕ) :
    invCount n w ≤ n * (n - 1) / 2 := by
  rw [← card_lt_pairs n]
  unfold invCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

private lemma invCount_eq_max_iff {n : ℕ} {w : Equiv.Perm ℕ} :
    invCount n w = n * (n - 1) / 2 ↔ ∀ i, i + 1 < n → w (i + 1) < w i := by
  constructor
  · intro heq i hi
    by_contra h
    have hlt : w i < w (i + 1) := lt_of_le_of_ne (Nat.le_of_not_lt h) (fun h' => by
      have := w.injective h'; omega)
    have h1 := (invCount_mul_adjTransp (w := w) hi).1 hlt
    have h2 := invCount_le n (w * adjTransp i)
    omega
  · intro hdesc
    have hall : ∀ a b, a < b → b < n → w b < w a := by
      intro a b hab hbn
      induction b with
      | zero => omega
      | succ k ih =>
        by_cases hak : a = k
        · subst hak; exact hdesc a hbn
        · exact lt_trans (hdesc k hbn) (ih (by omega) (by omega))
    rw [← card_lt_pairs n]
    unfold invCount
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨⟨ha, hb⟩, hab⟩; exact ⟨⟨ha, hb⟩, hab, hall a b hab hb⟩

private lemma schubertPolyAux_rec (n : ℕ) :
    ∀ (d : ℕ) (w : Equiv.Perm ℕ), n * (n - 1) / 2 - invCount n w = d →
      ∀ (i : ℕ), i + 1 < n → w i < w (i + 1) →
        schubertPolyAux n d w = divDiff i (schubertPolyAux n (d - 1) (w * adjTransp i)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w hd i hi hwi
    have hne0 : d ≠ 0 := by
      intro hd0
      have hmax : invCount n w = n * (n - 1) / 2 := by
        have := invCount_le n w; omega
      have := (invCount_eq_max_iff.mp hmax) i hi
      omega
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    simp only [Nat.succ_sub_one]
    have hfind : ∃ j, (List.range (n - 1)).find? (fun k => decide (w k < w (k + 1))) = some j := by
      have hmem : i ∈ List.range (n - 1) := List.mem_range.mpr (by omega)
      have hpred : decide (w i < w (i + 1)) = true := decide_eq_true hwi
      cases h : (List.range (n - 1)).find? (fun k => decide (w k < w (k + 1))) with
      | none =>
        have := List.find?_eq_none.mp h i hmem
        rw [hpred] at this; contradiction
      | some j => exact ⟨j, rfl⟩
    rcases hfind with ⟨j, hj⟩
    have hj_mem : j ∈ List.range (n - 1) := List.mem_of_find?_eq_some hj
    have hj_lt : j + 1 < n := by rw [List.mem_range] at hj_mem; omega
    have hwj : w j < w (j + 1) := of_decide_eq_true (List.find?_some (p := fun k => decide (w k < w (k + 1))) hj)
    have hstep : schubertPolyAux n (d' + 1) w = divDiff j (schubertPolyAux n d' (w * adjTransp j)) := by
      simp [schubertPolyAux, hj]
    rw [hstep]
    by_cases hij : i = j
    · subst hij; rfl
    · have hdj : n * (n - 1) / 2 - invCount n (w * adjTransp j) = d' := by
        have := (invCount_mul_adjTransp (w := w) hj_lt).1 hwj
        have := invCount_le n (w * adjTransp j)
        omega
      have hdi : n * (n - 1) / 2 - invCount n (w * adjTransp i) = d' := by
        have := (invCount_mul_adjTransp (w := w) hi).1 hwi
        have := invCount_le n (w * adjTransp i)
        omega
      by_cases hfar : i + 2 ≤ j ∨ j + 2 ≤ i
      · have hcomm_p : adjTransp j * adjTransp i = adjTransp i * adjTransp j := by
          ext k; simp only [Equiv.Perm.mul_apply, adjTransp]
          rcases hfar with hfar | hfar
          · by_cases h1 : k = i
            · rw [h1]; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1),
                Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1)]
            · by_cases h2 : k = i + 1
              · rw [h2]; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1),
                  Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1)]
              · by_cases h3 : k = j
                · rw [h3]; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1),
                    Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1)]
                · by_cases h4 : k = j + 1
                  · rw [h4]; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1),
                      Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1)]
                  · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
          · by_cases h1 : k = j
            · rw [h1]; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1),
                Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1)]
            · by_cases h2 : k = j + 1
              · rw [h2]; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1),
                  Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1)]
              · by_cases h3 : k = i
                · rw [h3]; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1),
                    Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1)]
                · by_cases h4 : k = i + 1
                  · rw [h4]; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1),
                      Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1)]
                  · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        have hwj_i : (w * adjTransp j) i < (w * adjTransp j) (i + 1) := by
          simp only [Equiv.Perm.mul_apply, adjTransp]
          rcases hfar with hfar | hfar
          · simp [Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1),
              Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1), hwi]
          · simp [Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ j) (by omega : i ≠ j + 1),
              Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ j) (by omega : i + 1 ≠ j + 1), hwi]
        have hwi_j : (w * adjTransp i) j < (w * adjTransp i) (j + 1) := by
          simp only [Equiv.Perm.mul_apply, adjTransp]
          rcases hfar with hfar | hfar
          · simp [Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1),
              Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1), hwj]
          · simp [Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ i) (by omega : j ≠ i + 1),
              Equiv.swap_apply_of_ne_of_ne (by omega : j + 1 ≠ i) (by omega : j + 1 ≠ i + 1), hwj]
        rw [ih d' (by omega) (w * adjTransp j) hdj i hi hwj_i,
            ih d' (by omega) (w * adjTransp i) hdi j hj_lt hwi_j,
            mul_assoc, hcomm_p, ← mul_assoc]
        rcases hfar with hfar | hfar
        · exact (divDiff_comm i j _ hfar).symm
        · exact divDiff_comm j i _ hfar
      · have hadj : j = i + 1 ∨ i = j + 1 := by omega
        have hbraid_p : ∀ k, adjTransp k * adjTransp (k + 1) * adjTransp k =
            adjTransp (k + 1) * adjTransp k * adjTransp (k + 1) := by
          intro k; ext x; simp only [Equiv.Perm.mul_apply, adjTransp]
          by_cases h0 : x = k
          · rw [h0]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ k + 1) (by omega : k ≠ k + 2),
              Equiv.swap_apply_of_ne_of_ne (by omega : k + 2 ≠ k) (by omega : k + 2 ≠ k + 1)]
          · by_cases h1 : x = k + 1
            · rw [h1]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ k + 1) (by omega : k ≠ k + 2),
                Equiv.swap_apply_of_ne_of_ne (by omega : k + 2 ≠ k) (by omega : k + 2 ≠ k + 1)]
            · by_cases h2 : x = k + 2
              · rw [h2]; simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ k + 1) (by omega : k ≠ k + 2),
                  Equiv.swap_apply_of_ne_of_ne (by omega : k + 2 ≠ k) (by omega : k + 2 ≠ k + 1)]
              · simp [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h1 h2]
        rcases hadj with rfl | rfl
        · -- j = i + 1, so w i < w (i + 1) < w (i + 2)
          have h1 : (w * adjTransp (i + 1)) i < (w * adjTransp (i + 1)) (i + 1) := by
            simp only [Equiv.Perm.mul_apply, adjTransp,
              Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2),
              Equiv.swap_apply_left]
            exact lt_trans hwi hwj
          have h2 : (w * adjTransp (i + 1) * adjTransp i) (i + 1) < (w * adjTransp (i + 1) * adjTransp i) (i + 2) := by
            simp only [Equiv.Perm.mul_apply, adjTransp,
              Equiv.swap_apply_right, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1),
              Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2)]
            exact hwi
          have h3 : (w * adjTransp i) (i + 1) < (w * adjTransp i) (i + 2) := by
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1)]
            exact lt_trans hwi hwj
          have h4 : (w * adjTransp i * adjTransp (i + 1)) i < (w * adjTransp i * adjTransp (i + 1)) (i + 1) := by
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ i + 2),
              Equiv.swap_apply_of_ne_of_ne (by omega : i + 2 ≠ i) (by omega : i + 2 ≠ i + 1)]
            exact hwj
          have hdji : n * (n - 1) / 2 - invCount n (w * adjTransp (i + 1) * adjTransp i) = d' - 1 := by
            have := (invCount_mul_adjTransp (w := w * adjTransp (i + 1)) hi).1 h1
            have := invCount_le n (w * adjTransp (i + 1) * adjTransp i)
            omega
          have hdij : n * (n - 1) / 2 - invCount n (w * adjTransp i * adjTransp (i + 1)) = d' - 1 := by
            have := (invCount_mul_adjTransp (w := w * adjTransp i) hj_lt).1 h3
            have := invCount_le n (w * adjTransp i * adjTransp (i + 1))
            omega
          have hd'_pos : 0 < d' := by
            have := (invCount_mul_adjTransp (w := w * adjTransp (i + 1)) hi).1 h1
            have := invCount_le n (w * adjTransp (i + 1) * adjTransp i)
            omega
          rw [ih d' (by omega) (w * adjTransp (i + 1)) hdj i hi h1,
              ih (d' - 1) (by omega) (w * adjTransp (i + 1) * adjTransp i) hdji (i + 1) hj_lt h2,
              ih d' (by omega) (w * adjTransp i) hdi (i + 1) hj_lt h3,
              ih (d' - 1) (by omega) (w * adjTransp i * adjTransp (i + 1)) hdij i hi h4]
          have hpeq : w * adjTransp (i + 1) * adjTransp i * adjTransp (i + 1) =
              w * adjTransp i * adjTransp (i + 1) * adjTransp i := by
            rw [mul_assoc w, mul_assoc w, mul_assoc w, mul_assoc w, hbraid_p i]
          rw [hpeq]
          exact (divDiff_braid i _).symm
        · -- i = j + 1, so w j < w (j + 1) < w (j + 2)
          have h1 : (w * adjTransp j) (j + 1) < (w * adjTransp j) (j + 2) := by
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (by omega : j + 2 ≠ j) (by omega : j + 2 ≠ j + 1)]
            exact lt_trans hwj hwi
          have h2 : (w * adjTransp j * adjTransp (j + 1)) j < (w * adjTransp j * adjTransp (j + 1)) (j + 1) := by
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ j + 1) (by omega : j ≠ j + 2),
              Equiv.swap_apply_of_ne_of_ne (by omega : j + 2 ≠ j) (by omega : j + 2 ≠ j + 1)]
            exact hwi
          have h3 : (w * adjTransp (j + 1)) j < (w * adjTransp (j + 1)) (j + 1) := by
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ j + 1) (by omega : j ≠ j + 2)]
            exact lt_trans hwj hwi
          have h4 : (w * adjTransp (j + 1) * adjTransp j) (j + 1) < (w * adjTransp (j + 1) * adjTransp j) (j + 2) := by
            simp only [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_right, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (by omega : j + 2 ≠ j) (by omega : j + 2 ≠ j + 1),
              Equiv.swap_apply_of_ne_of_ne (by omega : j ≠ j + 1) (by omega : j ≠ j + 2)]
            exact hwj
          have hdji : n * (n - 1) / 2 - invCount n (w * adjTransp j * adjTransp (j + 1)) = d' - 1 := by
            have := (invCount_mul_adjTransp (w := w * adjTransp j) hi).1 h1
            have := invCount_le n (w * adjTransp j * adjTransp (j + 1))
            omega
          have hdij : n * (n - 1) / 2 - invCount n (w * adjTransp (j + 1) * adjTransp j) = d' - 1 := by
            have := (invCount_mul_adjTransp (w := w * adjTransp (j + 1)) hj_lt).1 h3
            have := invCount_le n (w * adjTransp (j + 1) * adjTransp j)
            omega
          have hd'_pos : 0 < d' := by
            have := (invCount_mul_adjTransp (w := w * adjTransp j) hi).1 h1
            have := invCount_le n (w * adjTransp j * adjTransp (j + 1))
            omega
          rw [ih d' (by omega) (w * adjTransp j) hdj (j + 1) hi h1,
              ih (d' - 1) (by omega) (w * adjTransp j * adjTransp (j + 1)) hdji j hj_lt h2,
              ih d' (by omega) (w * adjTransp (j + 1)) hdi j hj_lt h3,
              ih (d' - 1) (by omega) (w * adjTransp (j + 1) * adjTransp j) hdij (j + 1) hi h4]
          have hpeq : w * adjTransp j * adjTransp (j + 1) * adjTransp j =
              w * adjTransp (j + 1) * adjTransp j * adjTransp (j + 1) := by
            rw [mul_assoc w, mul_assoc w, mul_assoc w, mul_assoc w, hbraid_p j]
          rw [hpeq]
          exact divDiff_braid j _

private lemma schubertPoly_ascent {n i : ℕ} {w : Equiv.Perm ℕ} (hi : i + 1 < n)
    (hwi : w i < w (i + 1)) :
    schubertPoly n w = divDiff i (schubertPoly n (w * adjTransp i)) := by
  unfold schubertPoly
  have h1 := schubertPolyAux_rec n (n * (n - 1) / 2 - invCount n w) w rfl i hi hwi
  have h2 := (invCount_mul_adjTransp (w := w) hi).1 hwi
  have h3 : n * (n - 1) / 2 - invCount n w - 1 = n * (n - 1) / 2 - invCount n (w * adjTransp i) := by
    omega
  rw [h3] at h1
  exact h1

private lemma divDiff_schubertPoly {n i : ℕ} {w : Equiv.Perm ℕ} (hi : i + 1 < n) :
    divDiff i (schubertPoly n w) =
      if w (i + 1) < w i then schubertPoly n (w * adjTransp i) else 0 := by
  by_cases hdesc : w (i + 1) < w i
  · simp only [hdesc, ↓reduceIte]
    have hasc : (w * adjTransp i) i < (w * adjTransp i) (i + 1) := by
      simp [Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right, hdesc]
    have h := schubertPoly_ascent (n := n) (w := w * adjTransp i) hi hasc
    have hmul : w * adjTransp i * adjTransp i = w := by
      ext k; simp [Equiv.Perm.mul_apply, adjTransp]
    rw [hmul] at h
    exact h.symm
  · simp only [hdesc, ↓reduceIte]
    have hasc : w i < w (i + 1) := lt_of_le_of_ne (Nat.le_of_not_lt hdesc) (fun h => by
      have := w.injective h; omega)
    rw [schubertPoly_ascent hi hasc, divDiff_sq_zero]

/-- Longest permutation $w_0^{(n)} \in S_n$. -/
private def w0 (n : ℕ) : Equiv.Perm ℕ :=
  { toFun := fun k => if k < n then n - 1 - k else k
    invFun := fun k => if k < n then n - 1 - k else k
    left_inv := fun k => by
      by_cases hk : k < n
      · simp [hk, show n - 1 - k < n by omega]; omega
      · simp [hk]
    right_inv := fun k => by
      by_cases hk : k < n
      · simp [hk, show n - 1 - k < n by omega]; omega
      · simp [hk] }

private lemma fixesGe_w0 (n : ℕ) : FixesGe n (w0 n) := by
  intro k hk
  change (if k < n then n - 1 - k else k) = k
  simp [show ¬ k < n by omega]

private lemma invCount_w0 (n : ℕ) : invCount n (w0 n) = n * (n - 1) / 2 := by
  rw [invCount_eq_max_iff]
  intro i hi
  change (if i + 1 < n then n - 1 - (i + 1) else i + 1) < (if i < n then n - 1 - i else i)
  simp [hi, show i < n by omega]
  omega

private lemma schubertPoly_w0 (n : ℕ) : schubertPoly n (w0 n) = topMonomial n := by
  unfold schubertPoly
  rw [invCount_w0, Nat.sub_self]
  rfl

private lemma divDiff_X_pow_step (i a : ℕ) :
    divDiff i ((MvPolynomial.X i : MvPolynomial ℕ ℤ) ^ (a + 1) * MvPolynomial.X (i + 1) ^ a) =
      MvPolynomial.X i ^ a * MvPolynomial.X (i + 1) ^ a := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
  rw [divDiff_fund, map_mul, map_pow, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X,
    adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

private lemma divDiff_symm_mul (i : ℕ) (f g : MvPolynomial ℕ ℤ)
    (hf : MvPolynomial.rename (adjTransp i) f = f) :
    divDiff i (f * g) = f * divDiff i g := by
  rw [divDiff_mul, hf]
  have h0 : divDiff i f = 0 := by
    apply mul_left_cancel₀ (X_sub_X_ne_zero i (i + 1) (by omega))
    rw [divDiff_fund, hf, sub_self, mul_zero]
  rw [h0, zero_mul, zero_add]

private lemma prod_range_symm (i : ℕ) (s : Finset ℕ) (e : ℕ → ℕ)
    (hi : i ∉ s) (hi1 : i + 1 ∉ s) :
    MvPolynomial.rename (adjTransp i) (∏ k ∈ s, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ e k) =
      ∏ k ∈ s, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ e k := by
  rw [map_prod]
  refine Finset.prod_congr rfl ?_
  intro k hk
  rw [map_pow, MvPolynomial.rename_X, adjTransp,
    Equiv.swap_apply_of_ne_of_ne (fun h : k = i => hi (h ▸ hk)) (fun h : k = i + 1 => hi1 (h ▸ hk))]

private lemma divDiff_monomial_lower (n : ℕ) (e : ℕ → ℕ) (i : ℕ) (hi : i < n)
    (hei : e i = e (i + 1) + 1) :
    divDiff i (∏ k ∈ Finset.range (n + 1), (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ e k) =
      ∏ k ∈ Finset.range (n + 1), (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ (if k = i then e (i + 1) else e k) := by
  have hi_mem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hi1_mem : i + 1 ∈ (Finset.range (n + 1)).erase i :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  set rest := ((Finset.range (n + 1)).erase i).erase (i + 1)
  have hLHS : ∏ k ∈ Finset.range (n + 1), (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ e k =
      (∏ k ∈ rest, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ e k) *
        (MvPolynomial.X i ^ (e (i + 1) + 1) * MvPolynomial.X (i + 1) ^ e (i + 1)) := by
    rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hi1_mem, hei]
    ring
  have hRHS : ∏ k ∈ Finset.range (n + 1), (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ (if k = i then e (i + 1) else e k) =
      (∏ k ∈ rest, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ e k) *
        (MvPolynomial.X i ^ e (i + 1) * MvPolynomial.X (i + 1) ^ e (i + 1)) := by
    rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hi1_mem]
    simp only [↓reduceIte, show i + 1 ≠ i by omega]
    have hrest : ∏ k ∈ rest, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ (if k = i then e (i + 1) else e k) =
        ∏ k ∈ rest, (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ e k := by
      refine Finset.prod_congr rfl ?_
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki]
    rw [hrest]; ring
  rw [hLHS, hRHS, divDiff_symm_mul, divDiff_X_pow_step]
  exact prod_range_symm i rest e (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl)
    (fun h => (Finset.mem_erase.mp h).1 rfl)

/-- Apply `s_0 * s_1 * ... * s_{m-1}` on the right to `w`. -/
private def mulAsc (w : Equiv.Perm ℕ) : ℕ → Equiv.Perm ℕ
  | 0 => w
  | m + 1 => mulAsc w m * adjTransp m

private lemma mulAsc_w0_apply (n : ℕ) :
    ∀ m ≤ n, ∀ k,
      mulAsc (w0 (n + 1)) m k =
        if k < m then n - 1 - k
        else if k = m then n
        else if k ≤ n then n - k
        else k := by
  intro m
  induction m with
  | zero =>
    intro _ k
    simp only [mulAsc, w0, Nat.not_lt_zero, ↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkn : k ≤ n
      · simp [hk0, hkn, show k < n + 1 by omega]
      · simp [hk0, hkn, show ¬ k < n + 1 by omega]
  | succ m ih =>
    intro hm k
    rw [mulAsc, Equiv.Perm.mul_apply, ih (by omega)]
    by_cases hkm : k < m
    · have h1 : adjTransp m k = k := by
        simp [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ m) (by omega : k ≠ m + 1)]
      rw [h1]
      simp [hkm, show k < m + 1 by omega]
    · by_cases hke : k = m
      · rw [hke]
        simp [adjTransp, Equiv.swap_apply_left, show ¬ m + 1 < m by omega,
          show m + 1 ≠ m by omega, show m + 1 ≤ n by omega, show m < m + 1 by omega]
        omega
      · by_cases hke1 : k = m + 1
        · rw [hke1]
          simp [adjTransp, Equiv.swap_apply_right, show ¬ m < m by omega,
            show ¬ m + 1 < m + 1 by omega]
        · have h1 : adjTransp m k = k := by
            simp [adjTransp, Equiv.swap_apply_of_ne_of_ne hke hke1]
          rw [h1]
          simp [hkm, hke, hke1, show ¬ k < m + 1 by omega]

private lemma schubertPoly_mulAsc_w0 (n : ℕ) :
    ∀ m ≤ n,
      schubertPoly (n + 1) (mulAsc (w0 (n + 1)) m) =
        ∏ k ∈ Finset.range (n + 1), (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ (if k < m then n - 1 - k else n - k) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp [mulAsc, schubertPoly_w0, topMonomial]
  | succ m ih =>
    intro hm
    have hdesc : mulAsc (w0 (n + 1)) m (m + 1) < mulAsc (w0 (n + 1)) m m := by
      rw [mulAsc_w0_apply n m (by omega), mulAsc_w0_apply n m (by omega)]
      simp [show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega, show m + 1 ≤ n by omega]
      omega
    have hstep := divDiff_schubertPoly (n := n + 1) (i := m) (w := mulAsc (w0 (n + 1)) m) (by omega)
    simp only [hdesc, ↓reduceIte] at hstep
    rw [mulAsc, ← hstep, ih (by omega)]
    rw [divDiff_monomial_lower n (fun k => if k < m then n - 1 - k else n - k) m (by omega) (by
      simp [show ¬ m < m by omega, show ¬ m + 1 < m by omega]; omega)]
    refine Finset.prod_congr rfl ?_
    intro k _
    by_cases hkm : k = m
    · rw [hkm]; simp [show ¬ m + 1 < m by omega]; congr 1; omega
    · by_cases hklt : k < m
      · simp [hkm, hklt, show k < m + 1 by omega]
      · simp [hkm, hklt, show ¬ k < m + 1 by omega]

private lemma schubertPoly_w0_stab (n : ℕ) :
    schubertPoly (n + 1) (w0 n) = schubertPoly n (w0 n) := by
  have heq : mulAsc (w0 (n + 1)) n = w0 n := by
    ext k
    rw [mulAsc_w0_apply n n (le_refl n)]
    simp only [w0]
    by_cases hkn : k < n
    · simp [hkn]
    · by_cases hke : k = n
      · subst hke; simp
      · simp [hkn, hke, show ¬ k ≤ n by omega]
  rw [schubertPoly_w0, ← heq, schubertPoly_mulAsc_w0 n n (le_refl n), topMonomial]
  rw [Finset.prod_range_succ]
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
  refine Finset.prod_congr rfl ?_
  intro k hk
  rw [Finset.mem_range] at hk
  simp [hk]

private lemma schubertPoly_stab (n : ℕ) (w : Equiv.Perm ℕ) (hw : FixesGe n w) :
    schubertPoly (n + 1) w = schubertPoly n w := by
  have haux : ∀ d w, FixesGe n w → n * (n - 1) / 2 - invCount n w = d →
      schubertPoly (n + 1) w = schubertPoly n w := by
    intro d
    induction d with
    | zero =>
      intro w hw hd
      have hmax : invCount n w = n * (n - 1) / 2 := by
        have := invCount_le n w; omega
      have hdesc := invCount_eq_max_iff.mp hmax
      have hw_eq : w = w0 n := by
        ext k
        by_cases hkn : k < n
        · -- strictly decreasing bijection on {0, ..., n - 1} must be n - 1 - k
          have h1 : ∀ a b, a < b → b < n → w b < w a := by
            intro a b hab hbn
            induction b with
            | zero => omega
            | succ m ihm =>
              by_cases ham : a = m
              · subst ham; exact hdesc a hbn
              · exact lt_trans (hdesc m hbn) (ihm (by omega) (by omega))
          have hle : ∀ j < n, w j ≤ n - 1 - j := by
            intro j
            induction j with
            | zero => intro hj; have := fixesGe_lt hw hj; omega
            | succ m ihm =>
              intro hm
              have h1' := ihm (by omega)
              have h2' := hdesc m hm
              omega
          have hge : ∀ j < n, n - 1 - j ≤ w j := by
            intro j hj
            have hdown : ∀ m, m < n → m ≤ w (n - 1 - m) := by
              intro m
              induction m with
              | zero => intro _; omega
              | succ r ihr =>
                intro hr
                have h1' := ihr (by omega)
                have h2' := hdesc (n - 1 - (r + 1)) (by omega)
                have h3' : n - 1 - (r + 1) + 1 = n - 1 - r := by omega
                rw [h3'] at h2'
                omega
            have := hdown (n - 1 - j) (by omega)
            have hjj : n - 1 - (n - 1 - j) = j := by omega
            rw [hjj] at this
            exact this
          change w k = if k < n then n - 1 - k else k
          simp only [hkn, ↓reduceIte]
          have := hle k hkn
          have := hge k hkn
          omega
        · simp [w0, hkn, hw k (by omega)]
      rw [hw_eq]
      exact schubertPoly_w0_stab n
    | succ d ih =>
      intro w hw hd
      have hnotmax : invCount n w ≠ n * (n - 1) / 2 := by omega
      have hnotdesc : ¬ ∀ i, i + 1 < n → w (i + 1) < w i := fun h => hnotmax (invCount_eq_max_iff.mpr h)
      push_neg at hnotdesc
      rcases hnotdesc with ⟨i, hi, hle⟩
      have hwi : w i < w (i + 1) := lt_of_le_of_ne hle (fun h => by have := w.injective h; omega)
      rw [schubertPoly_ascent (n := n + 1) (by omega) hwi, schubertPoly_ascent (n := n) hi hwi]
      congr 1
      apply ih (w * adjTransp i) (fixesGe_mul hw (fixesGe_adjTransp hi))
      have := (invCount_mul_adjTransp (w := w) hi).1 hwi
      have := invCount_le n (w * adjTransp i)
      omega
  exact haux (n * (n - 1) / 2 - invCount n w) w hw rfl

private lemma schubertPoly_one (n : ℕ) : schubertPoly n 1 = 1 := by
  induction n with
  | zero =>
    unfold schubertPoly schubertPolyAux topMonomial
    simp
  | succ m ih =>
    rw [schubertPoly_stab m 1 (fun k _ => rfl), ih]

/-! ### Part 3: Every Coxeter element of S_n lies in S_n with exact Coxeter length n - 1 -/

private lemma foldl_fixesGe {n : ℕ} (L : List ℕ) (hL : ∀ x ∈ L, x + 1 < n) (acc : Equiv.Perm ℕ)
    (hacc : FixesGe n acc) :
    FixesGe n (L.foldl (fun a k => a * adjTransp k) acc) := by
  induction L generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (fun y hy => hL y (List.mem_cons_of_mem x hy)) _
      (fixesGe_mul hacc (fixesGe_adjTransp (hL x List.mem_cons_self)))

private lemma foldl_mul_eq (L : List ℕ) (acc : Equiv.Perm ℕ) :
    L.foldl (fun a k => a * adjTransp k) acc = acc * L.foldl (fun a k => a * adjTransp k) 1 := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (acc * adjTransp x), ih (adjTransp x), mul_assoc]

private lemma invCount_coxeter_list :
    ∀ (n : ℕ) (L : List ℕ), L.Nodup → (∀ x, x ∈ L ↔ x < n) →
      invCount (n + 1) (L.foldl (fun a k => a * adjTransp k) 1) = n := by
  intro n
  induction n with
  | zero =>
    intro L _ hmem
    have hL : L = [] := by
      cases L with
      | nil => rfl
      | cons x xs => exfalso; exact Nat.not_lt_zero x ((hmem x).mp List.mem_cons_self)
    subst hL
    simp [invCount]
  | succ m ih =>
    intro L hnodup hmem
    have hm_mem : m ∈ L := (hmem m).mpr (Nat.lt_succ_self m)
    rcases List.append_of_mem hm_mem with ⟨L1, L2, rfl⟩
    rw [List.nodup_append] at hnodup
    rcases hnodup with ⟨hn1, hn2, hdisj⟩
    rw [List.nodup_cons] at hn2
    rcases hn2 with ⟨hm_not2, hn2⟩
    have hm_not1 : m ∉ L1 := fun h => hdisj m h m List.mem_cons_self rfl
    have h12_nodup : (L1 ++ L2).Nodup := by
      rw [List.nodup_append]
      exact ⟨hn1, hn2, fun a ha b hb => hdisj a ha b (List.mem_cons_of_mem m hb)⟩
    have h12_mem : ∀ x, x ∈ L1 ++ L2 ↔ x < m := by
      intro x
      constructor
      · intro hx
        have hlt : x < m + 1 := (hmem x).mp (by
          rw [List.mem_append] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (List.mem_cons_of_mem m hx))
        have hne : x ≠ m := by
          intro h; subst h
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact hm_not1 hx
          · exact hm_not2 hx
        omega
      · intro hx
        have h := (hmem x).mpr (by omega)
        rw [List.mem_append, List.mem_cons] at h
        rw [List.mem_append]
        rcases h with h | rfl | h
        · exact Or.inl h
        · omega
        · exact Or.inr h
    set u1 := L1.foldl (fun a k => a * adjTransp k) 1
    set u2 := L2.foldl (fun a k => a * adjTransp k) 1
    have hu1_fix : FixesGe (m + 1) u1 :=
      foldl_fixesGe L1 (fun x hx => by have := (h12_mem x).mp (List.mem_append_left L2 hx); omega) 1 (fun _ _ => rfl)
    have hu2_fix : FixesGe (m + 1) u2 :=
      foldl_fixesGe L2 (fun x hx => by have := (h12_mem x).mp (List.mem_append_right L1 hx); omega) 1 (fun _ _ => rfl)
    have hprod : (L1 ++ m :: L2).foldl (fun a k => a * adjTransp k) 1 = u1 * adjTransp m * u2 := by
      rw [List.foldl_append, List.foldl_cons, foldl_mul_eq L2]
    have hprod12 : (L1 ++ L2).foldl (fun a k => a * adjTransp k) 1 = u1 * u2 := by
      rw [List.foldl_append, foldl_mul_eq L2]
    have hih : invCount (m + 1) (u1 * u2) = m := by
      rw [← hprod12]; exact ih (L1 ++ L2) h12_nodup h12_mem
    rw [hprod]
    set c := u1 * adjTransp m * u2
    have hcases : u2 m = m ∨ u1 m = m := by
      cases m with
      | zero =>
        left
        have hL2 : L2 = [] := by
          cases L2 with
          | nil => rfl
          | cons x xs => exfalso; exact Nat.not_lt_zero x ((h12_mem x).mp (List.mem_append_right L1 List.mem_cons_self))
        simp [u2, hL2]
      | succ r =>
        by_cases hr : r ∈ L2
        · right
          have hr1 : r ∉ L1 := fun h => hdisj r h r (List.mem_cons_of_mem (r + 1) hr) rfl
          have hfix : FixesGe (r + 1) u1 :=
            foldl_fixesGe L1 (fun x hx => by
              have hxlt : x < r + 1 := (h12_mem x).mp (List.mem_append_left L2 hx)
              have hxne : x ≠ r := fun h => hr1 (h ▸ hx)
              omega) 1 (fun _ _ => rfl)
          exact hfix (r + 1) (le_refl _)
        · left
          have hfix : FixesGe (r + 1) u2 :=
            foldl_fixesGe L2 (fun x hx => by
              have hxlt : x < r + 1 := (h12_mem x).mp (List.mem_append_right L1 hx)
              have hxne : x ≠ r := fun h => hr (h ▸ hx)
              omega) 1 (fun _ _ => rfl)
          exact hfix (r + 1) (le_refl _)
    rcases hcases with hu2m | hu1m
    · -- Case 1: u2 m = m. Then c (m + 1) = u1 m = (u1 * u2) m, c m = m + 1, and c k = (u1 * u2) k for k < m.
      have hc_m : c m = m + 1 := by
        simp [c, Equiv.Perm.mul_apply, hu2m, adjTransp, Equiv.swap_apply_left, hu1_fix (m + 1) (le_refl _)]
      have hc_m1 : c (m + 1) = (u1 * u2) m := by
        simp [c, Equiv.Perm.mul_apply, hu2_fix (m + 1) (le_refl _), adjTransp, Equiv.swap_apply_right, hu2m]
      have hc_lt : ∀ k < m, c k = (u1 * u2) k := by
        intro k hk
        have hu2k_ne : u2 k ≠ m := fun h => by have := u2.injective (h.trans hu2m.symm); omega
        have hu2k_lt : u2 k < m + 1 := fixesGe_lt hu2_fix (by omega)
        simp [c, Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_of_ne_of_ne hu2k_ne (by omega : u2 k ≠ m + 1)]
      set S1 := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 < p.2 ∧ (u1 * u2) p.2 < (u1 * u2) p.1)
      set S2 := (Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter (fun p => p.1 < p.2 ∧ c p.2 < c p.1)
      have hmem_mm1 : (m, m + 1) ∈ S2 := by
        simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hc_m, hc_m1]
        have hlt : (u1 * u2) m < m + 1 := fixesGe_lt (fixesGe_mul hu1_fix hu2_fix) (by omega)
        exact ⟨⟨by omega, by omega⟩, by omega, hlt⟩
      have hcard : (S2.erase (m, m + 1)).card = S1.card := by
        refine Finset.card_bij (fun p _ => if p.2 = m + 1 then (p.1, m) else p) ?_ ?_ ?_
        · intro ⟨a, b⟩ hp
          rw [Finset.mem_erase] at hp
          simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          by_cases hbm : b = m + 1
          · subst hbm
            have ham : a < m := by
              have : a ≠ m := fun h => hp.1 (by rw [h])
              omega
            simp only [↓reduceIte]
            rw [hc_lt a ham, hc_m1] at hp
            exact ⟨⟨by omega, by omega⟩, ham, hp.2.2.2⟩
          · simp only [hbm, ↓reduceIte]
            have hbm' : b < m := by
              by_contra h
              have hbe : b = m := by omega
              rw [hbe, hc_m, hc_lt a (by omega)] at hp
              have := fixesGe_lt (fixesGe_mul hu1_fix hu2_fix) (by omega : a < m + 1)
              omega
            rw [hc_lt a (by omega), hc_lt b hbm'] at hp
            exact ⟨⟨by omega, by omega⟩, hp.2.2.1, hp.2.2.2⟩
        · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
          rw [Finset.mem_erase] at h1 h2
          simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
          by_cases hb1 : b1 = m + 1 <;> by_cases hb2 : b2 = m + 1
          · simp only [hb1, hb2, ↓reduceIte, Prod.mk.injEq] at heq
            exact Prod.ext heq.1 (hb1.trans hb2.symm)
          · simp only [hb1, hb2, ↓reduceIte, Prod.mk.injEq] at heq
            have hb2_eq : b2 = m := heq.2.symm
            rw [hb2_eq, hc_m, hc_lt a2 (by omega)] at h2
            have := fixesGe_lt (fixesGe_mul hu1_fix hu2_fix) (by omega : a2 < m + 1)
            omega
          · simp only [hb1, hb2, ↓reduceIte, Prod.mk.injEq] at heq
            have hb1_eq : b1 = m := heq.2
            rw [hb1_eq, hc_m, hc_lt a1 (by omega)] at h1
            have := fixesGe_lt (fixesGe_mul hu1_fix hu2_fix) (by omega : a1 < m + 1)
            omega
          · simp only [hb1, hb2, ↓reduceIte] at heq; exact heq
        · intro ⟨a, b⟩ hp
          simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          by_cases hbm : b = m
          · rw [hbm] at hp ⊢
            refine ⟨(a, m + 1), Finset.mem_erase.mpr ⟨by simp; omega, ?_⟩, by simp⟩
            simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hc_lt a hp.2.1, hc_m1]
            exact ⟨⟨by omega, by omega⟩, by omega, hp.2.2⟩
          · refine ⟨(a, b), Finset.mem_erase.mpr ⟨by simp; omega, ?_⟩, by simp [show b ≠ m + 1 by omega]⟩
            simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
              hc_lt a (by omega), hc_lt b (by omega)]
            exact ⟨⟨by omega, by omega⟩, hp.2.1, hp.2.2⟩
      change S2.card = m + 1
      rw [← Finset.card_erase_add_one hmem_mm1, hcard]
      exact congrArg (· + 1) hih
    · -- Case 2: u1 m = m. Let k0 = u2⁻¹ m < m + 1. Then c k0 = m + 1, c (m + 1) = m, and c k = (u1 * u2) k for k ≠ k0, k < m + 1.
      set k0 := u2.symm m
      have hk0_lt : k0 < m + 1 := by
        by_contra h
        have h1 : u2 k0 = k0 := hu2_fix k0 (by omega)
        simp [k0] at h1
        omega
      have hc_k0 : c k0 = m + 1 := by
        simp [c, k0, Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, hu1_fix (m + 1) (le_refl _)]
      have hc_m1 : c (m + 1) = m := by
        simp [c, Equiv.Perm.mul_apply, hu2_fix (m + 1) (le_refl _), adjTransp, Equiv.swap_apply_right, hu1m]
      have hc_ne : ∀ k < m + 1, k ≠ k0 → c k = (u1 * u2) k := by
        intro k hk hne
        have hu2k_ne : u2 k ≠ m := fun h => hne (by change k = u2.symm m; rw [← h, Equiv.symm_apply_apply])
        have hu2k_lt : u2 k < m + 1 := fixesGe_lt hu2_fix hk
        simp [c, Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_of_ne_of_ne hu2k_ne (by omega : u2 k ≠ m + 1)]
      have hu12_k0 : (u1 * u2) k0 = m := by simp [k0, Equiv.Perm.mul_apply, hu1m]
      have hu12_lt : ∀ k < m + 1, k ≠ k0 → (u1 * u2) k < m := by
        intro k hk hne
        have hlt := fixesGe_lt (fixesGe_mul hu1_fix hu2_fix) hk
        have hne' : (u1 * u2) k ≠ m := fun h => hne ((u1 * u2).injective (h.trans hu12_k0.symm))
        omega
      set S1 := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 < p.2 ∧ (u1 * u2) p.2 < (u1 * u2) p.1)
      set S2 := (Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter (fun p => p.1 < p.2 ∧ c p.2 < c p.1)
      have hmem_k0 : (k0, m + 1) ∈ S2 := by
        simp only [S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range, hc_k0, hc_m1]
        exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      have heq_set : S2.erase (k0, m + 1) = S1 := by
        ext ⟨a, b⟩
        rw [Finset.mem_erase]
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨hne, ⟨ha, hb⟩, hab, hcb⟩
          have hbm : b < m + 1 := by
            by_contra h
            have hbe : b = m + 1 := by omega
            subst hbe
            have hak : a ≠ k0 := fun h' => hne (by rw [h'])
            rw [hc_m1, hc_ne a (by omega) hak] at hcb
            have := hu12_lt a (by omega) hak
            omega
          refine ⟨⟨by omega, hbm⟩, hab, ?_⟩
          by_cases hak : a = k0
          · subst hak; rw [hu12_k0]; exact hu12_lt b hbm (by omega)
          · by_cases hbk : b = k0
            · subst hbk
              rw [hc_k0, hc_ne a (by omega) hak] at hcb
              have := hu12_lt a (by omega) hak
              omega
            · rw [hc_ne a (by omega) hak, hc_ne b hbm hbk] at hcb; exact hcb
        · rintro ⟨⟨ha, hb⟩, hab, hwb⟩
          refine ⟨by simp; omega, ⟨by omega, by omega⟩, hab, ?_⟩
          by_cases hak : a = k0
          · subst hak
            rw [hc_k0, hc_ne b hb (by omega)]
            have := hu12_lt b hb (by omega); omega
          · by_cases hbk : b = k0
            · subst hbk
              rw [hu12_k0] at hwb
              have := hu12_lt a ha hak; omega
            · rw [hc_ne a ha hak, hc_ne b hb hbk]; exact hwb
      change S2.card = m + 1
      rw [← Finset.card_erase_add_one hmem_k0, heq_set]
      exact congrArg (· + 1) hih

private lemma part3 (n : ℕ) (c : Equiv.Perm ℕ) (hn : 1 ≤ n) (hc : IsCoxeterElement n c) :
    FixesGe n c ∧ invCount n c = n - 1 := by
  rcases hc with ⟨σ, rfl⟩
  have hfold : (List.finRange (n - 1)).foldl (fun acc k => acc * adjTransp (σ k).val) 1 =
      ((List.finRange (n - 1)).map (fun k => (σ k).val)).foldl (fun acc k => acc * adjTransp k) 1 := by
    rw [List.foldl_map]
  rw [hfold]
  set L := (List.finRange (n - 1)).map (fun k => (σ k).val)
  have hnodup : L.Nodup := by
    apply List.Nodup.map
    · intro a b h; exact σ.injective (Fin.ext h)
    · exact List.nodup_finRange (n - 1)
  have hmem : ∀ x, x ∈ L ↔ x < n - 1 := by
    intro x
    simp only [L, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact (σ k).isLt
    · intro hx; exact ⟨σ.symm ⟨x, hx⟩, by simp⟩
  constructor
  · exact foldl_fixesGe L (fun x hx => by have := (hmem x).mp hx; omega) 1 (fun _ _ => rfl)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact invCount_coxeter_list m L hnodup hmem

/-! ### Part 4: Exact Schubert polynomials for standard descending and ascending Coxeter elements -/

private lemma foldr_eq_foldl_reverse (L : List ℕ) (acc : Equiv.Perm ℕ) :
    L.foldr (fun k a => a * adjTransp k) acc = L.reverse.foldl (fun a k => a * adjTransp k) acc := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih]

private lemma isCoxeterElement_stdCoxeterAsc (n : ℕ) : IsCoxeterElement n (stdCoxeterAsc n) := by
  refine ⟨Equiv.refl _, ?_⟩
  unfold stdCoxeterAsc
  have h1 : (List.finRange (n - 1)).foldl (fun acc k => acc * adjTransp ((Equiv.refl (Fin (n - 1))) k).val) 1 =
      ((List.finRange (n - 1)).map Fin.val).foldl (fun acc k => acc * adjTransp k) 1 := by
    rw [List.foldl_map]; rfl
  rw [h1]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

private lemma isCoxeterElement_stdCoxeterDesc (n : ℕ) : IsCoxeterElement n (stdCoxeterDesc n) := by
  refine ⟨{ toFun := fun k => ⟨n - 1 - 1 - k.val, by omega⟩
            invFun := fun k => ⟨n - 1 - 1 - k.val, by omega⟩
            left_inv := fun k => Fin.ext (by dsimp; omega)
            right_inv := fun k => Fin.ext (by dsimp; omega) }, ?_⟩
  unfold stdCoxeterDesc
  rw [foldr_eq_foldl_reverse]
  have h1 : (List.finRange (n - 1)).foldl (fun acc k => acc * adjTransp (n - 1 - 1 - k.val)) 1 =
      ((List.finRange (n - 1)).map (fun k => n - 1 - 1 - k.val)).foldl (fun acc k => acc * adjTransp k) 1 := by
    rw [List.foldl_map]
  change (List.range (n - 1)).reverse.foldl (fun a k => a * adjTransp k) 1 =
      (List.finRange (n - 1)).foldl (fun acc k => acc * adjTransp (n - 1 - 1 - k.val)) 1
  rw [h1]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem_reverse]

/-! ### Part 5: Full Monk's rule -/

private lemma invCount_swap_lt {n a b : ℕ} {u : Equiv.Perm ℕ} (hu : FixesGe n u)
    (hab : a < b) (hbn : b < n + 1) :
    invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 ↔
      u a < u b ∧ ∀ c, a < c → c < b → ¬ (u a < u c ∧ u c < u b) := by
  -- Standard Bruhat cover criterion in S_{n+1}: inv(u * (a b)) = inv(u) + 1 iff u(a) < u(b) and no c in (a, b) has u(a) < u(c) < u(b).
  have hinv_n : invCount n u = invCount (n + 1) u := (invCount_succ_of_fixesGe hu).symm
  rw [hinv_n]
  set v := u * Equiv.swap a b
  have hv_a : v a = u b := by simp [v, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hv_b : v b = u a := by simp [v, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  have hv_ne : ∀ c, c ≠ a → c ≠ b → v c = u c := fun c h1 h2 => by
    simp [v, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  -- Count the difference in inversions between v and u over all pairs (x, y) with x < y < n + 1.
  -- Pairs with {x, y} disjoint from {a, b}: unchanged.
  -- Pairs with x < a, y ∈ {a, b}: {(x, a), (x, b)} swapped, same count.
  -- Pairs with x ∈ {a, b}, y > b: {(a, y), (b, y)} swapped, same count.
  -- Pair (a, b): +1 if u a < u b, -1 if u b < u a.
  -- Pairs with a < c < b: {(a, c), (c, b)} changes by:
  --   if u a < u c < u b: +2
  --   if u b < u c < u a: -2
  --   otherwise: 0.
  let P := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 < p.2)
  let Iu (p : ℕ × ℕ) : ℕ := if u p.2 < u p.1 then 1 else 0
  let Iv (p : ℕ × ℕ) : ℕ := if v p.2 < v p.1 then 1 else 0
  have hIu : invCount (n + 1) u = ∑ p ∈ P, Iu p := by
    unfold invCount
    simp only [P, Iu, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_filter]
  have hIv : invCount (n + 1) v = ∑ p ∈ P, Iv p := by
    unfold invCount
    simp only [P, Iv, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.filter_filter]
  -- Partition P into: {(a, b)}, mid = {(a, c), (c, b) | a < c < b}, left = {(x, a), (x, b) | x < a}, right = {(a, y), (b, y) | b < y < n+1}, rest.
  -- Compare over ℤ to avoid Nat subtraction issues!
  have hdiff : (invCount (n + 1) v : ℤ) - (invCount (n + 1) u : ℤ) =
      ((Iv (a, b) : ℤ) - (Iu (a, b) : ℤ)) +
      ∑ c ∈ Finset.Ioo a b, (((Iv (a, c) : ℤ) + (Iv (c, b) : ℤ)) - ((Iu (a, c) : ℤ) + (Iu (c, b) : ℤ))) := by
    rw [hIv, hIu, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    let f : ℕ × ℕ → ℤ := fun p => (Iv p : ℤ) - (Iu p : ℤ)
    -- Split P into pairs involving a or b, and pairs not involving a or b (where f = 0).
    have hrest : ∀ p ∈ P, p.1 ≠ a → p.1 ≠ b → p.2 ≠ a → p.2 ≠ b → f p = 0 := by
      intro ⟨x, y⟩ _ hx1 hx2 hy1 hy2
      simp [f, Iu, Iv, hv_ne x hx1 hx2, hv_ne y hy1 hy2]
    have hP_eq : ∑ p ∈ P, f p =
        f (a, b) +
        (∑ x ∈ Finset.range a, (f (x, a) + f (x, b))) +
        (∑ y ∈ Finset.Ioo b (n + 1), (f (a, y) + f (b, y))) +
        (∑ c ∈ Finset.Ioo a b, (f (a, c) + f (c, b))) := by
      -- Prove by splitting P into 8 disjoint pieces
      let P0 : Finset (ℕ × ℕ) := {(a, b)}
      let P1 := (Finset.range a).image (fun x => (x, a))
      let P2 := (Finset.range a).image (fun x => (x, b))
      let P3 := (Finset.Ioo b (n + 1)).image (fun y => (a, y))
      let P4 := (Finset.Ioo b (n + 1)).image (fun y => (b, y))
      let P5 := (Finset.Ioo a b).image (fun c => (a, c))
      let P6 := (Finset.Ioo a b).image (fun c => (c, b))
      let Q := P0 ∪ P1 ∪ P2 ∪ P3 ∪ P4 ∪ P5 ∪ P6
      have hQP : Q ⊆ P := by
        intro ⟨x, y⟩ hxy
        simp only [Q, P0, P1, P2, P3, P4, P5, P6, P, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_range, Finset.mem_Ioo, Finset.mem_filter, Finset.mem_product,
          Prod.mk.injEq] at hxy ⊢
        rcases hxy with ((((((⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) <;>
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hPQ : ∑ p ∈ P, f p = ∑ p ∈ Q, f p := by
        symm
        apply Finset.sum_subset hQP
        intro ⟨x, y⟩ hp hnot
        apply hrest (x, y) hp <;> intro h <;> apply hnot <;>
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp <;>
          simp only [Q, P0, P1, P2, P3, P4, P5, P6, Finset.mem_union, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_range, Finset.mem_Ioo, Prod.mk.injEq]
        · subst h
          by_cases hyb : y = b
          · subst hyb; left; left; left; left; left; left; exact ⟨rfl, rfl⟩
          · by_cases hylt : y < b
            · left; right; exact ⟨y, ⟨hp.2, hylt⟩, rfl, rfl⟩
            · left; left; left; right; exact ⟨y, ⟨by omega, hp.1.2⟩, rfl, rfl⟩
        · subst h
          left; left; right; exact ⟨y, ⟨hp.2, hp.1.2⟩, rfl, rfl⟩
        · subst h
          left; left; left; left; left; right; exact ⟨x, hp.2, rfl, rfl⟩
        · subst h
          by_cases hxa : x = a
          · subst hxa; left; left; left; left; left; left; exact ⟨rfl, rfl⟩
          · by_cases hxlt : x < a
            · left; left; left; left; right; exact ⟨x, hxlt, rfl, rfl⟩
            · right; exact ⟨x, ⟨by omega, hp.2⟩, rfl, rfl⟩
      rw [hPQ]
      -- Compute sum over Q by disjointness
      have hd1 : Disjoint P0 P1 := by
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2; simp [P0, P1] at h1 h2; omega
      have hd2 : Disjoint (P0 ∪ P1) P2 := by
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2; simp [P0, P1, P2] at h1 h2; rcases h1 with ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ <;> omega
      have hd3 : Disjoint (P0 ∪ P1 ∪ P2) P3 := by
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2; simp [P0, P1, P2, P3] at h1 h2; rcases h1 with (⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩ <;> rcases h2 with ⟨s, hs, rfl, rfl⟩ <;> omega
      have hd4 : Disjoint (P0 ∪ P1 ∪ P2 ∪ P3) P4 := by
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2; simp [P0, P1, P2, P3, P4] at h1 h2; rcases h1 with ((⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩ <;> rcases h2 with ⟨s, hs, rfl, rfl⟩ <;> omega
      have hd5 : Disjoint (P0 ∪ P1 ∪ P2 ∪ P3 ∪ P4) P5 := by
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2; simp [P0, P1, P2, P3, P4, P5] at h1 h2; rcases h1 with (((⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩ <;> rcases h2 with ⟨s, hs, rfl, rfl⟩ <;> omega
      have hd6 : Disjoint (P0 ∪ P1 ∪ P2 ∪ P3 ∪ P4 ∪ P5) P6 := by
        rw [Finset.disjoint_left]; intro ⟨x, y⟩ h1 h2; simp [P0, P1, P2, P3, P4, P5, P6] at h1 h2; rcases h1 with ((((⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩) | ⟨t, ht, rfl, rfl⟩ <;> rcases h2 with ⟨s, hs, rfl, rfl⟩ <;> omega
      simp only [Q, Finset.sum_union hd6, Finset.sum_union hd5, Finset.sum_union hd4,
        Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
      simp only [P0, P1, P2, P3, P4, P5, P6, Finset.sum_singleton,
        Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
        Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      simp only [Finset.sum_add_distrib]
      ring
    rw [hP_eq]
    have hL0 : ∑ x ∈ Finset.range a, (f (x, a) + f (x, b)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_range] at hx
      simp [f, Iu, Iv, hv_a, hv_b, hv_ne x (by omega) (by omega)]
    have hR0 : ∑ y ∈ Finset.Ioo b (n + 1), (f (a, y) + f (b, y)) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      rw [Finset.mem_Ioo] at hy
      simp [f, Iu, Iv, hv_a, hv_b, hv_ne y (by omega) (by omega)]
    rw [hL0, hR0, add_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro c _; simp only [f]; ring
  have hterm_val : ∀ c ∈ Finset.Ioo a b,
      (((Iv (a, c) : ℤ) + (Iv (c, b) : ℤ)) - ((Iu (a, c) : ℤ) + (Iu (c, b) : ℤ))) =
      if u a < u c ∧ u c < u b then 2
      else if u b < u c ∧ u c < u a then -2
      else 0 := by
    intro c hc
    rw [Finset.mem_Ioo] at hc
    have hne_a : u c ≠ u a := fun h => by have := u.injective h; omega
    have hne_b : u c ≠ u b := fun h => by have := u.injective h; omega
    simp only [Iu, Iv, hv_a, hv_b, hv_ne c (by omega) (by omega)]
    by_cases h1 : u a < u c <;> by_cases h2 : u c < u b <;> by_cases h3 : u b < u c <;> by_cases h4 : u c < u a <;>
      simp [h1, h2, h3, h4] <;> omega
  constructor
  · intro hinv
    have hdiff1 : (invCount (n + 1) v : ℤ) - (invCount (n + 1) u : ℤ) = 1 := by omega
    rw [hdiff] at hdiff1
    by_cases huab : u a < u b
    · refine ⟨huab, ?_⟩
      have hab_val : (Iv (a, b) : ℤ) - (Iu (a, b) : ℤ) = 1 := by
        simp [Iu, Iv, hv_a, hv_b, huab, show ¬ u b < u a by omega]
      rw [hab_val] at hdiff1
      have hsum0 : ∑ c ∈ Finset.Ioo a b, (((Iv (a, c) : ℤ) + (Iv (c, b) : ℤ)) - ((Iu (a, c) : ℤ) + (Iu (c, b) : ℤ))) = 0 := by omega
      have hnonneg : ∀ c ∈ Finset.Ioo a b, (0 : ℤ) ≤ ((Iv (a, c) : ℤ) + (Iv (c, b) : ℤ)) - ((Iu (a, c) : ℤ) + (Iu (c, b) : ℤ)) := by
        intro c hc; rw [hterm_val c hc]; split_ifs <;> omega
      intro c hac hcb hbetween
      have hc_mem : c ∈ Finset.Ioo a b := Finset.mem_Ioo.mpr ⟨hac, hcb⟩
      have hc0 := Finset.sum_eq_zero_iff_of_nonneg hnonneg |>.mp hsum0 c hc_mem
      rw [hterm_val c hc_mem, if_pos hbetween] at hc0
      omega
    · have huba : u b < u a := lt_of_le_of_ne (Nat.le_of_not_lt huab) (fun h => by have := u.injective h; omega)
      have hab_val : (Iv (a, b) : ℤ) - (Iu (a, b) : ℤ) = -1 := by
        simp [Iu, Iv, hv_a, hv_b, huba, show ¬ u a < u b by omega]
      rw [hab_val] at hdiff1
      have hnonpos : ∀ c ∈ Finset.Ioo a b, ((Iv (a, c) : ℤ) + (Iv (c, b) : ℤ)) - ((Iu (a, c) : ℤ) + (Iu (c, b) : ℤ)) ≤ 0 := by
        intro c hc; rw [hterm_val c hc]; split_ifs <;> omega
      have hsum_le : ∑ c ∈ Finset.Ioo a b, (((Iv (a, c) : ℤ) + (Iv (c, b) : ℤ)) - ((Iu (a, c) : ℤ) + (Iu (c, b) : ℤ))) ≤ 0 :=
        Finset.sum_nonpos hnonpos
      omega
  · rintro ⟨huab, hno⟩
    have hab_val : (Iv (a, b) : ℤ) - (Iu (a, b) : ℤ) = 1 := by
      simp [Iu, Iv, hv_a, hv_b, huab, show ¬ u b < u a by omega]
    have hsum0 : ∑ c ∈ Finset.Ioo a b, (((Iv (a, c) : ℤ) + (Iv (c, b) : ℤ)) - ((Iu (a, c) : ℤ) + (Iu (c, b) : ℤ))) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      rw [hterm_val c hc]
      rw [Finset.mem_Ioo] at hc
      have h1 : ¬ (u a < u c ∧ u c < u b) := hno c hc.1 hc.2
      have h2 : ¬ (u b < u c ∧ u c < u a) := fun h => by omega
      simp [h1, h2]
    rw [hab_val, hsum0, add_zero] at hdiff
    omega

/-- Apply `s_a * s_{a+1} * ... * s_{b-1}` on the right to `w` (for `a ≤ b`). -/
private def mulAscRange (w : Equiv.Perm ℕ) (a : ℕ) : ℕ → Equiv.Perm ℕ
  | 0 => w
  | k + 1 => mulAscRange w a k * adjTransp (a + k)

private lemma mulAscRange_apply (w : Equiv.Perm ℕ) (a : ℕ) :
    ∀ k x,
      mulAscRange w a k x =
        if a ≤ x ∧ x < a + k then w (x + 1)
        else if x = a + k then w a
        else w x := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [mulAscRange, Nat.add_zero]
    by_cases h : x = a
    · subst h; simp
    · simp [h]
  | succ k ih =>
    intro x
    rw [mulAscRange, Equiv.Perm.mul_apply, ih]
    by_cases h1 : a ≤ x ∧ x < a + k
    · have hne1 : x ≠ a + k := by omega
      have hne2 : x ≠ a + k + 1 := by omega
      simp [adjTransp, Equiv.swap_apply_of_ne_of_ne hne1 hne2, h1, show x < a + (k + 1) by omega]
    · by_cases h2 : x = a + k
      · subst h2
        simp [adjTransp, Equiv.swap_apply_left, show ¬ (a + k + 1 < a + k) by omega,
          show a + k + 1 ≠ a + k by omega, show a ≤ a + k by omega, show a + k < a + (k + 1) by omega]
      · by_cases h3 : x = a + (k + 1)
        · subst h3
          have heq : a + (k + 1) = a + k + 1 := by omega
          rw [heq]
          simp [adjTransp, Equiv.swap_apply_right]
        · have hne : adjTransp (a + k) x = x := by
            simp [adjTransp, Equiv.swap_apply_of_ne_of_ne h2 (by omega : x ≠ a + k + 1)]
          rw [hne]
          have h1' : ¬ (a ≤ x ∧ x < a + (k + 1)) := by omega
          simp [h1, h1', h2, h3]

private lemma schubertPoly_w0_swap (n a : ℕ) (ha : a < n) :
    schubertPoly (n + 1) (w0 n * Equiv.swap a n) = topMonomial n * MvPolynomial.X a := by
  set u := mulAsc (w0 (n + 1)) a
  have hu_schub : schubertPoly (n + 1) u =
      ∏ k ∈ Finset.range (n + 1), (MvPolynomial.X k : MvPolynomial ℕ ℤ) ^ (if k < a then n - 1 - k else n - k) :=
    schubertPoly_mulAsc_w0 n a (by omega)
  have hstep : ∀ k ≤ n - 1 - a,
      schubertPoly (n + 1) (mulAscRange u (a + 1) k) =
        ∏ j ∈ Finset.range (n + 1), (MvPolynomial.X j : MvPolynomial ℕ ℤ) ^
          (if j < a then n - 1 - j
           else if j = a then n - a
           else if j < a + 1 + k then n - 1 - j
           else n - j) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [mulAscRange, hu_schub]
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases hj1 : j < a
      · simp [hj1]
      · by_cases hj2 : j = a
        · subst hj2; simp
        · simp [hj1, hj2, show ¬ j < a + 1 + 0 by omega]
    | succ k ih =>
      intro hk
      have hdesc : mulAscRange u (a + 1) k (a + 1 + k + 1) < mulAscRange u (a + 1) k (a + 1 + k) := by
        rw [mulAscRange_apply, mulAscRange_apply]
        simp only [show ¬ (a + 1 ≤ a + 1 + k + 1 ∧ a + 1 + k + 1 < a + 1 + k) by omega,
          show a + 1 + k + 1 ≠ a + 1 + k by omega,
          show ¬ (a + 1 ≤ a + 1 + k ∧ a + 1 + k < a + 1 + k) by omega, ↓reduceIte]
        rw [mulAsc_w0_apply n a (by omega), mulAsc_w0_apply n a (by omega)]
        simp [show ¬ a + 1 + k + 1 < a by omega, show a + 1 + k + 1 ≠ a by omega,
          show a + 1 + k + 1 ≤ n by omega, show ¬ a + 1 < a by omega, show a + 1 ≠ a by omega,
          show a + 1 ≤ n by omega]
        omega
      have hdiv := divDiff_schubertPoly (n := n + 1) (i := a + 1 + k) (w := mulAscRange u (a + 1) k) (by omega)
      simp only [hdesc, ↓reduceIte] at hdiv
      rw [mulAscRange, ← hdiv, ih (by omega)]
      rw [divDiff_monomial_lower n _ (a + 1 + k) (by omega) (by
        simp [show ¬ a + 1 + k < a by omega, show a + 1 + k ≠ a by omega,
          show ¬ a + 1 + k < a + 1 + k by omega, show ¬ a + 1 + k + 1 < a by omega,
          show a + 1 + k + 1 ≠ a by omega, show ¬ a + 1 + k + 1 < a + 1 + k by omega]; omega)]
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases hje : j = a + 1 + k
      · subst hje
        simp [show ¬ a + 1 + k < a by omega, show a + 1 + k ≠ a by omega,
          show ¬ a + 1 + k + 1 < a by omega, show a + 1 + k + 1 ≠ a by omega,
          show ¬ a + 1 + k + 1 < a + 1 + k by omega, show a + 1 + k < a + 1 + (k + 1) by omega]
        congr 1; omega
      · by_cases hj1 : j < a
        · simp [hje, hj1]
        · by_cases hj2 : j = a
          · subst hj2; simp [hje]
          · by_cases hj3 : j < a + 1 + k
            · simp [hje, hj1, hj2, hj3, show j < a + 1 + (k + 1) by omega]
            · simp [hje, hj1, hj2, hj3, show ¬ j < a + 1 + (k + 1) by omega]
  have hperm : mulAscRange u (a + 1) (n - 1 - a) = w0 n * Equiv.swap a n := by
    ext x
    rw [mulAscRange_apply]
    rw [Equiv.Perm.mul_apply]
    change _ = (if (Equiv.swap a n x) < n then n - 1 - (Equiv.swap a n x) else (Equiv.swap a n x))
    by_cases hxa : x < a
    · have h1 : ¬ (a + 1 ≤ x ∧ x < a + 1 + (n - 1 - a)) := by omega
      have h2 : x ≠ a + 1 + (n - 1 - a) := by omega
      simp only [h1, h2, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by omega : x ≠ a) (by omega : x ≠ n),
        show x < n by omega]
      rw [mulAsc_w0_apply n a (by omega)]
      simp [hxa]
    · by_cases hxe : x = a
      · rw [hxe]
        have h1 : ¬ (a + 1 ≤ a ∧ a < a + 1 + (n - 1 - a)) := by omega
        have h2 : a ≠ a + 1 + (n - 1 - a) := by omega
        simp only [h1, h2, ↓reduceIte, Equiv.swap_apply_left, show ¬ n < n by omega]
        rw [mulAsc_w0_apply n a (by omega)]
        simp
      · by_cases hxn : x < n
        · have h1 : a + 1 ≤ x ∧ x < a + 1 + (n - 1 - a) := by omega
          simp only [h1, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hxe (by omega : x ≠ n), hxn]
          rw [mulAsc_w0_apply n a (by omega)]
          simp [show ¬ x + 1 < a by omega, show x + 1 ≠ a by omega, show x + 1 ≤ n by omega]
          omega
        · by_cases hxne : x = n
          · rw [hxne]
            have h2 : a + 1 + (n - 1 - a) = n := by omega
            simp only [h2, lt_irrefl, and_false, ↓reduceIte, Equiv.swap_apply_right, ha]
            rw [mulAsc_w0_apply n a (by omega)]
            simp [show ¬ a + 1 < a by omega, show a + 1 ≠ a by omega, show a + 1 ≤ n by omega]
            omega
          · have h1 : ¬ (a + 1 ≤ x ∧ x < a + 1 + (n - 1 - a)) := by omega
            have h2 : x ≠ a + 1 + (n - 1 - a) := by omega
            simp only [h1, h2, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne hxe hxne, hxn]
            rw [mulAsc_w0_apply n a (by omega)]
            simp [show ¬ x < a by omega, hxe, show ¬ x ≤ n by omega]
  rw [← hperm, hstep (n - 1 - a) (le_refl _), Finset.prod_range_succ]
  simp only [show ¬ n < a by omega, show n ≠ a by omega, show ¬ n < a + 1 + (n - 1 - a) by omega,
    ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
  unfold topMonomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr ha),
      ← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr ha)]
  simp only [Nat.lt_irrefl, ↓reduceIte]
  have hpow : (MvPolynomial.X a : MvPolynomial ℕ ℤ) ^ (n - a) = MvPolynomial.X a ^ (n - 1 - a) * MvPolynomial.X a := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow]
  have hrest : ∏ j ∈ (Finset.range n).erase a, (MvPolynomial.X j : MvPolynomial ℕ ℤ) ^
      (if j < a then n - 1 - j else if j = a then n - a else if j < a + 1 + (n - 1 - a) then n - 1 - j else n - j) =
      ∏ j ∈ (Finset.range n).erase a, (MvPolynomial.X j : MvPolynomial ℕ ℤ) ^ (n - 1 - j) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [Finset.mem_erase, Finset.mem_range] at hj
    by_cases hja : j < a
    · simp [hja]
    · simp [hja, hj.1, show j < a + 1 + (n - 1 - a) by omega]
  rw [hrest]; ring

private lemma monk_rule_w0 (n r : ℕ) (hr : r < n) :
    schubertPoly n (w0 n) * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
        if invCount (n + 1) (w0 n * Equiv.swap a b) = invCount n (w0 n) + 1 then
          schubertPoly (n + 1) (w0 n * Equiv.swap a b)
        else 0 := by
  rw [schubertPoly_w0, Finset.mul_sum]
  have hIco : Finset.Ico (r + 1) (n + 1) = insert n (Finset.Ico (r + 1) n) := by
    ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp)]
  have hzero : ∑ b ∈ Finset.Ico (r + 1) n, ∑ a ∈ Finset.range (r + 1),
      (if invCount (n + 1) (w0 n * Equiv.swap a b) = invCount n (w0 n) + 1 then
        schubertPoly (n + 1) (w0 n * Equiv.swap a b)
      else 0) = 0 := by
    apply Finset.sum_eq_zero; intro b hb
    apply Finset.sum_eq_zero; intro a ha
    rw [Finset.mem_Ico] at hb; rw [Finset.mem_range] at ha
    have hfalse : ¬ (invCount (n + 1) (w0 n * Equiv.swap a b) = invCount n (w0 n) + 1) := by
      rw [invCount_swap_lt (fixesGe_w0 n) (by omega) (by omega)]
      simp [w0, show a < n by omega, hb.2]; omega
    simp [hfalse]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [Finset.mem_range] at ha
  have htrue : invCount (n + 1) (w0 n * Equiv.swap a n) = invCount n (w0 n) + 1 := by
    rw [invCount_swap_lt (fixesGe_w0 n) (by omega) (by omega)]
    refine ⟨by simp [w0, show a < n by omega]; omega, ?_⟩
    intro c hac hcn
    simp [w0, show a < n by omega, hcn]
    omega
  rw [if_pos htrue, schubertPoly_w0_swap n a (by omega)]

private lemma monk_rule_step_ne {n r i : ℕ} {u : Equiv.Perm ℕ} (hu : FixesGe n u)
    (hr : r < n) (hi : i + 1 < n) (hir : i ≠ r) (hui : u (i + 1) < u i)
    (hmonk : schubertPoly n u * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
        if invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 then
          schubertPoly (n + 1) (u * Equiv.swap a b)
        else 0) :
    schubertPoly n (u * adjTransp i) * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
        if invCount (n + 1) (u * adjTransp i * Equiv.swap a b) = invCount n (u * adjTransp i) + 1 then
          schubertPoly (n + 1) (u * adjTransp i * Equiv.swap a b)
        else 0 := by
  have hdiv := congrArg (divDiff i) hmonk
  have hsymm : MvPolynomial.rename (adjTransp i) (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ) := by
    rw [map_sum]
    by_cases hlt : i + 1 < r + 1
    · refine Finset.sum_bij (fun a _ => adjTransp i a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_range] at ha ⊢; exact fixesGe_lt (fixesGe_adjTransp hlt) ha
      · intro a1 _ a2 _ h; exact (adjTransp i).injective h
      · intro a ha; rw [Finset.mem_range] at ha; exact ⟨adjTransp i a, Finset.mem_range.mpr (fixesGe_lt (fixesGe_adjTransp hlt) ha), by simp [adjTransp]⟩
      · intro a _; simp [MvPolynomial.rename_X]
    · refine Finset.sum_congr rfl ?_
      intro a ha; rw [Finset.mem_range] at ha
      simp [MvPolynomial.rename_X, adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ i) (by omega : a ≠ i + 1)]
  rw [mul_comm (schubertPoly n u), divDiff_symm_mul _ _ _ hsymm, mul_comm,
      divDiff_schubertPoly hi, if_pos hui] at hdiv
  rw [hdiv, divDiff_sum]
  -- Apply divDiff i to each term on the RHS and reindex by (a, b) ↦ (s_i a, s_i b)
  -- Since i ≠ r, s_i preserves Finset.range (r + 1) and Finset.Ico (r + 1) (n + 1)!
  have hs_range : ∀ a ∈ Finset.range (r + 1), adjTransp i a ∈ Finset.range (r + 1) := by
    intro a ha; rw [Finset.mem_range] at ha ⊢
    by_cases hlt : i + 1 < r + 1
    · exact fixesGe_lt (fixesGe_adjTransp hlt) ha
    · rw [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; exact ha
  have hs_Ico : ∀ b ∈ Finset.Ico (r + 1) (n + 1), adjTransp i b ∈ Finset.Ico (r + 1) (n + 1) := by
    intro b hb; rw [Finset.mem_Ico] at hb ⊢
    by_cases hlt : i + 1 < r + 1
    · rw [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; exact hb
    · by_cases hb1 : b = i
      · subst hb1; simp [adjTransp, Equiv.swap_apply_left]; omega
      · by_cases hb2 : b = i + 1
        · subst hb2; simp [adjTransp, Equiv.swap_apply_right]; omega
        · rw [adjTransp, Equiv.swap_apply_of_ne_of_ne hb1 hb2]; exact hb
  have hinv_u : invCount n (u * adjTransp i) + 1 = invCount n u := (invCount_mul_adjTransp hi).2 hui
  refine Finset.sum_bij (fun b _ => adjTransp i b) hs_Ico (fun _ _ _ _ h => (adjTransp i).injective h)
    (fun b hb => ⟨adjTransp i b, hs_Ico b hb, by simp [adjTransp]⟩) ?_
  intro b hb
  rw [divDiff_sum]
  refine Finset.sum_bij (fun a _ => adjTransp i a) hs_range (fun _ _ _ _ h => (adjTransp i).injective h)
    (fun a ha => ⟨adjTransp i a, hs_range a ha, by simp [adjTransp]⟩) ?_
  intro a ha
  set a' := adjTransp i a
  set b' := adjTransp i b
  have ha' : a' ∈ Finset.range (r + 1) := hs_range a ha
  have hb' : b' ∈ Finset.Ico (r + 1) (n + 1) := hs_Ico b hb
  rw [Finset.mem_range] at ha ha'
  rw [Finset.mem_Ico] at hb hb'
  have hconj : u * Equiv.swap a b * adjTransp i = u * adjTransp i * Equiv.swap a' b' := by
    ext x
    simp only [Equiv.Perm.mul_apply, a', b']
    congr 1
    have hs : ∀ y, adjTransp i (adjTransp i y) = y := fun y => by simp [adjTransp]
    set y := adjTransp i x
    have hx : x = adjTransp i y := (hs x).symm
    rw [hx]
    by_cases h1 : y = a
    · subst h1; simp [Equiv.swap_apply_left, hs]
    · by_cases h2 : y = b
      · subst h2; simp [Equiv.swap_apply_right, hs]
      · have h1' : adjTransp i y ≠ adjTransp i a := fun h => h1 ((adjTransp i).injective h)
        have h2' : adjTransp i y ≠ adjTransp i b := fun h => h2 ((adjTransp i).injective h)
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2', hs]
  have hinv_eq : invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 ∧
      (u * Equiv.swap a b) (i + 1) < (u * Equiv.swap a b) i ↔
      invCount (n + 1) (u * adjTransp i * Equiv.swap a' b') = invCount n (u * adjTransp i) + 1 := by
    have hstep1 := invCount_mul_adjTransp (n := n + 1) (i := i) (w := u * Equiv.swap a b) (by omega)
    rw [hconj] at hstep1
    constructor
    · rintro ⟨h1, h2⟩
      have := hstep1.2 h2
      omega
    · intro h3
      have hdesc : (u * Equiv.swap a b) (i + 1) < (u * Equiv.swap a b) i := by
        by_contra h
        have hasc : (u * Equiv.swap a b) i < (u * Equiv.swap a b) (i + 1) :=
          lt_of_le_of_ne (Nat.le_of_not_lt h) (fun h' => by have := (u * Equiv.swap a b).injective h'; omega)
        have hinc := hstep1.1 hasc
        -- Then invCount (n+1) (u * swap a b) = invCount n u - 1, impossible? Wait: check if u(i) > u(i+1) allows that!
        -- Actually, if a' = a and b' = b (neither is i or i+1), then (u * swap a b) i = u i > u (i+1) = (u * swap a b) (i+1), so hdesc holds!
        -- If {a, b} intersects {i, i+1}, since i ≠ r, EITHER {a} ⊆ {i, i+1} (so i+1 ≤ r, b > r ≥ i+1) OR {b} ⊆ {i, i+1} (so r < i, a ≤ r < i).
        by_cases hlt : i + 1 < r + 1
        · -- b > r ≥ i + 1, so b ≠ i and b ≠ i + 1
          have hb_ne1 : b ≠ i := by omega
          have hb_ne2 : b ≠ i + 1 := by omega
          by_cases ha1 : a = i
          · subst a
            -- a' = i + 1, b' = b, (u * swap i b) i = u b, (u * swap i b) (i+1) = u (i+1)
            -- h3 says inv(u * s_i * swap (i+1) b) = inv(u * s_i) + 1, so (u * s_i)(i+1) < (u * s_i) b, i.e., u i < u b.
            -- Since u (i+1) < u i < u b, we have (u * swap i b)(i+1) = u (i+1) < u b = (u * swap i b) i!
            rw [invCount_swap_lt (fixesGe_mul hu (fixesGe_adjTransp hi)) (by omega) (by omega)] at h3
            have h3' := h3.1
            simp only [a', b', Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb_ne1 hb_ne2,
              Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ i) (by omega : i + 1 ≠ b)] at h3' hasc
            omega
          · by_cases ha2 : a = i + 1
            · subst ha2
              -- a' = i, b' = b. h3 says u (i+1) < u b and no c ∈ (i, b) has u (i+1) < u c < u b.
              -- Take c = i + 1 ∈ (i, b): (u * s_i)(i+1) = u i. So ¬ (u (i+1) < u i < u b). Since u (i+1) < u i, we get u b < u i!
              -- Thus (u * swap (i+1) b) (i+1) = u b < u i = (u * swap (i+1) b) i!
              rw [invCount_swap_lt (fixesGe_mul hu (fixesGe_adjTransp hi)) (by omega) (by omega)] at h3
              have hno := h3.2 (i + 1) (by simp [a', adjTransp, Equiv.swap_apply_right]) (by simp [b', adjTransp, Equiv.swap_apply_of_ne_of_ne hb_ne1 hb_ne2]; omega)
              simp only [a', b', Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb_ne1 hb_ne2,
                Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ i + 1) (by omega : i ≠ b)] at h3 hno hasc
              omega
            · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha1) (Ne.symm hb_ne1),
                Equiv.swap_apply_of_ne_of_ne (Ne.symm ha2) (Ne.symm hb_ne2)] at hasc
              omega
        · -- a ≤ r < i, so a ≠ i and a ≠ i + 1
          have ha_ne1 : a ≠ i := by omega
          have ha_ne2 : a ≠ i + 1 := by omega
          by_cases hb1 : b = i
          · subst b
            -- a' = a, b' = i + 1. h3 says u a < u i and no c ∈ (a, i+1) has u a < (u*s_i) c < u i.
            -- Take c = i ∈ (a, i+1): (u * s_i) i = u (i+1). Since u (i+1) < u i, we must have u (i+1) < u a!
            -- Thus (u * swap a i) (i+1) = u (i+1) < u a = (u * swap a i) i!
            rw [invCount_swap_lt (fixesGe_mul hu (fixesGe_adjTransp hi)) (by omega) (by omega)] at h3
            have hno := h3.2 i (by simp [a', adjTransp, Equiv.swap_apply_of_ne_of_ne ha_ne1 ha_ne2]; omega)
              (by simp [b', adjTransp, Equiv.swap_apply_left])
            simp only [a', b', Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left,
              Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha_ne1 ha_ne2,
              Equiv.swap_apply_of_ne_of_ne (by omega : i + 1 ≠ a) (by omega : i + 1 ≠ i)] at h3 hno hasc
            omega
          · by_cases hb2 : b = i + 1
            · subst hb2
              -- a' = a, b' = i. h3 says u a < u (i+1). Since u (i+1) < u i, u a < u i.
              -- Thus (u * swap a (i+1)) (i+1) = u a < u i = (u * swap a (i+1)) i!
              rw [invCount_swap_lt (fixesGe_mul hu (fixesGe_adjTransp hi)) (by omega) (by omega)] at h3
              have h3' := h3.1
              simp only [a', b', Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha_ne1 ha_ne2,
                Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ a) (by omega : i ≠ i + 1)] at h3' hasc
              omega
            · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha_ne1) (Ne.symm hb1),
                Equiv.swap_apply_of_ne_of_ne (Ne.symm ha_ne2) (Ne.symm hb2)] at hasc
              omega
      have := hstep1.2 hdesc
      exact ⟨by omega, hdesc⟩
  by_cases hcond : invCount (n + 1) (u * adjTransp i * Equiv.swap a' b') = invCount n (u * adjTransp i) + 1
  · have ⟨h1, h2⟩ := hinv_eq.mpr hcond
    rw [if_pos h1, if_pos hcond, divDiff_schubertPoly (by omega), if_pos h2, hconj]
  · rw [if_neg hcond]
    by_cases h1 : invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1
    · have h2 : ¬ ((u * Equiv.swap a b) (i + 1) < (u * Equiv.swap a b) i) := fun h => hcond (hinv_eq.mp ⟨h1, h⟩)
      rw [if_pos h1, divDiff_schubertPoly (by omega), if_neg h2]
    · rw [if_neg h1, divDiff_zero]

private noncomputable def monkRHS (n r : ℕ) (u : Equiv.Perm ℕ) : MvPolynomial ℕ ℤ :=
  ∑ b ∈ Finset.Ico r (n + 1), ∑ a ∈ Finset.range r,
    if invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 then
      schubertPoly (n + 1) (u * Equiv.swap a b)
    else 0

set_option maxHeartbeats 800000 in
private lemma monk_rule_step_eq {n r : ℕ} {u : Equiv.Perm ℕ} (hu : FixesGe n u)
    (hr : r + 1 < n) (hur : u (r + 1) < u r)
    (hmonk_r : schubertPoly n u * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      monkRHS n (r + 1) u)
    (hmonk_rp1 : schubertPoly n u * (∑ a ∈ Finset.range (r + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      monkRHS n (r + 2) u)
    (hmonk_rm1 : schubertPoly n u * (∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      monkRHS n r u) :
    schubertPoly n (u * adjTransp r) * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      monkRHS n (r + 1) (u * adjTransp r) := by
  -- Macdonald identity:
  -- S_{u s_r} * e_1(r) = ∂_r(S_u * e_1(r+1)) + ∂_r(S_u * e_1(r-1)) - ∂_r(S_u * e_1(r)) + S_u
  have hsymm_rp1 : MvPolynomial.rename (adjTransp r) (∑ a ∈ Finset.range (r + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ a ∈ Finset.range (r + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ) := by
    rw [map_sum]
    refine Finset.sum_bij (fun a _ => adjTransp r a) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_range] at ha ⊢; exact fixesGe_lt (fixesGe_adjTransp (by omega)) ha
    · intro a1 _ a2 _ h; exact (adjTransp r).injective h
    · intro a ha; rw [Finset.mem_range] at ha
      exact ⟨adjTransp r a, Finset.mem_range.mpr (fixesGe_lt (fixesGe_adjTransp (by omega)) ha), by simp [adjTransp]⟩
    · intro a _; simp [MvPolynomial.rename_X]
  have hsymm_rm1 : MvPolynomial.rename (adjTransp r) (∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro a ha; rw [Finset.mem_range] at ha
    simp [MvPolynomial.rename_X, adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1)]
  have hdiv_r_e : divDiff r (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) = 1 := by
    rw [Finset.sum_range_succ, divDiff_add, divDiff_X_self]
    have h0 : divDiff r (∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ)) = 0 := by
      apply mul_left_cancel₀ (X_sub_X_ne_zero r (r + 1) (by omega))
      rw [divDiff_fund, hsymm_rm1, sub_self, mul_zero]
    rw [h0, zero_add]
  have hmac : schubertPoly n (u * adjTransp r) * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      divDiff r (schubertPoly n u * (∑ a ∈ Finset.range (r + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ))) +
      divDiff r (schubertPoly n u * (∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ))) -
      divDiff r (schubertPoly n u * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ))) +
      schubertPoly n u := by
    have h1 : divDiff r (schubertPoly n u * (∑ a ∈ Finset.range (r + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ))) =
        schubertPoly n (u * adjTransp r) * (∑ a ∈ Finset.range (r + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) := by
      rw [mul_comm (schubertPoly n u), divDiff_symm_mul _ _ _ hsymm_rp1, mul_comm,
          divDiff_schubertPoly hr, if_pos hur]
    have h2 : divDiff r (schubertPoly n u * (∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ))) =
        schubertPoly n (u * adjTransp r) * (∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ)) := by
      rw [mul_comm (schubertPoly n u), divDiff_symm_mul _ _ _ hsymm_rm1, mul_comm,
          divDiff_schubertPoly hr, if_pos hur]
    have h3 : divDiff r (schubertPoly n u * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ))) =
        schubertPoly n (u * adjTransp r) * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) +
        MvPolynomial.rename (adjTransp r) (schubertPoly n u) := by
      rw [divDiff_mul, divDiff_schubertPoly hr, if_pos hur, hdiv_r_e, mul_one]
    have h4 : (MvPolynomial.X r - MvPolynomial.X (r + 1)) * schubertPoly n (u * adjTransp r) =
        schubertPoly n u - MvPolynomial.rename (adjTransp r) (schubertPoly n u) := by
      have := divDiff_fund r (schubertPoly n u)
      rw [divDiff_schubertPoly hr, if_pos hur] at this
      exact this
    have h5 : (∑ a ∈ Finset.range (r + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) +
        (∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ)) -
        (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
        (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) -
        (MvPolynomial.X r - MvPolynomial.X (r + 1)) := by
      rw [Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ _ r]
      ring
    rw [h1, h2, h3]
    have h6 : schubertPoly n (u * adjTransp r) *
        (∑ a ∈ Finset.range (r + 2), (MvPolynomial.X a : MvPolynomial ℕ ℤ) +
          ∑ a ∈ Finset.range r, (MvPolynomial.X a : MvPolynomial ℕ ℤ) -
          ∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
        schubertPoly n (u * adjTransp r) *
          (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ) -
            (MvPolynomial.X r - MvPolynomial.X (r + 1))) := congrArg (schubertPoly n (u * adjTransp r) * ·) h5
    have h7 : MvPolynomial.rename (adjTransp r) (schubertPoly n u) =
        schubertPoly n u - (MvPolynomial.X r - MvPolynomial.X (r + 1)) * schubertPoly n (u * adjTransp r) := by
      rw [h4]; ring
    rw [h7]
    calc
      schubertPoly n (u * adjTransp r) * ∑ a ∈ Finset.range (r + 1), MvPolynomial.X a
          = schubertPoly n (u * adjTransp r) *
              (∑ a ∈ Finset.range (r + 1), MvPolynomial.X a - (MvPolynomial.X r - MvPolynomial.X (r + 1))) +
            (MvPolynomial.X r - MvPolynomial.X (r + 1)) * schubertPoly n (u * adjTransp r) := by ring
      _ = schubertPoly n (u * adjTransp r) *
            (∑ a ∈ Finset.range (r + 2), MvPolynomial.X a + ∑ a ∈ Finset.range r, MvPolynomial.X a -
              ∑ a ∈ Finset.range (r + 1), MvPolynomial.X a) +
          (MvPolynomial.X r - MvPolynomial.X (r + 1)) * schubertPoly n (u * adjTransp r) := by rw [← h6]
      _ = _ := by ring
  rw [hmac, hmonk_rp1, hmonk_rm1, hmonk_r]
  -- Now compare divDiff r (monkRHS n (r+2) u) + divDiff r (monkRHS n r u) - divDiff r (monkRHS n (r+1) u) + S_u
  -- with monkRHS n (r+1) (u * s_r).
  let T (a b : ℕ) : MvPolynomial ℕ ℤ :=
    if invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 then
      divDiff r (schubertPoly (n + 1) (u * Equiv.swap a b))
    else 0
  let U (a b : ℕ) : MvPolynomial ℕ ℤ :=
    if invCount (n + 1) (u * adjTransp r * Equiv.swap a b) = invCount n (u * adjTransp r) + 1 then
      schubertPoly (n + 1) (u * adjTransp r * Equiv.swap a b)
    else 0
  have hdiv_rhs : ∀ k, divDiff r (monkRHS n k u) = ∑ b ∈ Finset.Ico k (n + 1), ∑ a ∈ Finset.range k, T a b := by
    intro k
    unfold monkRHS
    rw [divDiff_sum]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [divDiff_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    by_cases h : invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 <;> simp [T, h, divDiff_zero]
  rw [hdiv_rhs (r + 2), hdiv_rhs r, hdiv_rhs (r + 1)]
  -- Split each sum into the 4 quadrants:
  -- A = (a < r, b ≥ r + 2)
  -- B = (a = r, b ≥ r + 2)
  -- C = (a = r + 1, b ≥ r + 2)
  -- D = (a < r, b = r)
  -- E = (a < r, b = r + 1)
  -- F = (a = r, b = r + 1)
  have hIco_r : Finset.Ico r (n + 1) = insert r (insert (r + 1) (Finset.Ico (r + 2) (n + 1))) := by
    ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hIco_r1 : Finset.Ico (r + 1) (n + 1) = insert (r + 1) (Finset.Ico (r + 2) (n + 1)) := by
    ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hsum_rp2 : ∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range (r + 2), T a b =
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, T a b) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), T r b) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), T (r + 1) b) := by
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
  have hsum_r : ∑ b ∈ Finset.Ico r (n + 1), ∑ a ∈ Finset.range r, T a b =
      (∑ a ∈ Finset.range r, T a r) +
      (∑ a ∈ Finset.range r, T a (r + 1)) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, T a b) := by
    rw [hIco_r, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have hsum_r1 : ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1), T a b =
      (∑ a ∈ Finset.range r, T a (r + 1)) + T r (r + 1) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, T a b) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), T r b) := by
    rw [hIco_r1, Finset.sum_insert (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    ring
  have hTrr1 : T r (r + 1) = 0 := by
    simp only [T]
    have hfalse : ¬ (invCount (n + 1) (u * Equiv.swap r (r + 1)) = invCount n u + 1) := by
      rw [invCount_swap_lt hu (by omega) (by omega)]
      omega
    rw [if_neg hfalse]
  rw [hsum_rp2, hsum_r, hsum_r1, hTrr1]
  have hcomb :
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, T a b) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), T r b) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), T (r + 1) b) +
      ((∑ a ∈ Finset.range r, T a r) + (∑ a ∈ Finset.range r, T a (r + 1)) +
        (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, T a b)) -
      ((∑ a ∈ Finset.range r, T a (r + 1)) + 0 +
        (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, T a b) +
        (∑ b ∈ Finset.Ico (r + 2) (n + 1), T r b)) +
      schubertPoly n u =
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, T a b) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), T (r + 1) b) +
      (∑ a ∈ Finset.range r, T a r) +
      schubertPoly n u := by ring
  rw [hcomb]
  -- Split target monkRHS n (r+1) (u * adjTransp r) into the same 4 pieces:
  have htarget : monkRHS n (r + 1) (u * adjTransp r) =
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, U a b) +
      (∑ b ∈ Finset.Ico (r + 2) (n + 1), U r b) +
      (∑ a ∈ Finset.range r, U a (r + 1)) +
      U r (r + 1) := by
    unfold monkRHS
    change ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1), U a b = _
    rw [hIco_r1, Finset.sum_insert (by simp)]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    ring
  rw [htarget]
  -- Now match each of the 4 pieces!
  have hinv_u : invCount n (u * adjTransp r) + 1 = invCount n u := (invCount_mul_adjTransp hr).2 hur
  have hU_rr1 : schubertPoly n u = U r (r + 1) := by
    simp only [U]
    have hmul : u * adjTransp r * Equiv.swap r (r + 1) = u := by
      ext x; simp [Equiv.Perm.mul_apply, adjTransp]
    rw [hmul, invCount_succ_of_fixesGe hu, hinv_u, if_pos rfl, schubertPoly_stab n u hu]
  have hTU : ∀ a b, a < b → b < n + 1 →
      (a < r ∧ r + 2 ≤ b) ∨ (a = r + 1 ∧ r + 2 ≤ b) ∨ (a < r ∧ b = r) →
      T a b = U (adjTransp r a) (adjTransp r b) := by
    intro a b hab hbn hcase
    set a' := adjTransp r a
    set b' := adjTransp r b
    have hconj : u * Equiv.swap a b * adjTransp r = u * adjTransp r * Equiv.swap a' b' := by
      ext x
      simp only [Equiv.Perm.mul_apply, a', b']
      congr 1
      have hs : ∀ y, adjTransp r (adjTransp r y) = y := fun y => by simp [adjTransp]
      set y := adjTransp r x
      have hx : x = adjTransp r y := (hs x).symm
      rw [hx]
      by_cases h1 : y = a
      · subst h1; simp [Equiv.swap_apply_left, hs]
      · by_cases h2 : y = b
        · subst h2; simp [Equiv.swap_apply_right, hs]
        · have h1' : adjTransp r y ≠ adjTransp r a := fun h => h1 ((adjTransp r).injective h)
          have h2' : adjTransp r y ≠ adjTransp r b := fun h => h2 ((adjTransp r).injective h)
          simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2', hs]
    have hinv_eq : invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 ∧
        (u * Equiv.swap a b) (r + 1) < (u * Equiv.swap a b) r ↔
        invCount (n + 1) (u * adjTransp r * Equiv.swap a' b') = invCount n (u * adjTransp r) + 1 := by
      have hstep1 := invCount_mul_adjTransp (n := n + 1) (i := r) (w := u * Equiv.swap a b) (by omega)
      rw [hconj] at hstep1
      constructor
      · rintro ⟨h1, h2⟩; have := hstep1.2 h2; omega
      · intro h3
        have hdesc : (u * Equiv.swap a b) (r + 1) < (u * Equiv.swap a b) r := by
          by_contra h
          have hasc : (u * Equiv.swap a b) r < (u * Equiv.swap a b) (r + 1) :=
            lt_of_le_of_ne (Nat.le_of_not_lt h) (fun h' => by have := (u * Equiv.swap a b).injective h'; omega)
          rcases hcase with ⟨h1, h2⟩ | ⟨rfl, h2⟩ | ⟨h1, hbr⟩
          · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by omega : r ≠ a) (by omega : r ≠ b),
              Equiv.swap_apply_of_ne_of_ne (by omega : r + 1 ≠ a) (by omega : r + 1 ≠ b)] at hasc
            omega
          · rw [invCount_swap_lt (fixesGe_mul hu (fixesGe_adjTransp hr)) (by simp [a', b', adjTransp, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1)]; omega) (by simp [b', adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1)]; omega)] at h3
            have hno := h3.2 (r + 1) (by simp [a', adjTransp, Equiv.swap_apply_right]) (by simp [b', adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1)]; omega)
            simp only [a', b', Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1),
              Equiv.swap_apply_of_ne_of_ne (by omega : r ≠ r + 1) (by omega : r ≠ b)] at h3 hno hasc
            omega
          · subst b
            rw [invCount_swap_lt (fixesGe_mul hu (fixesGe_adjTransp hr)) (by simp [a', b', adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1)]; omega) (by simp [b', adjTransp, Equiv.swap_apply_left]; omega)] at h3
            have hno := h3.2 r (by simp [a', adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1)]; omega) (by simp [b', adjTransp, Equiv.swap_apply_left])
            simp only [a', b', Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1),
              Equiv.swap_apply_of_ne_of_ne (by omega : r + 1 ≠ a) (by omega : r + 1 ≠ r)] at h3 hno hasc
            omega
        have := hstep1.2 hdesc
        exact ⟨by omega, hdesc⟩
    simp only [T, U]
    by_cases hcond : invCount (n + 1) (u * adjTransp r * Equiv.swap a' b') = invCount n (u * adjTransp r) + 1
    · have ⟨h1, h2⟩ := hinv_eq.mpr hcond
      rw [if_pos h1, if_pos hcond, divDiff_schubertPoly (by omega), if_pos h2, hconj]
    · rw [if_neg hcond]
      by_cases h1 : invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1
      · have h2 : ¬ ((u * Equiv.swap a b) (r + 1) < (u * Equiv.swap a b) r) := fun h => hcond (hinv_eq.mp ⟨h1, h⟩)
        rw [if_pos h1, divDiff_schubertPoly (by omega), if_neg h2]
      · rw [if_neg h1]
  have hp1 : ∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, T a b =
      ∑ b ∈ Finset.Ico (r + 2) (n + 1), ∑ a ∈ Finset.range r, U a b := by
    refine Finset.sum_congr rfl ?_; intro b hb
    refine Finset.sum_congr rfl ?_; intro a ha
    rw [Finset.mem_Ico] at hb; rw [Finset.mem_range] at ha
    have := hTU a b (by omega) hb.2 (Or.inl ⟨ha, hb.1⟩)
    simpa [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1),
      Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1)] using this
  have hp2 : ∑ b ∈ Finset.Ico (r + 2) (n + 1), T (r + 1) b =
      ∑ b ∈ Finset.Ico (r + 2) (n + 1), U r b := by
    refine Finset.sum_congr rfl ?_; intro b hb
    rw [Finset.mem_Ico] at hb
    have := hTU (r + 1) b (by omega) hb.2 (Or.inr (Or.inl ⟨rfl, hb.1⟩))
    simpa [adjTransp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by omega : b ≠ r) (by omega : b ≠ r + 1)] using this
  have hp3 : ∑ a ∈ Finset.range r, T a r = ∑ a ∈ Finset.range r, U a (r + 1) := by
    refine Finset.sum_congr rfl ?_; intro a ha
    rw [Finset.mem_range] at ha
    have := hTU a r ha (by omega) (Or.inr (Or.inr ⟨ha, rfl⟩))
    simpa [adjTransp, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by omega : a ≠ r) (by omega : a ≠ r + 1)] using this
  rw [hp1, hp2, hp3, hU_rr1]

private lemma monk_rule_all (n : ℕ) :
    ∀ (d : ℕ) (u : Equiv.Perm ℕ), FixesGe n u → n * (n - 1) / 2 - invCount n u = d →
      ∀ r < n,
        schubertPoly n u * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
          monkRHS n (r + 1) u := by
  intro d
  induction d with
  | zero =>
    intro u hu hd r hr
    have hmax : invCount n u = n * (n - 1) / 2 := by have := invCount_le n u; omega
    have hdesc := invCount_eq_max_iff.mp hmax
    have hu_eq : u = w0 n := by
      ext k
      by_cases hkn : k < n
      · have hle : ∀ j < n, u j ≤ n - 1 - j := by
          intro j; induction j with
          | zero => intro hj; have := fixesGe_lt hu hj; omega
          | succ m ihm => intro hm; have := ihm (by omega); have := hdesc m hm; omega
        have hdown : ∀ m < n, m ≤ u (n - 1 - m) := by
          intro m; induction m with
          | zero => intro _; omega
          | succ j ihj =>
            intro hj
            have h1 := ihj (by omega)
            have h2 := hdesc (n - 1 - (j + 1)) (by omega)
            have h3 : n - 1 - (j + 1) + 1 = n - 1 - j := by omega
            rw [h3] at h2; omega
        have hge := hdown (n - 1 - k) (by omega)
        have hkk : n - 1 - (n - 1 - k) = k := by omega
        rw [hkk] at hge
        have hle' := hle k hkn
        simp [w0, hkn]; omega
      · simp [w0, hkn, hu k (by omega)]
    rw [hu_eq]
    exact monk_rule_w0 n r hr
  | succ d ih =>
    intro u hu hd r hr
    have hnotmax : invCount n u ≠ n * (n - 1) / 2 := by omega
    have hnotdesc : ¬ ∀ i, i + 1 < n → u (i + 1) < u i := fun h => hnotmax (invCount_eq_max_iff.mpr h)
    push_neg at hnotdesc
    rcases hnotdesc with ⟨i, hi, hle⟩
    have hui : u i < u (i + 1) := lt_of_le_of_ne hle (fun h => by have := u.injective h; omega)
    set v := u * adjTransp i
    have hv_fix : FixesGe n v := fixesGe_mul hu (fixesGe_adjTransp hi)
    have hvd : n * (n - 1) / 2 - invCount n v = d := by
      have h1 : invCount n v = invCount n u + 1 := (invCount_mul_adjTransp (w := u) hi).1 hui
      have h2 := invCount_le n v
      omega
    have hvu : v * adjTransp i = u := by ext x; simp [v, Equiv.Perm.mul_apply, adjTransp]
    have hvi : v (i + 1) < v i := by
      simp [v, Equiv.Perm.mul_apply, adjTransp, Equiv.swap_apply_left, Equiv.swap_apply_right, hui]
    rw [← hvu]
    by_cases hir : i = r
    · subst hir
      have hrm1 : schubertPoly n v * (∑ a ∈ Finset.range i, (MvPolynomial.X a : MvPolynomial ℕ ℤ)) = monkRHS n i v := by
        cases i with
        | zero => simp [monkRHS]
        | succ k => exact ih v hv_fix hvd k (by omega)
      exact monk_rule_step_eq hv_fix hi hvi (ih v hv_fix hvd i (by omega)) (ih v hv_fix hvd (i + 1) hi) hrm1
    · exact monk_rule_step_ne hv_fix hr hi hir hvi (ih v hv_fix hvd r hr)

private lemma part5 (n r : ℕ) (u : Equiv.Perm ℕ) (hu : FixesGe n u) (hr : r < n) :
    schubertPoly n u * (∑ a ∈ Finset.range (r + 1), (MvPolynomial.X a : MvPolynomial ℕ ℤ)) =
      ∑ b ∈ Finset.Ico (r + 1) (n + 1), ∑ a ∈ Finset.range (r + 1),
        if invCount (n + 1) (u * Equiv.swap a b) = invCount n u + 1 then
          schubertPoly (n + 1) (u * Equiv.swap a b)
        else 0 :=
  monk_rule_all n (n * (n - 1) / 2 - invCount n u) u hu rfl r hr

/-! ### Part 4 (continued): Exact Schubert polynomials for `stdCoxeterDesc` and `stdCoxeterAsc` -/

private lemma stdCoxeterDesc_apply :
    ∀ (n : ℕ) (hn : 1 ≤ n) (k : ℕ),
      stdCoxeterDesc n k =
        if k = 0 then n - 1
        else if k < n then k - 1
        else k := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    intro k; simp [stdCoxeterDesc]
    split_ifs <;> omega
  | succ m ih =>
    intro k
    have hstep : stdCoxeterDesc (m + 2) = adjTransp m * stdCoxeterDesc (m + 1) := by
      unfold stdCoxeterDesc
      rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
          List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, one_mul]
      -- foldr (fun k acc => acc * adjTransp k) (adjTransp m) (range m) = adjTransp m * foldr ... 1 (range m)
      have hfoldr_mul : ∀ (L : List ℕ) (acc : Equiv.Perm ℕ),
          L.foldr (fun j a => a * adjTransp j) acc = acc * L.foldr (fun j a => a * adjTransp j) 1 := by
        intro L; induction L with
        | nil => intro acc; simp
        | cons x xs ihL => intro acc; simp only [List.foldr_cons]; rw [ihL acc, ihL 1, one_mul, mul_assoc]
      exact hfoldr_mul (List.range m) (adjTransp m)
    rw [hstep, Equiv.Perm.mul_apply, ih (by omega)]
    by_cases hk0 : k = 0
    · subst hk0; simp [adjTransp, Equiv.swap_apply_left]
    · by_cases hkm : k < m + 1
      · simp [hk0, hkm, show k < m + 2 by omega, adjTransp,
          Equiv.swap_apply_of_ne_of_ne (by omega : k - 1 ≠ m) (by omega : k - 1 ≠ m + 1)]
      · by_cases hke : k = m + 1
        · subst hke; simp [adjTransp, Equiv.swap_apply_right]
        · simp [hk0, hkm, show ¬ k < m + 2 by omega, adjTransp,
            Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ m) hke]

private lemma schubertPoly_stdCoxeterDesc (n : ℕ) (hn : 1 ≤ n) :
    schubertPoly n (stdCoxeterDesc n) = (MvPolynomial.X 0 : MvPolynomial ℕ ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero => simp [stdCoxeterDesc, schubertPoly_one]
  | succ m ih =>
    have hfix : FixesGe (m + 1) (stdCoxeterDesc (m + 1)) := (part3 (m + 1) _ (by omega) (isCoxeterElement_stdCoxeterDesc _)).1
    have hmonk := part5 (m + 1) 0 (stdCoxeterDesc (m + 1)) hfix (by omega)
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at hmonk
    rw [ih (by omega)] at hmonk
    have hIco : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext b; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)] at hmonk
    have hzero : ∑ b ∈ Finset.Ico 1 (m + 1),
        (if invCount (m + 2) (stdCoxeterDesc (m + 1) * Equiv.swap 0 b) = invCount (m + 1) (stdCoxeterDesc (m + 1)) + 1 then
          schubertPoly (m + 2) (stdCoxeterDesc (m + 1) * Equiv.swap 0 b)
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro b hb
      rw [Finset.mem_Ico] at hb
      have hfalse : ¬ (invCount (m + 2) (stdCoxeterDesc (m + 1) * Equiv.swap 0 b) = invCount (m + 1) (stdCoxeterDesc (m + 1)) + 1) := by
        rw [invCount_swap_lt hfix (by omega) (by omega)]
        rw [stdCoxeterDesc_apply (m + 1) (by omega) 0, stdCoxeterDesc_apply (m + 1) (by omega) b]
        simp [show b ≠ 0 by omega, hb.2]; omega
      rw [if_neg hfalse]
    rw [hzero, add_zero] at hmonk
    have htrue : invCount (m + 2) (stdCoxeterDesc (m + 1) * Equiv.swap 0 (m + 1)) = invCount (m + 1) (stdCoxeterDesc (m + 1)) + 1 := by
      rw [invCount_swap_lt hfix (by omega) (by omega)]
      rw [stdCoxeterDesc_apply (m + 1) (by omega) 0, stdCoxeterDesc_apply (m + 1) (by omega) (m + 1)]
      refine ⟨by simp, ?_⟩
      intro c hc1 hc2
      rw [stdCoxeterDesc_apply (m + 1) (by omega) c]
      simp [show c ≠ 0 by omega, hc2]; omega
    rw [if_pos htrue] at hmonk
    have hperm : stdCoxeterDesc (m + 1) * Equiv.swap 0 (m + 1) = stdCoxeterDesc (m + 2) := by
      ext k
      rw [Equiv.Perm.mul_apply, stdCoxeterDesc_apply (m + 2) (by omega) k]
      by_cases hk0 : k = 0
      · subst hk0; rw [Equiv.swap_apply_left, stdCoxeterDesc_apply (m + 1) (by omega)]; simp
      · by_cases hkm : k = m + 1
        · subst hkm; rw [Equiv.swap_apply_right, stdCoxeterDesc_apply (m + 1) (by omega)]; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hk0 hkm, stdCoxeterDesc_apply (m + 1) (by omega)]
          by_cases hlt : k < m + 1
          · simp [hk0, hlt, show k < m + 2 by omega]
          · simp [hk0, hlt, show ¬ k < m + 2 by omega]
    rw [hperm] at hmonk
    rw [← hmonk]
    simp only [Nat.succ_sub_one, pow_succ]

private lemma stdCoxeterAsc_apply :
    ∀ (n : ℕ) (hn : 1 ≤ n) (k : ℕ),
      stdCoxeterAsc n k =
        if k < n - 1 then k + 1
        else if k = n - 1 then 0
        else k := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero =>
    intro k; simp [stdCoxeterAsc]
  | succ m ih =>
    intro k
    have hstep : stdCoxeterAsc (m + 2) = stdCoxeterAsc (m + 1) * adjTransp m := by
      unfold stdCoxeterAsc
      rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
          List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep, Equiv.Perm.mul_apply, ih (by omega)]
    by_cases hkm : k < m
    · rw [adjTransp, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp [hkm, show k < m + 1 by omega]
    · by_cases hke : k = m
      · subst hke; rw [adjTransp, Equiv.swap_apply_left]; simp
      · by_cases hke1 : k = m + 1
        · subst hke1; rw [adjTransp, Equiv.swap_apply_right]; simp
        · rw [adjTransp, Equiv.swap_apply_of_ne_of_ne hke hke1]
          simp [hkm, hke, hke1, show ¬ k < m + 1 by omega]

private lemma schubertPoly_stdCoxeterAsc (n : ℕ) (hn : 1 ≤ n) :
    schubertPoly n (stdCoxeterAsc n) =
      ∏ k ∈ Finset.range (n - 1), (MvPolynomial.X k : MvPolynomial ℕ ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  have hshift : ∀ (d : ℕ) (w : Equiv.Perm ℕ), FixesGe m w → m * (m - 1) / 2 - invCount m w = d →
      schubertPoly (m + 1) (stdCoxeterAsc (m + 1) * w) =
        (∏ k ∈ Finset.range m, (MvPolynomial.X k : MvPolynomial ℕ ℤ)) * schubertPoly m w := by
    intro d
    induction d with
    | zero =>
      intro w hw hd
      have hmax : invCount m w = m * (m - 1) / 2 := by have := invCount_le m w; omega
      have hdesc := invCount_eq_max_iff.mp hmax
      have hw_eq : w = w0 m := by
        ext k
        by_cases hkm : k < m
        · have hle : ∀ j < m, w j ≤ m - 1 - j := by
            intro j; induction j with
            | zero => intro hj; have := fixesGe_lt hw hj; omega
            | succ r ihr => intro hr; have := ihr (by omega); have := hdesc r hr; omega
          have hdown : ∀ r < m, r ≤ w (m - 1 - r) := by
            intro r; induction r with
            | zero => intro _; omega
            | succ j ihj =>
              intro hj
              have h1 := ihj (by omega)
              have h2 := hdesc (m - 1 - (j + 1)) (by omega)
              have h3 : m - 1 - (j + 1) + 1 = m - 1 - j := by omega
              rw [h3] at h2; omega
          have hge := hdown (m - 1 - k) (by omega)
          have hkk : m - 1 - (m - 1 - k) = k := by omega
          rw [hkk] at hge
          have hle' := hle k hkm
          simp [w0, hkm]; omega
        · simp [w0, hkm, hw k (by omega)]
      rw [hw_eq, schubertPoly_w0]
      have hprod_w0 : stdCoxeterAsc (m + 1) * w0 m = w0 (m + 1) := by
        ext k
        rw [Equiv.Perm.mul_apply, stdCoxeterAsc_apply (m + 1) (by omega)]
        simp only [w0, Nat.add_sub_cancel]
        by_cases hkm : k < m
        · simp [hkm, show m - 1 - k < m by omega, show k ≤ m by omega]; omega
        · by_cases hke : k = m
          · subst hke; simp
          · simp [hkm, hke, show ¬ k ≤ m by omega]
      rw [hprod_w0, schubertPoly_w0, topMonomial, topMonomial]
      rw [Finset.prod_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro k hk
      rw [Finset.mem_range] at hk
      rw [← pow_succ']
      congr 1; omega
    | succ d ih =>
      intro w hw hd
      have hnotmax : invCount m w ≠ m * (m - 1) / 2 := by omega
      have hnotdesc : ¬ ∀ i, i + 1 < m → w (i + 1) < w i := fun h => hnotmax (invCount_eq_max_iff.mpr h)
      push_neg at hnotdesc
      rcases hnotdesc with ⟨i, hi, hle⟩
      have hwi : w i < w (i + 1) := lt_of_le_of_ne hle (fun h => by have := w.injective h; omega)
      have hasc : (stdCoxeterAsc (m + 1) * w) i < (stdCoxeterAsc (m + 1) * w) (i + 1) := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            stdCoxeterAsc_apply (m + 1) (by omega), stdCoxeterAsc_apply (m + 1) (by omega)]
        have h1 : w i < m := fixesGe_lt hw (by omega)
        have h2 : w (i + 1) < m := fixesGe_lt hw hi
        simp [h1, h2, hwi]
      rw [schubertPoly_ascent (n := m + 1) (by omega) hasc,
          schubertPoly_ascent (n := m) hi hwi, mul_assoc]
      have hsymm : MvPolynomial.rename (adjTransp i) (∏ k ∈ Finset.range m, (MvPolynomial.X k : MvPolynomial ℕ ℤ)) =
          ∏ k ∈ Finset.range m, (MvPolynomial.X k : MvPolynomial ℕ ℤ) := by
        rw [map_prod]
        refine Finset.prod_bij (fun k _ => adjTransp i k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk ⊢; exact fixesGe_lt (fixesGe_adjTransp hi) hk
        · intro k1 _ k2 _ h; exact (adjTransp i).injective h
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨adjTransp i k, Finset.mem_range.mpr (fixesGe_lt (fixesGe_adjTransp hi) hk), by simp [adjTransp]⟩
        · intro k _; simp [MvPolynomial.rename_X]
      rw [ih (w * adjTransp i) (fixesGe_mul hw (fixesGe_adjTransp hi)) (by
        have := (invCount_mul_adjTransp (w := w) hi).1 hwi
        have := invCount_le m (w * adjTransp i); omega),
        divDiff_symm_mul _ _ _ hsymm]
  have h := hshift (m * (m - 1) / 2 - invCount m 1) 1 (fun _ _ => rfl) rfl
  rw [mul_one, schubertPoly_one, mul_one] at h
  exact h

/-! ### Part 6: Explicit nonnegative combinatorial rule for S_u * S_{c_-} via saturated 0-Monk chains -/

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (f : α → List β) :
    ∀ L : List α, (L.flatMap f).sum = (L.map (fun x => (f x).sum)).sum
  | [] => by simp
  | x :: xs => by simp [List.flatMap_cons, List.sum_append, list_sum_flatMap f xs]

private lemma part6_aux :
    ∀ (k m : ℕ) (u : Equiv.Perm ℕ), 1 ≤ m → FixesGe m u →
      schubertPoly m u * (MvPolynomial.X 0 : MvPolynomial ℕ ℤ) ^ k =
        ((monk0Chains k m u).map (fun w => schubertPoly (m + k) w)).sum := by
  intro k
  induction k with
  | zero =>
    intro m u _ _
    simp [monk0Chains]
  | succ k ih =>
    intro m u hm hu
    rw [pow_succ', ← mul_assoc]
    have hmonk := part5 m 0 u hu (by omega)
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at hmonk
    rw [hmonk, Finset.sum_mul]
    simp only [monk0Chains, List.map_flatMap, list_sum_flatMap]
    -- Convert list sum over (((List.range m).map (· + 1)).filter ...) to Finset.Ico 1 (m + 1)
    have hlist_nodup : ((List.range m).map (· + 1)).Nodup :=
      (List.nodup_range).map (fun _ _ h => by omega)
    have hlist_toFinset : (((List.range m).map (· + 1)).filter (fun b =>
        decide (invCount (m + 1) (u * Equiv.swap 0 b) = invCount m u + 1))).toFinset =
        (Finset.Ico 1 (m + 1)).filter (fun b =>
          invCount (m + 1) (u * Equiv.swap 0 b) = invCount m u + 1) := by
      ext b
      simp only [List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
        decide_eq_true_eq, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hinv⟩; exact ⟨⟨by omega, by omega⟩, hinv⟩
      · rintro ⟨⟨h1, h2⟩, hinv⟩; exact ⟨⟨b - 1, by omega, by omega⟩, hinv⟩
    have hnodup_filt : (((List.range m).map (· + 1)).filter (fun b =>
        decide (invCount (m + 1) (u * Equiv.swap 0 b) = invCount m u + 1))).Nodup :=
      hlist_nodup.filter _
    rw [← List.sum_toFinset _ hnodup_filt, hlist_toFinset, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro b hb
    rw [Finset.mem_Ico] at hb
    split_ifs with hinv
    · have hfix_b : FixesGe (m + 1) (u * Equiv.swap 0 b) := by
        refine fixesGe_mul (fixesGe_mono (by omega) hu) ?_
        intro x hx
        rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      have hih := ih (m + 1) (u * Equiv.swap 0 b) (by omega) hfix_b
      rw [hih]
      have hadd : m + 1 + k = m + (k + 1) := by omega
      rw [hadd]
    · simp

end OMA.P_mo_481281

theorem OMA.solution : type_of% @OMA.S_mo_481281.main := by
  refine ⟨OMA.P_mo_481281.divDiff_fund,
    OMA.P_mo_481281.divDiff_sq_zero,
    fun i j f hij => OMA.P_mo_481281.divDiff_comm i j f hij,
    OMA.P_mo_481281.divDiff_braid,
    OMA.P_mo_481281.divDiff_mul,
    OMA.P_mo_481281.schubertPoly_stab,
    fun n i w _ hi => OMA.P_mo_481281.divDiff_schubertPoly hi,
    OMA.P_mo_481281.schubertPoly_one,
    OMA.P_mo_481281.part3,
    fun n hn => ⟨OMA.P_mo_481281.isCoxeterElement_stdCoxeterDesc n, OMA.P_mo_481281.schubertPoly_stdCoxeterDesc n hn⟩,
    fun n hn => ⟨OMA.P_mo_481281.isCoxeterElement_stdCoxeterAsc n, OMA.P_mo_481281.schubertPoly_stdCoxeterAsc n hn⟩,
    OMA.P_mo_481281.part5,
    fun m n u hm hn hu => by
      rw [OMA.P_mo_481281.schubertPoly_stdCoxeterDesc n hn]
      exact OMA.P_mo_481281.part6_aux (n - 1) m u hm hu⟩

