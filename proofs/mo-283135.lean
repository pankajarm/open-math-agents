import OMAStatements.S_mo_283135

namespace OMA.S_mo_283135

-- ============================================================================
-- Section 1: Vinberg-Kac quadratic form identity and Part (1)
-- ============================================================================

private lemma symmForm_decomp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hsym : IsSymmetrizable A d) (u x : Fin n → ℚ) (hu : ∀ i, 0 < u i) :
    symmForm A d x =
      (∑ i : Fin n, (d i : ℚ) * (∑ j : Fin n, (A i j : ℚ) * u j) * (x i ^ 2 / u i)) +
      (1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n,
        (-((d i * A i j : ℤ) : ℚ)) * u i * u j * (x i / u i - x j / u j) ^ 2 := by
  have hu_ne : ∀ i, u i ≠ 0 := fun i => ne_of_gt (hu i)
  have h1 : ∑ i : Fin n, ∑ j : Fin n,
      (-((d i * A i j : ℤ) : ℚ)) * u i * u j * (x i / u i - x j / u j) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, -((d i * A i j : ℤ) : ℚ) * (u j / u i) * x i ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, 2 * ((d i * A i j : ℤ) : ℚ) * x i * x j) +
      (∑ i : Fin n, ∑ j : Fin n, -((d i * A i j : ℤ) : ℚ) * (u i / u j) * x j ^ 2) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hi := hu_ne i
    have hj := hu_ne j
    have h1i : u i * (u i)⁻¹ = 1 := mul_inv_cancel₀ hi
    have h1j : u j * (u j)⁻¹ = 1 := mul_inv_cancel₀ hj
    set c : ℚ := ((d i * A i j : ℤ) : ℚ)
    simp only [div_eq_mul_inv]
    calc -c * u i * u j * (x i * (u i)⁻¹ - x j * (u j)⁻¹) ^ 2
        = -c * (u i * (u i)⁻¹) * (u j * (u i)⁻¹) * x i ^ 2 +
          2 * c * (u i * (u i)⁻¹) * (u j * (u j)⁻¹) * x i * x j +
          -c * (u j * (u j)⁻¹) * (u i * (u j)⁻¹) * x j ^ 2 := by ring
      _ = -c * (u j * (u i)⁻¹) * x i ^ 2 + 2 * c * x i * x j + -c * (u i * (u j)⁻¹) * x j ^ 2 := by
          rw [h1i, h1j]; ring
  have hswap : (∑ i : Fin n, ∑ j : Fin n, -((d i * A i j : ℤ) : ℚ) * (u i / u j) * x j ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, -((d i * A i j : ℤ) : ℚ) * (u j / u i) * x i ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have h := congrArg (Int.cast (R := ℚ)) (hsym.2 j i)
    simp only [Int.cast_mul] at h ⊢
    rw [h]
  have hfirst : (∑ i : Fin n, (d i : ℚ) * (∑ j : Fin n, (A i j : ℚ) * u j) * (x i ^ 2 / u i)) =
      ∑ i : Fin n, ∑ j : Fin n, ((d i * A i j : ℤ) : ℚ) * (u j / u i) * x i ^ 2 := by
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    push_cast
    simp only [div_eq_mul_inv]
    ring
  have hneg : (∑ i : Fin n, ∑ j : Fin n, -((d i * A i j : ℤ) : ℚ) * (u j / u i) * x i ^ 2) =
      -(∑ i : Fin n, ∑ j : Fin n, ((d i * A i j : ℤ) : ℚ) * (u j / u i) * x i ^ 2) := by
    simp only [neg_mul, Finset.sum_neg_distrib]
  have htwo : (∑ i : Fin n, ∑ j : Fin n, 2 * ((d i * A i j : ℤ) : ℚ) * x i * x j) =
      2 * symmForm A d x := by
    simp only [symmForm, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  rw [h1, hswap, hfirst, hneg, htwo]
  ring

private lemma quad_diff_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hgcm : IsGCM A) (hsym : IsSymmetrizable A d) (u x : Fin n → ℚ) (hu : ∀ i, 0 < u i)
    (i j : Fin n) :
    0 ≤ (-((d i * A i j : ℤ) : ℚ)) * u i * u j * (x i / u i - x j / u j) ^ 2 := by
  by_cases hij : i = j
  · subst hij; simp
  · have hA : (A i j : ℚ) ≤ 0 := by exact_mod_cast (hgcm.2.1 i j hij)
    have hd : (0 : ℚ) < (d i : ℚ) := by exact_mod_cast (hsym.1 i)
    have hcoeff : 0 ≤ -((d i * A i j : ℤ) : ℚ) := by
      push_cast
      rw [neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) hA
    have hui : 0 ≤ u i := le_of_lt (hu i)
    have huj : 0 ≤ u j := le_of_lt (hu j)
    have hsq : 0 ≤ (x i / u i - x j / u j) ^ 2 := sq_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg hcoeff hui) huj) hsq

private lemma symmForm_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (x : Fin n → ℚ) :
    symmForm A d x = ∑ i : Fin n, (d i : ℚ) * x i * (∑ j : Fin n, (A i j : ℚ) * x j) := by
  simp only [symmForm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  push_cast
  ring

private lemma part1 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hn : 0 < n) (hgcm : IsGCM A) (hsym : IsSymmetrizable A d) :
    (IsFiniteGCM A → ∀ x : Fin n → ℚ, (∃ i : Fin n, x i ≠ 0) → 0 < symmForm A d x) ∧
    (IsAffineGCM A → IsIndecomposable A →
      (∀ x : Fin n → ℚ, 0 ≤ symmForm A d x) ∧
      ∃ u : Fin n → ℚ, (∀ i : Fin n, 0 < u i) ∧
        (∀ x : Fin n → ℚ, symmForm A d x = 0 ↔ ∃ c : ℚ, ∀ i : Fin n, x i = c * u i) ∧
        (∀ x : Fin n → ℚ, (∀ i : Fin n, ∑ j : Fin n, (A i j : ℚ) * x j = 0) ↔
          ∃ c : ℚ, ∀ i : Fin n, x i = c * u i)) ∧
    (IsIndefiniteGCM A → ∃ x : Fin n → ℚ, symmForm A d x < 0) ∧
    ¬ (IsFiniteGCM A ∧ IsAffineGCM A) ∧
    ¬ (IsFiniteGCM A ∧ IsIndefiniteGCM A) ∧
    ¬ (IsAffineGCM A ∧ IsIndefiniteGCM A) := by
  have hfin : IsFiniteGCM A → ∀ x : Fin n → ℚ, (∃ i : Fin n, x i ≠ 0) → 0 < symmForm A d x := by
    rintro ⟨u, hu, hAu⟩ x ⟨i₀, hi₀⟩
    rw [symmForm_decomp A d hsym u x hu]
    have h2 : 0 ≤ (1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n,
        (-((d i * A i j : ℤ) : ℚ)) * u i * u j * (x i / u i - x j / u j) ^ 2 :=
      mul_nonneg (div_nonneg zero_le_one zero_le_two) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => quad_diff_nonneg A d hgcm hsym u x hu i j)
    have h1 : 0 < ∑ i : Fin n, (d i : ℚ) * (∑ j : Fin n, (A i j : ℚ) * u j) * (x i ^ 2 / u i) := by
      apply Finset.sum_pos'
      · intro i _
        have hdi : (0 : ℚ) < (d i : ℚ) := by exact_mod_cast hsym.1 i
        have hsq : 0 ≤ x i ^ 2 / u i := div_nonneg (sq_nonneg _) (le_of_lt (hu i))
        exact mul_nonneg (mul_nonneg (le_of_lt hdi) (le_of_lt (hAu i))) hsq
      · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
        have hdi : (0 : ℚ) < (d i₀ : ℚ) := by exact_mod_cast hsym.1 i₀
        have hsq : 0 < x i₀ ^ 2 / u i₀ := div_pos (sq_pos_of_ne_zero hi₀) (hu i₀)
        exact mul_pos (mul_pos hdi (hAu i₀)) hsq
    exact add_pos_of_pos_of_nonneg h1 h2
  have hindef : IsIndefiniteGCM A → ∃ x : Fin n → ℚ, symmForm A d x < 0 := by
    rintro ⟨u, hu, hAu⟩
    refine ⟨u, ?_⟩
    rw [symmForm_eq_inner]
    have hneg : 0 < ∑ i : Fin n, -((d i : ℚ) * u i * (∑ j : Fin n, (A i j : ℚ) * u j)) := by
      apply Finset.sum_pos
      · intro i _
        have hdi : (0 : ℚ) < (d i : ℚ) := by exact_mod_cast hsym.1 i
        rw [neg_pos]
        exact mul_neg_of_pos_of_neg (mul_pos hdi (hu i)) (hAu i)
      · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [Finset.sum_neg_distrib, neg_pos] at hneg
    exact hneg
  refine ⟨hfin, ?_, hindef, ?_, ?_, ?_⟩
  · -- Affine + Indecomposable
    rintro ⟨u, hu, hAu⟩ hind
    have hform : ∀ x : Fin n → ℚ,
        symmForm A d x = (1 / 2 : ℚ) * ∑ i : Fin n, ∑ j : Fin n,
          (-((d i * A i j : ℤ) : ℚ)) * u i * u j * (x i / u i - x j / u j) ^ 2 := by
      intro x
      rw [symmForm_decomp A d hsym u x hu]
      simp [hAu]
    have hnonneg : ∀ x : Fin n → ℚ, 0 ≤ symmForm A d x := by
      intro x
      rw [hform x]
      exact mul_nonneg (div_nonneg zero_le_one zero_le_two) (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => quad_diff_nonneg A d hgcm hsym u x hu i j)
    have hzero_iff : ∀ x : Fin n → ℚ,
        symmForm A d x = 0 ↔ ∃ c : ℚ, ∀ i : Fin n, x i = c * u i := by
      intro x
      constructor
      · intro hx0
        rw [hform x] at hx0
        have hsum0 : ∑ i : Fin n, ∑ j : Fin n,
            (-((d i * A i j : ℤ) : ℚ)) * u i * u j * (x i / u i - x j / u j) ^ 2 = 0 :=
          (mul_eq_zero.mp hx0).resolve_left (by norm_num)
        have hterm0 : ∀ i j : Fin n,
            (-((d i * A i j : ℤ) : ℚ)) * u i * u j * (x i / u i - x j / u j) ^ 2 = 0 := by
          intro i j
          have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
            Finset.sum_nonneg fun j' _ => quad_diff_nonneg A d hgcm hsym u x hu i' j')).mp
            hsum0 i (Finset.mem_univ i)
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
            quad_diff_nonneg A d hgcm hsym u x hu i j')).mp hi0 j (Finset.mem_univ j)
        let i₀ : Fin n := ⟨0, hn⟩
        let c : ℚ := x i₀ / u i₀
        refine ⟨c, ?_⟩
        let S : Finset (Fin n) := Finset.univ.filter (fun i => x i / u i = c)
        have hSne : S.Nonempty := ⟨i₀, by simp [S, c]⟩
        have hSuniv : S = Finset.univ := by
          by_contra hne
          obtain ⟨i, hiS, j, hjS, hAij⟩ := hind S hSne hne
          have h0 := hterm0 i j
          have hdi : (d i : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hsym.1 i))
          have hAij' : (A i j : ℚ) ≠ 0 := by exact_mod_cast hAij
          have hcoeff_ne : -((d i * A i j : ℤ) : ℚ) ≠ 0 := by
            push_cast
            exact neg_ne_zero.mpr (mul_ne_zero hdi hAij')
          have hsq0 : (x i / u i - x j / u j) ^ 2 = 0 := by
            rcases mul_eq_zero.mp h0 with h | h
            · exfalso
              rcases mul_eq_zero.mp h with h' | h'
              · rcases mul_eq_zero.mp h' with h'' | h''
                · exact hcoeff_ne h''
                · exact ne_of_gt (hu i) h''
              · exact ne_of_gt (hu j) h'
            · exact h
          have heq : x i / u i = x j / u j := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS hjS
          exact hjS (heq.symm.trans hiS)
        intro i
        have hiS : i ∈ S := hSuniv ▸ Finset.mem_univ i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
        have hui := ne_of_gt (hu i)
        rw [← hiS]
        exact (div_mul_cancel₀ (x i) hui).symm
      · rintro ⟨c, hc⟩
        rw [hform x]
        have h0 : ∀ i j, x i / u i - x j / u j = 0 := by
          intro i j
          rw [hc i, hc j, mul_div_cancel_right₀ _ (ne_of_gt (hu i)),
            mul_div_cancel_right₀ _ (ne_of_gt (hu j)), sub_self]
        simp [h0]
    refine ⟨hnonneg, u, hu, hzero_iff, ?_⟩
    intro x
    constructor
    · intro hAx
      rw [← hzero_iff x, symmForm_eq_inner]
      simp [hAx]
    · rintro ⟨c, hc⟩ i
      have heq : ∑ j : Fin n, (A i j : ℚ) * x j = c * ∑ j : Fin n, (A i j : ℚ) * u j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [hc j]; ring
      rw [heq, hAu i, mul_zero]
  · -- ¬ (Finite ∧ Affine)
    rintro ⟨hF, ⟨u, hu, hAu⟩⟩
    have hpos : 0 < symmForm A d u := hfin hF u ⟨⟨0, hn⟩, ne_of_gt (hu ⟨0, hn⟩)⟩
    have h0 : symmForm A d u = 0 := by rw [symmForm_eq_inner]; simp [hAu]
    exact ne_of_gt hpos h0
  · -- ¬ (Finite ∧ Indefinite)
    rintro ⟨hF, hI⟩
    obtain ⟨x, hx⟩ := hindef hI
    have hx_ne : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : symmForm A d x = 0 := by simp [symmForm, hall]
      exact ne_of_lt hx h0
    have hpos := hfin hF x hx_ne
    exact lt_asymm hpos hx
  · -- ¬ (Affine ∧ Indefinite)
    rintro ⟨⟨u, hu, hAu⟩, ⟨v, hv, hAv⟩⟩
    have h1 : ∑ i : Fin n, (d i : ℚ) * v i * (∑ j : Fin n, (A i j : ℚ) * u j) = 0 := by
      simp [hAu]
    have h2 : ∑ i : Fin n, (d i : ℚ) * v i * (∑ j : Fin n, (A i j : ℚ) * u j) =
        ∑ j : Fin n, (d j : ℚ) * u j * (∑ i : Fin n, (A j i : ℚ) * v i) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro i _
      have h := congrArg (Int.cast (R := ℚ)) (hsym.2 i j)
      simp only [Int.cast_mul] at h
      calc (d i : ℚ) * v i * ((A i j : ℚ) * u j)
          = ((d i : ℚ) * (A i j : ℚ)) * (v i * u j) := by ring
        _ = ((d j : ℚ) * (A j i : ℚ)) * (v i * u j) := by rw [h]
        _ = (d j : ℚ) * u j * ((A j i : ℚ) * v i) := by ring
    have h3 : 0 < ∑ j : Fin n, -((d j : ℚ) * u j * (∑ i : Fin n, (A j i : ℚ) * v i)) := by
      apply Finset.sum_pos
      · intro j _
        have hdj : (0 : ℚ) < (d j : ℚ) := by exact_mod_cast hsym.1 j
        rw [neg_pos]
        exact mul_neg_of_pos_of_neg (mul_pos hdj (hu j)) (hAv j)
      · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [Finset.sum_neg_distrib, neg_pos, ← h2, h1] at h3
    exact lt_irrefl 0 h3

-- ============================================================================
-- Section 2: Part (2) — Concrete families
-- ============================================================================

private lemma path_indecomposable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hstep : ∀ i j : Fin n, i.1 + 1 = j.1 → A i j ≠ 0 ∧ A j i ≠ 0) :
    IsIndecomposable A := by
  intro S hSne hSuniv
  have hcompl : (Finset.univ \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hSuniv (Finset.eq_univ_of_forall fun i => hsub (Finset.mem_univ i))
  by_contra hall
  push Not at hall
  have hclosed : ∀ i j : Fin n, i.1 + 1 = j.1 → (i ∈ S ↔ j ∈ S) := by
    intro i j hij
    constructor
    · intro hi
      by_contra hj
      exact (hstep i j hij).1 (hall i hi j hj)
    · intro hj
      by_contra hi
      exact (hstep i j hij).2 (hall j hj i hi)
  obtain ⟨i₀, hi₀⟩ := hSne
  have hmem0 : ∀ k (hk : k < n), (⟨k, hk⟩ : Fin n) ∈ S ↔ (⟨0, lt_of_le_of_lt (Nat.zero_le _) hk⟩ : Fin n) ∈ S := by
    intro k
    induction k with
    | zero => intro _; exact Iff.rfl
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      rw [← ih hk']
      exact (hclosed ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl).symm
  have h0in : (⟨0, lt_of_le_of_lt (Nat.zero_le _) i₀.2⟩ : Fin n) ∈ S :=
    (hmem0 i₀.1 i₀.2).mp hi₀
  obtain ⟨j₀, hj₀⟩ := hcompl
  rw [Finset.mem_sdiff] at hj₀
  exact hj₀.2 ((hmem0 j₀.1 j₀.2).mpr h0in)

-- 2a. Finite GCM (Type A_n) for n ≥ 1
private lemma exists_finite_gcm (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      IsGCM A ∧ IsIndecomposable A ∧ IsSymmetrizable A d ∧ IsFiniteGCM A := by
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0
  refine ⟨A, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => by simp [A], fun i j hij => by simp only [A, if_neg hij]; split_ifs <;> omega,
      fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [A]
    · have hji : j ≠ i := Ne.symm hij
      simp only [A, if_neg hij, if_neg hji, or_comm]
  · apply path_indecomposable
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    have hne' : j ≠ i := Ne.symm hne
    simp [A, hne, hne', hij]
  · refine ⟨fun _ => Int.zero_lt_one, fun i j => ?_⟩
    simp only [one_mul]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [A, if_neg hij, if_neg (Ne.symm hij), or_comm]
  · let u : Fin n → ℚ := fun i => ((i.1 + 1 : ℕ) : ℚ) * ((n - i.1 : ℕ) : ℚ)
    refine ⟨u, fun i => ?_, fun i => ?_⟩
    · have h1 : (0 : ℚ) < ((i.1 + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have h2 : (0 : ℚ) < ((n - i.1 : ℕ) : ℚ) := by
        have : 0 < n - i.1 := Nat.sub_pos_of_lt i.2
        exact_mod_cast this
      exact mul_pos h1 h2
    · -- Compute ∑ j, A i j * u j = 2
      have hsplit : ∑ j : Fin n, (A i j : ℚ) * u j =
          2 * u i - (if h : i.1 > 0 then u ⟨i.1 - 1, by omega⟩ else 0) -
          (if h : i.1 + 1 < n then u ⟨i.1 + 1, h⟩ else 0) := by
        have hterm : ∀ j : Fin n, (A i j : ℚ) * u j =
            (if j = i then 2 * u i else 0) +
            (if j.1 + 1 = i.1 then -(u j) else 0) +
            (if i.1 + 1 = j.1 then -(u j) else 0) := by
          intro j
          by_cases h1 : i = j
          · subst h1; simp [A]
          · by_cases h2 : j.1 + 1 = i.1
            · have h3 : ¬ (i.1 + 1 = j.1) := by omega
              simp [A, h1, Ne.symm h1, h2, h3]
            · by_cases h3 : i.1 + 1 = j.1
              · simp [A, h1, Ne.symm h1, h2, h3]
              · simp [A, h1, Ne.symm h1, h2, h3]
        simp_rw [hterm, Finset.sum_add_distrib]
        have hs1 : ∑ j : Fin n, (if j = i then 2 * u i else 0) = 2 * u i := by simp
        have hs2 : ∑ j : Fin n, (if j.1 + 1 = i.1 then -(u j) else 0) =
            -(if h : i.1 > 0 then u ⟨i.1 - 1, by omega⟩ else 0) := by
          split_ifs with h
          · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
            · simp [Nat.sub_add_cancel h]
            · intro j _ hj; simp only [ite_eq_right_iff, neg_eq_zero]
              intro heq; exfalso; apply hj; exact Fin.ext (by dsimp; omega)
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · simp only [neg_zero]
            apply Finset.sum_eq_zero; intro j _
            simp only [ite_eq_right_iff]; intro heq; omega
        have hs3 : ∑ j : Fin n, (if i.1 + 1 = j.1 then -(u j) else 0) =
            -(if h : i.1 + 1 < n then u ⟨i.1 + 1, h⟩ else 0) := by
          split_ifs with h
          · rw [Finset.sum_eq_single ⟨i.1 + 1, h⟩]
            · simp
            · intro j _ hj; simp only [ite_eq_right_iff, neg_eq_zero]
              intro heq; exfalso; apply hj; exact Fin.ext heq.symm
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · simp only [neg_zero]
            apply Finset.sum_eq_zero; intro j _
            simp only [ite_eq_right_iff]; intro heq; have := j.2; omega
        rw [hs1, hs2, hs3]
        ring
      rw [hsplit]
      have hcalc : 2 * u i - (if h : i.1 > 0 then u ⟨i.1 - 1, by omega⟩ else 0) -
          (if h : i.1 + 1 < n then u ⟨i.1 + 1, h⟩ else 0) = 2 := by
        have hi := i.2
        split_ifs with h1 h2
        · simp only [u]
          have hsub1 : ((n - i.1 : ℕ) : ℚ) = (n : ℚ) - (i.1 : ℚ) := Nat.cast_sub (le_of_lt hi)
          have hsub2 : ((n - (i.1 - 1) : ℕ) : ℚ) = (n : ℚ) - (i.1 : ℚ) + 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have hsub3 : ((n - (i.1 + 1) : ℕ) : ℚ) = (n : ℚ) - (i.1 : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hsub4 : ((i.1 - 1 + 1 : ℕ) : ℚ) = (i.1 : ℚ) := by
            rw [Nat.sub_add_cancel h1]
          rw [hsub1, hsub2, hsub3, hsub4]; push_cast; ring
        · have hieq : i.1 + 1 = n := by omega
          simp only [u]
          have hsub1 : ((n - i.1 : ℕ) : ℚ) = 1 := by
            have : n - i.1 = 1 := by omega
            simp [this]
          have hsub2 : ((n - (i.1 - 1) : ℕ) : ℚ) = 2 := by
            have : n - (i.1 - 1) = 2 := by omega
            simp [this]
          have hsub4 : ((i.1 - 1 + 1 : ℕ) : ℚ) = (i.1 : ℚ) := by
            rw [Nat.sub_add_cancel h1]
          rw [hsub1, hsub2, hsub4]; push_cast; ring
        · have hi0 : i.1 = 0 := by omega
          simp only [u, hi0, Nat.sub_zero, zero_add]
          have hsub3 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub hn
          rw [hsub3]; push_cast; ring
        · have hi0 : i.1 = 0 := by omega
          have hn1 : n = 1 := by omega
          simp [u, hi0, hn1]
      rw [hcalc]
      norm_num

-- 2b. Affine GCM (Type A_{n-1}^{(1)}) for n ≥ 2
private lemma exists_affine_gcm (n : ℕ) (hn : 2 ≤ n) :
    ∃ (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ),
      IsGCM A ∧ IsIndecomposable A ∧ IsSymmetrizable A d ∧ IsAffineGCM A := by
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    if i = j then 2
    else -(if (i.1 + 1) % n = j.1 then 1 else 0) - (if (j.1 + 1) % n = i.1 then 1 else 0)
  refine ⟨A, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i => by simp [A], fun i j hij => by simp only [A, if_neg hij]; split_ifs <;> omega,
      fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [A]
    · simp only [A, if_neg hij, if_neg (Ne.symm hij)]
      split_ifs <;> omega
  · apply path_indecomposable
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; omega
    have hmod : (i.1 + 1) % n = j.1 := by rw [hij, Nat.mod_eq_of_lt j.2]
    simp only [A, if_neg hne, if_neg (Ne.symm hne), hmod, ite_true]
    constructor <;> split_ifs <;> omega
  · refine ⟨fun _ => Int.zero_lt_one, fun i j => ?_⟩
    simp only [one_mul]
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [A, if_neg hij, if_neg (Ne.symm hij)]
      ring
  · refine ⟨fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
    simp only [mul_one]
    have hterm : ∀ j : Fin n, (A i j : ℚ) =
        (if j = i then (2 : ℚ) else 0) -
        (if (i.1 + 1) % n = j.1 then (1 : ℚ) else 0) -
        (if (j.1 + 1) % n = i.1 then (1 : ℚ) else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij
        have hmod : (i.1 + 1) % n ≠ i.1 := by
          intro heq
          by_cases hlt : i.1 + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at heq; omega
          · have : i.1 + 1 = n := by omega
            rw [this, Nat.mod_self] at heq; omega
        simp [A, hmod]
      · simp only [A, if_neg hij, if_neg (Ne.symm hij)]
        push_cast; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hs1 : ∑ j : Fin n, (if j = i then (2 : ℚ) else 0) = 2 := by simp
    have hs2 : ∑ j : Fin n, (if (i.1 + 1) % n = j.1 then (1 : ℚ) else 0) = 1 := by
      rw [Finset.sum_eq_single ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩]
      · simp
      · intro j _ hj; simp only [ite_eq_right_iff]; intro heq
        exfalso; exact hj (Fin.ext heq.symm)
      · intro habs; exact absurd (Finset.mem_univ _) habs
    have hs3 : ∑ j : Fin n, (if (j.1 + 1) % n = i.1 then (1 : ℚ) else 0) = 1 := by
      let prev : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      have hprev : (prev.1 + 1) % n = i.1 := by
        simp only [prev]
        by_cases hi0 : i.1 = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
            Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have h1 : (i.1 + n - 1) % n = i.1 - 1 := by
            have : i.1 + n - 1 = (i.1 - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2]
      rw [Finset.sum_eq_single prev]
      · simp [hprev]
      · intro j _ hj; simp only [ite_eq_right_iff]; intro heq
        exfalso; apply hj; apply Fin.ext
        by_cases hjlt : j.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hjlt] at heq
          have : i.1 + n - 1 = j.1 + n := by omega
          simp only [prev, this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
        · have hjmax : j.1 + 1 = n := by omega
          rw [hjmax, Nat.mod_self] at heq
          simp only [prev, ← heq, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          omega
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hs1, hs2, hs3]
    norm_num

-- 2c. Infinitely many Hyperbolic GCMs for n = 2
private lemma exists_hyperbolic_2 :
    ∃ f : ℕ → Matrix (Fin 2) (Fin 2) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsHyperbolicGCM (f k) ∧ ∃ d : Fin 2 → ℤ, IsSymmetrizable (f k) d := by
  let f : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun k i j =>
    if i = j then 2 else -((k : ℤ) + 3)
  refine ⟨f, ?_, ?_⟩
  · intro k₁ k₂ heq
    have h := congrFun (congrFun heq 0) 1
    simp only [f] at h
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [if_neg h01] at h
    omega
  · intro k
    refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ => 1, fun _ => Int.zero_lt_one, fun i j => ?_⟩
    · refine ⟨fun i => by simp [f], fun i j hij => by simp only [f, if_neg hij]; omega,
        fun i j => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [f]
      · simp only [f, if_neg hij, if_neg (Ne.symm hij)]
    · apply path_indecomposable
      intro i j hij
      have hne : i ≠ j := fun h => by subst h; omega
      simp only [f, if_neg hne, if_neg (Ne.symm hne)]
      omega
    · refine ⟨fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv2, Finset.sum_pair (by decide)]
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      fin_cases i
      · simp only [f, ite_true, if_neg hne01, mul_one]; push_cast
        have : (2 : ℚ) + -((k : ℚ) + 3) = -((k : ℚ) + 1) := by ring
        rw [this, neg_lt_zero]
        exact add_pos_of_nonneg_of_pos hk0 zero_lt_one
      · simp only [f, ite_true, if_neg hne01.symm, mul_one]; push_cast
        have : -((k : ℚ) + 3) + 2 = -((k : ℚ) + 1) := by ring
        rw [this, neg_lt_zero]
        exact add_pos_of_nonneg_of_pos hk0 zero_lt_one
    · intro m hm0 hm2 e _
      have hm1 : m = 1 := by omega
      subst hm1
      left
      refine ⟨fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
      fin_cases i
      simp [principalSubmatrix, f]
    · simp only [one_mul]
      by_cases hij : i = j
      · subst hij; rfl
      · simp only [f, if_neg hij, if_neg (Ne.symm hij)]

-- 2d. Infinitely many Non-Hyperbolic Indefinite GCMs for n ≥ 3
private lemma exists_nonhyperbolic_indefinite (n : ℕ) (hn : 3 ≤ n) :
    ∃ f : ℕ → Matrix (Fin n) (Fin n) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsGCM (f k) ∧ IsIndecomposable (f k) ∧
        (∃ d : Fin n → ℤ, IsSymmetrizable (f k) d) ∧
        IsIndefiniteGCM (f k) ∧ ¬ IsHyperbolicGCM (f k) := by
  let f : ℕ → Matrix (Fin n) (Fin n) ℤ := fun k i j =>
    if i = j then 2 else -((k : ℤ) + 3)
  refine ⟨f, ?_, ?_⟩
  · intro k₁ k₂ heq
    have h := congrFun (congrFun heq ⟨0, by omega⟩) ⟨1, by omega⟩
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    simp only [f, if_neg h01] at h
    omega
  · intro k
    have hgcm : IsGCM (f k) := by
      refine ⟨fun i => by simp [f], fun i j hij => by simp only [f, if_neg hij]; omega,
        fun i j => ?_⟩
      by_cases hij : i = j
      · subst hij; simp [f]
      · simp only [f, if_neg hij, if_neg (Ne.symm hij)]
    have hind : IsIndecomposable (f k) := by
      apply path_indecomposable
      intro i j hij
      have hne : i ≠ j := fun h => by subst h; omega
      simp only [f, if_neg hne, if_neg (Ne.symm hne)]
      omega
    have hsym : IsSymmetrizable (f k) (fun _ => 1) := by
      refine ⟨fun _ => Int.zero_lt_one, fun i j => ?_⟩
      simp only [one_mul]
      by_cases hij : i = j
      · subst hij; rfl
      · simp only [f, if_neg hij, if_neg (Ne.symm hij)]
    have hindef : IsIndefiniteGCM (f k) := by
      refine ⟨fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
      simp only [mul_one]
      have hsplit : ∑ j : Fin n, (f k i j : ℚ) =
          (2 : ℚ) + ((n - 1 : ℕ) : ℚ) * (-((k : ℚ) + 3)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : (f k i i : ℚ) = 2 := by simp [f]
        have hoff : ∀ j ∈ Finset.univ.erase i, (f k i j : ℚ) = -((k : ℚ) + 3) := by
          intro j hj
          have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
          simp [f, hne]
        rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsplit]
      have hn1 : (2 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      have hprod : (6 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) * ((k : ℚ) + 3) := by
        calc (6 : ℚ) = 2 * 3 := by norm_num
          _ ≤ ((n - 1 : ℕ) : ℚ) * ((k : ℚ) + 3) :=
            mul_le_mul hn1 (by exact le_add_of_nonneg_left hk0) (by norm_num) (le_trans (by norm_num) hn1)
      have h26 : (2 : ℚ) < 6 := by decide
      have hlt : (2 : ℚ) < ((n - 1 : ℕ) : ℚ) * ((k : ℚ) + 3) := lt_of_lt_of_le h26 hprod
      rw [mul_neg, ← sub_eq_add_neg, sub_lt_zero]
      exact hlt
    refine ⟨hgcm, hind, ⟨fun _ => 1, hsym⟩, hindef, ?_⟩
    intro hhyp
    let e : Fin 2 ↪ Fin n := ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (by simpa using h)⟩
    have hsub_eq : principalSubmatrix (f k) e = fun i j : Fin 2 =>
        if i = j then 2 else -((k : ℤ) + 3) := by
      ext i j
      simp only [principalSubmatrix, f, e, Function.Embedding.coeFn_mk]
      by_cases hij : i = j
      · subst hij; simp
      · have heij : (⟨i.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := fun h => hij (Fin.ext (by simpa using h))
        simp [hij, heij]
    have hsub_gcm : IsGCM (principalSubmatrix (f k) e) := by
      rw [hsub_eq]
      refine ⟨fun i => by simp, fun i j hij => by simp only [if_neg hij]; omega, fun i j => ?_⟩
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hsub_sym : IsSymmetrizable (principalSubmatrix (f k) e) (fun _ => 1) := by
      rw [hsub_eq]
      refine ⟨fun _ => Int.zero_lt_one, fun i j => ?_⟩
      simp only [one_mul]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]
    have hsub_ind : IsIndecomposable (principalSubmatrix (f k) e) := by
      rw [hsub_eq]
      apply path_indecomposable
      intro i j hij
      have hne : i ≠ j := fun h => by subst h; omega
      simp [hne, Ne.symm hne]
      omega
    have hsub_indef : IsIndefiniteGCM (principalSubmatrix (f k) e) := by
      rw [hsub_eq]
      refine ⟨fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv2, Finset.sum_pair (by decide)]
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      fin_cases i
      · simp only [ite_true, if_neg hne01, mul_one]; push_cast
        have : (2 : ℚ) + -((k : ℚ) + 3) = -((k : ℚ) + 1) := by ring
        rw [this, neg_lt_zero]
        exact add_pos_of_nonneg_of_pos hk0 zero_lt_one
      · simp only [ite_true, if_neg hne01.symm, mul_one]; push_cast
        have : -((k : ℚ) + 3) + 2 = -((k : ℚ) + 1) := by ring
        rw [this, neg_lt_zero]
        exact add_pos_of_nonneg_of_pos hk0 zero_lt_one
    have hfa := hhyp.2.2.2 2 (by omega) (by omega) e hsub_ind
    have hp1 := part1 2 (principalSubmatrix (f k) e) (fun _ => 1) (by omega) hsub_gcm hsub_sym
    rcases hfa with hF | hA
    · exact hp1.2.2.2.2.1 ⟨hF, hsub_indef⟩
    · exact hp1.2.2.2.2.2 ⟨hA, hsub_indef⟩

-- 2f. Infinitely many Borcherds-Cartan non-GCMs for n ≥ 1
private lemma exists_borcherds_non_gcm (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : ℕ → Matrix (Fin n) (Fin n) ℤ,
      Function.Injective f ∧
      ∀ k : ℕ, IsBorcherdsCartan (f k) ∧ IsIndecomposable (f k) ∧
        (∃ d : Fin n → ℤ, IsSymmetrizable (f k) d) ∧ ¬ IsGCM (f k) := by
  let f : ℕ → Matrix (Fin n) (Fin n) ℤ := fun k i j =>
    if i = j then -(k : ℤ) else -1
  refine ⟨f, ?_, ?_⟩
  · intro k₁ k₂ heq
    have h := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [f, ite_true] at h
    omega
  · intro k
    refine ⟨⟨fun i => by simp only [f, ite_true]; omega,
        fun i j hij => by simp only [f, if_neg hij]; omega,
        fun i j => by
          by_cases hij : i = j
          · subst hij; simp [f]
          · simp [f, hij, Ne.symm hij]⟩,
      ?_, ⟨fun _ => 1, fun _ => Int.zero_lt_one, fun i j => ?_⟩, ?_⟩
    · apply path_indecomposable
      intro i j hij
      have hne : i ≠ j := fun h => by subst h; omega
      simp [f, hne, Ne.symm hne]
    · simp only [one_mul]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [f, hij, Ne.symm hij]
    · intro hgcm
      have h := hgcm.1 ⟨0, by omega⟩
      simp only [f, ite_true] at h
      omega

-- ============================================================================
-- Section 3: Part (3) — Dynkin-diagram relabeling invariance
-- ============================================================================

private lemma relabel_isGCM {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    IsGCM (relabelMatrix σ A) ↔ IsGCM A := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => by simpa [relabelMatrix] using h1 (σ.symm i),
      fun i j hij => by
        have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
        simpa [relabelMatrix] using h2 (σ.symm i) (σ.symm j) hne,
      fun i j => by simpa [relabelMatrix] using h3 (σ.symm i) (σ.symm j)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => h1 (σ i), fun i j hij => h2 (σ i) (σ j) (fun h => hij (σ.injective h)),
      fun i j => h3 (σ i) (σ j)⟩

private lemma relabel_isBorcherds {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    IsBorcherdsCartan (relabelMatrix σ A) ↔ IsBorcherdsCartan A := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => by simpa [relabelMatrix] using h1 (σ.symm i),
      fun i j hij => by
        have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
        simpa [relabelMatrix] using h2 (σ.symm i) (σ.symm j) hne,
      fun i j => by simpa [relabelMatrix] using h3 (σ.symm i) (σ.symm j)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => h1 (σ i), fun i j hij => h2 (σ i) (σ j) (fun h => hij (σ.injective h)),
      fun i j => h3 (σ i) (σ j)⟩

private lemma relabel_isIndecomposable {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℤ) :
    IsIndecomposable (relabelMatrix σ A) ↔ IsIndecomposable A := by
  have hdir : ∀ (τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℤ),
      IsIndecomposable M → IsIndecomposable (relabelMatrix τ M) := by
    intro τ M hM S hSne hSuniv
    let T : Finset (Fin n) := S.image τ
    have hTne : T.Nonempty := hSne.image τ
    have hTuniv : T ≠ Finset.univ := by
      intro hT
      apply hSuniv
      apply Finset.eq_univ_of_forall
      intro i
      have hi : τ i ∈ T := hT ▸ Finset.mem_univ (τ i)
      rw [Finset.mem_image] at hi
      obtain ⟨j, hjS, hj⟩ := hi
      exact τ.injective hj ▸ hjS
    obtain ⟨i', hi'T, j', hj'T, hMij⟩ := hM T hTne hTuniv
    rw [Finset.mem_image] at hi'T
    obtain ⟨i, hiS, rfl⟩ := hi'T
    refine ⟨i, hiS, τ.symm j', ?_, ?_⟩
    · intro hmem
      exact hj'T (Finset.mem_image.mpr ⟨τ.symm j', hmem, τ.apply_symm_apply j'⟩)
    · simpa [relabelMatrix] using hMij
  constructor
  · intro h
    have h' := hdir σ.symm (relabelMatrix σ A) h
    have heq : relabelMatrix σ.symm (relabelMatrix σ A) = A := by
      ext i j; simp [relabelMatrix]
    rwa [heq] at h'
  · exact hdir σ A

private lemma relabel_isSymmetrizable {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℤ) :
    (∃ d, IsSymmetrizable (relabelMatrix σ A) d) ↔ (∃ d, IsSymmetrizable A d) := by
  constructor
  · rintro ⟨d, hd1, hd2⟩
    refine ⟨fun i => d (σ.symm i), fun i => hd1 (σ.symm i), fun i j => ?_⟩
    simpa [relabelMatrix] using hd2 (σ.symm i) (σ.symm j)
  · rintro ⟨d, hd1, hd2⟩
    exact ⟨fun i => d (σ i), fun i => hd1 (σ i), fun i j => hd2 (σ i) (σ j)⟩

private lemma relabel_isFinite {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    IsFiniteGCM (relabelMatrix σ A) ↔ IsFiniteGCM A := by
  constructor
  · rintro ⟨u, hu, hAu⟩
    refine ⟨fun i => u (σ.symm i), fun i => hu (σ.symm i), fun i => ?_⟩
    have h := hAu (σ.symm i)
    simp only [relabelMatrix, Equiv.apply_symm_apply] at h
    have hsum : ∑ j : Fin n, (A i j : ℚ) * u (σ.symm j) =
        ∑ j : Fin n, (A i (σ j) : ℚ) * u j := by
      rw [← Equiv.sum_comp σ]
      simp
    rwa [hsum]
  · rintro ⟨u, hu, hAu⟩
    refine ⟨fun i => u (σ i), fun i => hu (σ i), fun i => ?_⟩
    have hsum : ∑ j : Fin n, (relabelMatrix σ A i j : ℚ) * u (σ j) =
        ∑ j : Fin n, (A (σ i) j : ℚ) * u j :=
      Equiv.sum_comp σ (fun j => (A (σ i) j : ℚ) * u j)
    rw [hsum]
    exact hAu (σ i)

private lemma relabel_isAffine {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    IsAffineGCM (relabelMatrix σ A) ↔ IsAffineGCM A := by
  constructor
  · rintro ⟨u, hu, hAu⟩
    refine ⟨fun i => u (σ.symm i), fun i => hu (σ.symm i), fun i => ?_⟩
    have h := hAu (σ.symm i)
    simp only [relabelMatrix, Equiv.apply_symm_apply] at h
    have hsum : ∑ j : Fin n, (A i j : ℚ) * u (σ.symm j) =
        ∑ j : Fin n, (A i (σ j) : ℚ) * u j := by
      rw [← Equiv.sum_comp σ]
      simp
    rwa [hsum]
  · rintro ⟨u, hu, hAu⟩
    refine ⟨fun i => u (σ i), fun i => hu (σ i), fun i => ?_⟩
    have hsum : ∑ j : Fin n, (relabelMatrix σ A i j : ℚ) * u (σ j) =
        ∑ j : Fin n, (A (σ i) j : ℚ) * u j :=
      Equiv.sum_comp σ (fun j => (A (σ i) j : ℚ) * u j)
    rw [hsum]
    exact hAu (σ i)

private lemma relabel_isIndefinite {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    IsIndefiniteGCM (relabelMatrix σ A) ↔ IsIndefiniteGCM A := by
  constructor
  · rintro ⟨u, hu, hAu⟩
    refine ⟨fun i => u (σ.symm i), fun i => hu (σ.symm i), fun i => ?_⟩
    have h := hAu (σ.symm i)
    simp only [relabelMatrix, Equiv.apply_symm_apply] at h
    have hsum : ∑ j : Fin n, (A i j : ℚ) * u (σ.symm j) =
        ∑ j : Fin n, (A i (σ j) : ℚ) * u j := by
      rw [← Equiv.sum_comp σ]
      simp
    rwa [hsum]
  · rintro ⟨u, hu, hAu⟩
    refine ⟨fun i => u (σ i), fun i => hu (σ i), fun i => ?_⟩
    have hsum : ∑ j : Fin n, (relabelMatrix σ A i j : ℚ) * u (σ j) =
        ∑ j : Fin n, (A (σ i) j : ℚ) * u j :=
      Equiv.sum_comp σ (fun j => (A (σ i) j : ℚ) * u j)
    rw [hsum]
    exact hAu (σ i)

private lemma relabel_isHyperbolic {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℤ) :
    IsHyperbolicGCM (relabelMatrix σ A) ↔ IsHyperbolicGCM A := by
  have hdir : ∀ (τ : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℤ),
      IsHyperbolicGCM M → IsHyperbolicGCM (relabelMatrix τ M) := by
    intro τ M ⟨hgcm, hind, hindef, hsub⟩
    refine ⟨(relabel_isGCM τ M).mpr hgcm, (relabel_isIndecomposable τ M).mpr hind,
      (relabel_isIndefinite τ M).mpr hindef, ?_⟩
    intro m hm0 hmn e he_ind
    let e' : Fin m ↪ Fin n := e.trans τ.toEmbedding
    have heq : principalSubmatrix (relabelMatrix τ M) e = principalSubmatrix M e' := rfl
    rw [heq] at he_ind ⊢
    exact hsub m hm0 hmn e' he_ind
  constructor
  · intro h
    have h' := hdir σ.symm (relabelMatrix σ A) h
    have heq : relabelMatrix σ.symm (relabelMatrix σ A) = A := by
      ext i j; simp [relabelMatrix]
    rwa [heq] at h'
  · exact hdir σ A

end OMA.S_mo_283135

open OMA.S_mo_283135

theorem OMA.solution : type_of% @OMA.S_mo_283135.main := by
  refine ⟨part1, exists_finite_gcm, exists_affine_gcm, exists_hyperbolic_2,
    exists_nonhyperbolic_indefinite, ?_, exists_borcherds_non_gcm, ?_⟩
  · intro n A ⟨h1, h2, h3⟩
    exact ⟨fun i => le_of_eq (h1 i), h2, h3⟩
  · intro n σ A
    exact ⟨relabel_isGCM σ A, relabel_isBorcherds σ A, relabel_isIndecomposable σ A,
      relabel_isSymmetrizable σ A, relabel_isFinite σ A, relabel_isAffine σ A,
      relabel_isIndefinite σ A, relabel_isHyperbolic σ A⟩
