import OMAStatements.S_mo_379975
import Mathlib

theorem OMA.key379 {K : Type*} [Field K] (d n : ℕ) (hd : 2 ≤ d) (y : ℕ → K)
    (hD : y (n + 1) = 0)
    (hA : ∀ j < n, y j ^ (d - 1) = y (j + 1) ^ (d - 2) * y (j + 2))
    (hB : y 0 ^ (d - 2) * y 1 = 0)
    (hC : y n ^ d + ∑ j ∈ Finset.range n, y j ^ (d - 1) * y (j + 1) = 0) :
    ∀ j ≤ n, y j = 0 := by
  by_cases h3 : 3 ≤ d
  · have hz : ∀ m j, j < n → n ≤ j + m + 1 → y j = 0 := by
      intro m
      induction m with
      | zero =>
        intro j hj hjm
        have h1 : j + 1 = n := by omega
        have := hA j hj
        rw [show j + 2 = n + 1 by omega, hD, mul_zero] at this
        exact pow_eq_zero_iff (by omega) |>.mp this
      | succ m ih =>
        intro j hj hjm
        by_cases h1 : j + 1 < n
        · have h2 := ih (j + 1) h1 (by omega)
          have := hA j hj
          rw [h2, zero_pow (by omega), zero_mul] at this
          exact pow_eq_zero_iff (by omega) |>.mp this
        · have := hA j hj
          rw [show j + 2 = n + 1 by omega, hD, mul_zero] at this
          exact pow_eq_zero_iff (by omega) |>.mp this
    have hz' : ∀ j, j < n → y j = 0 := fun j hj => hz n j hj (by omega)
    have hs : ∑ j ∈ Finset.range n, y j ^ (d - 1) * y (j + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz' j (Finset.mem_range.mp hj), zero_pow (by omega), zero_mul]
    rw [hs, add_zero] at hC
    have hn := pow_eq_zero_iff (by omega) |>.mp hC
    intro j hj
    rcases Nat.lt_or_eq_of_le hj with h | h
    · exact hz' j h
    · rw [h]; exact hn
  · have h2 : d = 2 := by omega
    subst h2
    simp only [Nat.add_one_sub_one, pow_one, Nat.sub_self, pow_zero, one_mul] at hA hB hC
    have hodd : ∀ i, 2 * i + 1 ≤ n + 1 → y (2 * i + 1) = 0 := by
      intro i
      induction i with
      | zero => intro _; simpa using hB
      | succ i ih =>
        intro h
        have := hA (2 * i + 1) (by omega)
        rw [ih (by omega)] at this
        rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring]
        exact this.symm
    have hs : ∑ j ∈ Finset.range n, y j * y (j + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rcases Nat.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
      · have := hodd i (by omega)
        rw [show j + 1 = 2 * i + 1 by omega, this, mul_zero]
      · have := hodd i (by omega)
        rw [hi, this, zero_mul]
    rw [hs, add_zero] at hC
    have hn : y n = 0 := pow_eq_zero_iff (by omega) |>.mp hC
    have hz : ∀ m j, j ≤ n + 1 → n + 1 ≤ j + m → y j = 0 := by
      intro m
      induction m with
      | zero =>
        intro j hj hjm
        rw [show j = n + 1 by omega]; exact hD
      | succ m ih =>
        intro j hj hjm
        by_cases h1 : j = n + 1
        · rw [h1]; exact hD
        by_cases h2 : j = n
        · rw [h2]; exact hn
        rw [hA j (by omega)]
        exact ih (j + 2) (by omega) (by omega)
    intro j hj
    exact hz (n + 1) j (by omega) (by omega)

theorem OMA.gab379 {K : Type*} [Field K] (p : ℕ) [CharP K p] (d n : ℕ) (hd : 2 ≤ d) (hn : 0 < n)
    (hpd : p ∣ d) (x : Fin (n + 1) → K)
    (hP : x (Fin.last n) ^ d + ∑ i : Fin n, x i.castSucc ^ (d - 1) * x i.succ = 0)
    (hall : ∀ k : Fin (n + 1), (d : K) * (x (Fin.last n) ^ (d - 1) * if Fin.last n = k then 1 else 0) +
      ∑ i : Fin n,
        ((x i.castSucc ^ (d - 1) * if i.succ = k then 1 else 0) +
          x i.succ * (((d - 1 : ℕ) : K) * (x i.castSucc ^ (d - 1 - 1) * if i.castSucc = k then 1 else 0))) =
    0) : x = 0 := by
  have hd0 : (d : K) = 0 := (CharP.cast_eq_zero_iff K p d).mpr hpd
  have hd1 : ((d - 1 : ℕ) : K) = -1 := by
    rw [Nat.cast_sub (by omega), hd0]; simp
  simp only [hd0, hd1, zero_mul, zero_add, Nat.sub_sub] at hall
  let y : ℕ → K := fun j => if h : j < n + 1 then x ⟨j, h⟩ else 0
  have hx : ∀ i : Fin (n + 1), x i = y i.val := by
    intro i; simp only [y]; rw [dif_pos i.isLt]
  simp only [hx, Fin.val_last, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff] at hP hall
  rw [Fin.sum_univ_eq_sum_range (fun j => y j ^ (d - 1) * y (j + 1)) n] at hP
  have hall' : ∀ k, k < n + 1 → ∑ i ∈ Finset.range n,
      ((y i ^ (d - 1) * if i + 1 = k then 1 else 0) +
        y (i + 1) * (-1 * (y i ^ (d - (1 + 1)) * if i = k then 1 else 0))) = 0 := by
    intro k hk
    have := hall ⟨k, hk⟩
    rw [← Fin.sum_univ_eq_sum_range (fun i => (y i ^ (d - 1) * if i + 1 = k then 1 else 0) +
        y (i + 1) * (-1 * (y i ^ (d - (1 + 1)) * if i = k then 1 else 0))) n]
    exact this
  have hy := OMA.key379 d n hd y (by simp [y]) (by
      intro j hj
      have := hall' (j + 1) (by omega)
      simp only [Finset.sum_add_distrib, add_left_inj, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, hj, if_true] at this
      by_cases h1 : j + 1 < n
      · simp only [h1, if_true] at this
        linear_combination this
      · simp only [h1, if_false, add_zero] at this
        have h2 : y (j + 2) = 0 := by
          simp only [y]; rw [dif_neg (by omega)]
        rw [this, h2, mul_zero]) (by
      have := hall' 0 (by omega)
      simp only [Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, hn, if_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Finset.sum_const_zero, zero_add] at this
      linear_combination -this) hP
  funext i
  rw [hx i]
  exact hy i.val (by omega)

theorem OMA.solution : type_of% @OMA.S_mo_379975.main := by
  intro F _ p _ _ d n hd hn P
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have hsm_imp : (∀ x : Fin (n + 1) → AlgebraicClosure F, x ≠ 0 →
        MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x P = 0 →
          ∃ i : Fin (n + 1),
            MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x
              (MvPolynomial.pderiv i P) ≠ 0) → P ≠ 0 := by
    intro h h0
    obtain ⟨i, hi⟩ := h (fun _ => 1) (by
      intro hc
      have := congrFun hc 0
      simp at this) (by rw [h0]; simp)
    apply hi
    rw [h0]; simp
  by_cases hpd : p ∣ d
  · have hPdef : P = MvPolynomial.X (R := F) (Fin.last n) ^ d +
          ∑ i : Fin n, MvPolynomial.X (R := F) i.castSucc ^ (d - 1) * MvPolynomial.X (R := F) i.succ :=
      if_pos hpd
    clear_value P
    subst hPdef
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hd2 : 2 ≤ d := le_trans hp2 (Nat.le_of_dvd hd hpd)
    have hsm : ∀ x : Fin (n + 1) → AlgebraicClosure F, x ≠ 0 →
        MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (MvPolynomial.X (R := F) (Fin.last n) ^ d +
          ∑ i : Fin n, MvPolynomial.X (R := F) i.castSucc ^ (d - 1) * MvPolynomial.X (R := F) i.succ) = 0 →
          ∃ i : Fin (n + 1),
            MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x
              (MvPolynomial.pderiv i (MvPolynomial.X (R := F) (Fin.last n) ^ d +
          ∑ i : Fin n, MvPolynomial.X (R := F) i.castSucc ^ (d - 1) * MvPolynomial.X (R := F) i.succ)) ≠ 0 := by
      intro x hx0 hPx
      by_contra hall
      push Not at hall
      apply hx0
      apply OMA.gab379 p d n hd2 hn hpd x
      · simpa only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X] using hPx
      · intro k
        have := hall k
        simpa only [map_add, map_sum, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X,
          MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, smul_eq_mul, nsmul_eq_mul, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_natCast, Pi.single_apply,
          apply_ite (MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x), MvPolynomial.eval₂_one,
          MvPolynomial.eval₂_zero] using this
    refine ⟨hsm_imp hsm, ?_, hsm⟩
    apply MvPolynomial.IsHomogeneous.add
    · exact MvPolynomial.isHomogeneous_X_pow _ _
    · apply MvPolynomial.IsHomogeneous.sum
      intro i _
      have := (MvPolynomial.isHomogeneous_X_pow (R := F) i.castSucc (d - 1)).mul
        (MvPolynomial.isHomogeneous_X F i.succ)
      rwa [show d - 1 + 1 = d by omega] at this
  · have hPdef : P = ∑ i : Fin (n + 1), MvPolynomial.X (R := F) i ^ d := if_neg hpd
    clear_value P
    subst hPdef
    have hsm : ∀ x : Fin (n + 1) → AlgebraicClosure F, x ≠ 0 →
        MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (∑ i : Fin (n + 1), MvPolynomial.X (R := F) i ^ d) = 0 →
          ∃ i : Fin (n + 1),
            MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x
              (MvPolynomial.pderiv i (∑ i : Fin (n + 1), MvPolynomial.X (R := F) i ^ d)) ≠ 0 := by
      intro x hx0 _
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
      refine ⟨i, ?_⟩
      have hd0 : (d : AlgebraicClosure F) ≠ 0 := by
        intro h; exact hpd ((CharP.cast_eq_zero_iff (AlgebraicClosure F) p d).mp h)
      simp only [map_sum, Derivation.leibniz_pow, MvPolynomial.pderiv_X,
          MvPolynomial.eval₂_sum, smul_eq_mul, nsmul_eq_mul, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_natCast, Pi.single_apply,
          apply_ite (MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x), MvPolynomial.eval₂_one,
          MvPolynomial.eval₂_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact mul_ne_zero hd0 (pow_ne_zero _ hi)
    refine ⟨hsm_imp hsm, ?_, hsm⟩
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    exact MvPolynomial.isHomogeneous_X_pow _ _
