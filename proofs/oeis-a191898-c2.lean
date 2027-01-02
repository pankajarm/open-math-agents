import OMAStatements.S_oeis_a191898_c2

/-!
Proof of OMA.S_oeis_a191898_c2.main.
Credit: @pankajarm (corrected edition oeis-a191898-c2).
The gcd formula `T n k = diagonal (n.gcd k)`, Dirichlet convolution `phi * diagonal = 1`, and
nonvanishing proof (`nonzero`) are adapted from `proofs/oeis-a191898.lean` on upstream main by
@romechenko (PR 16091; parent statement PR 11219 by @LAPRAI).
-/

namespace OMA.P_oeis_a191898_c2

open OMA.S_oeis_a191898_c2 Finset ArithmeticFunction Filter

private def diagonal : ArithmeticFunction ℤ :=
  prodPrimeFactors (fun p => 1 - (p : ℤ))

private theorem diagonal_one : diagonal 1 = 1 := by
  simp [diagonal, prodPrimeFactors_apply]

private theorem diagonal_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    diagonal (p ^ e) = 1 - (p : ℤ) := by
  rw [diagonal, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow he hp, prod_singleton]

private theorem diagonal_ne_zero {n : ℕ} (hn : 0 < n) : diagonal n ≠ 0 := by
  rw [diagonal, prodPrimeFactors_apply hn.ne']
  apply prod_ne_zero_iff.mpr
  intro p hp
  have hl := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

private theorem phi_apply (n : ℕ) : phi n = (n.totient : ℤ) := rfl

private theorem convolution : phi * diagonal = 1 := by
  have hphi : phi.IsMultiplicative := by
    refine ⟨by simp [phi_apply], ?_⟩
    intro m n hmn
    simp [phi_apply, Nat.totient_mul hmn]
  have hdiag : diagonal.IsMultiplicative := IsMultiplicative.prodPrimeFactors _
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (hphi.mul hdiag) _
    isMultiplicative_one).mpr
  intro p e hp
  cases e with
  | zero => simp [phi_apply, diagonal_one]
  | succ e =>
    have hpnot : p ^ (e + 1) ≠ 1 := by
      have h := Nat.le_self_pow (by omega : e + 1 ≠ 0) p
      have hp2 := hp.two_le
      omega
    have hsum : (∑ i ∈ range (e + 1), phi (p ^ i)) = ((p ^ e : ℕ) : ℤ) := by
      have h := Nat.sum_totient (p ^ e)
      rw [Nat.sum_divisors_prime_pow hp] at h
      simp_rw [phi_apply]
      exact_mod_cast h
    rw [one_apply_ne hpnot, mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y => phi x * diagonal y),
      Nat.sum_divisors_prime_pow hp, sum_range_succ]
    have hlast : phi (p ^ (e + 1)) * diagonal (p ^ (e + 1) / p ^ (e + 1)) =
        ((p ^ e : ℕ) : ℤ) * ((p : ℤ) - 1) := by
      rw [Nat.div_self (pow_pos hp.pos _), diagonal_one, mul_one, phi_apply,
        Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    rw [hlast, ← hsum, sum_mul, ← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.pow_div (by omega : i ≤ e + 1) hp.pos,
      diagonal_pow hp (by omega : e + 1 - i ≠ 0)]
    ring

private theorem baseSum (k : ℕ) (hk : 1 < k) :
    (∑ j ∈ range k, diagonal (k.gcd j)) = 0 := by
  classical
  have hm : ∀ j ∈ range k, k.gcd j ∈ k.divisors :=
    fun j _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left k j, by omega⟩
  rw [← sum_fiberwise_of_maps_to hm (fun j => diagonal (k.gcd j))]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f k) convolution
  change (phi * diagonal) k = (1 : ArithmeticFunction ℤ) k at h
  rw [one_apply_ne (by omega : k ≠ 1), mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun x y => phi x * diagonal y)] at h
  rw [← h]
  apply sum_congr rfl
  intro d hd
  have hconst : (∑ j ∈ (range k).filter (fun j => k.gcd j = d), diagonal (k.gcd j)) =
      ∑ j ∈ (range k).filter (fun j => k.gcd j = d), diagonal d := by
    apply sum_congr rfl
    intro j hj
    rw [(mem_filter.mp hj).2]
  rw [hconst, sum_const, nsmul_eq_mul, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
  rfl

private theorem slidingSum (k : ℕ) (hk : 1 < k) (s : ℕ) :
    (∑ j ∈ range k, diagonal (k.gcd (s + j))) = 0 := by
  induction s with
  | zero => simpa using baseSum k hk
  | succ s ih =>
    let l := k - 1
    have hl : l + 1 = k := by dsimp [l]; omega
    have hb : (∑ j ∈ range (l + 1), diagonal (k.gcd (s + j))) = 0 := by
      simpa only [hl] using ih
    rw [sum_range_succ'] at hb
    rw [← hl] at ⊢
    rw [sum_range_succ]
    have hlast : k.gcd (s + (1 + l)) = k.gcd s := by
      rw [show s + (1 + l) = s + k by omega, Nat.gcd_add_self_right]
    simpa only [hl, Nat.succ_eq_add_one, hlast, Nat.add_zero, Nat.add_left_comm,
      Nat.add_assoc, Nat.add_comm] using hb

private theorem diagonalRec (k m : ℕ) (hk : 1 < k) (hm : k ≤ m + 1) :
    diagonal (k.gcd (m + 1)) = -(∑ j ∈ range (k - 1), diagonal (k.gcd (m - j))) := by
  let s := m + 2 - k
  let l := k - 1
  have hl : l + 1 = k := by dsimp [l]; omega
  have hwindow : (∑ j ∈ range (l + 1), diagonal (k.gcd (s + j))) = 0 := by
    simpa only [hl] using slidingSum k hk s
  rw [sum_range_succ, show s + l = m + 1 by dsimp [s, l]; omega] at hwindow
  have hfront : (∑ j ∈ range l, diagonal (k.gcd (s + j))) =
      ∑ j ∈ range l, diagonal (k.gcd (m - j)) := by
    rw [← sum_range_reflect (fun j => diagonal (k.gcd (s + j))) l]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show s + (l - 1 - j) = m - j by dsimp [s, l] at *; omega]
  rw [hfront] at hwindow
  linarith

private theorem auxLength (k : ℕ) (init : ℕ → ℤ) : ∀ m,
    (tColAux k init m).length = m + 1
  | 0 => rfl
  | m + 1 => by simp [tColAux, auxLength k init m, Nat.add_assoc]

private theorem auxGet (k : ℕ) (init : ℕ → ℤ) (m i : ℕ) (hi : i ≤ m) :
    (tColAux k init m).getD i 0 = (tColAux k init i).getD i 0 := by
  induction m with
  | zero =>
    have hh : i = 0 := by omega
    subst i
    rfl
  | succ m ih =>
    by_cases he : i = m + 1
    · subst i
      rfl
    · rw [tColAux, List.getD_append]
      · exact ih (by omega)
      · rw [auxLength]
        omega

private theorem auxCorrect (k : ℕ) (hk : 1 < k) (init : ℕ → ℤ)
    (hinit : ∀ i, 0 < i → i < k → init i = diagonal (k.gcd i)) :
    ∀ m, 0 < m → (tColAux k init m).getD m 0 = diagonal (k.gcd m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    cases m with
    | zero => omega
    | succ m =>
      rw [tColAux, List.getD_append_right]
      · rw [auxLength, Nat.sub_self]
        change (if m + 1 < k then init (m + 1) else
          -(∑ j ∈ range (k - 1), (tColAux k init m).getD (m - j) 0)) = _
        split_ifs with ht
        · exact hinit _ hm ht
        · rw [diagonalRec k m hk (by omega)]
          congr 1
          apply sum_congr rfl
          intro j hj
          have hj' := mem_range.mp hj
          rw [auxGet k init m (m - j) (by omega)]
          exact ih (m - j) (by omega) (by omega)
      · rw [auxLength]

private theorem colsLength : ∀ k, (tCols k).length = k + 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp [tCols, colsLength (k + 1), Nat.add_assoc]

private theorem colsGet (k i : ℕ) (hi : i ≤ k) :
    (tCols k).getD i (fun _ => 0) = (tCols i).getD i (fun _ => 0) := by
  induction k with
  | zero =>
    have hh : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    by_cases he : i = k + 1
    · subst i
      rfl
    · cases k with
      | zero =>
        have hh : i = 0 := by omega
        subst i
        rfl
      | succ k =>
        rw [show k + 1 + 1 = k + 2 by omega, tCols, List.getD_append]
        · exact ih (by omega)
        · rw [colsLength]
          omega

private theorem columnCorrect (k : ℕ) : ∀ n, 0 < k → 0 < n →
    ((tCols k).getD k (fun _ => 0)) n = diagonal (k.gcd n) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk hn
    rcases k with _ | _ | k
    · omega
    · simp [tCols, diagonal_one]
    · rw [show k + 1 + 1 = k + 2 by omega, tCols, List.getD_append_right]
      · rw [colsLength, show k + 2 - (k + 1 + 1) = 0 by omega]
        change (tColAux (k + 2)
          (fun j => ((tCols (k + 1)).getD j (fun _ => 0)) (k + 2)) n).getD n 0 = _
        apply auxCorrect _ (by omega) _ _ n hn
        intro i hi hi'
        rw [colsGet (k + 1) i (by omega), Nat.gcd_comm (k + 2) i]
        exact ih i hi' (k + 2) hi (by omega)
      · rw [colsLength]

private theorem gcdFormula (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    T n k = diagonal (n.gcd k) := by
  unfold T
  split
  · rw [Nat.gcd_comm]
    exact columnCorrect k n hk hn
  · exact columnCorrect n k hn hk

private theorem nonzero (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : T n k ≠ 0 := by
  rw [gcdFormula n k (by omega) (by omega)]
  exact diagonal_ne_zero (Nat.gcd_pos_of_pos_left k (by omega))

private theorem diagAF_eq_diagonal : diagAF = diagonal := by
  ext n
  rcases n with _ | n
  · simp [diagAF]
  · simp only [diagAF, Nat.succ_ne_zero, ↓reduceIte, ArithmeticFunction.coe_mk]
    rw [gcdFormula (n + 1) (n + 1) (by omega) (by omega), Nat.gcd_self]

private theorem diag_part :
    phi * diagAF = 1 ∧ diagAF * phi = 1 ∧
      (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → T n k = T (n.gcd k) (n.gcd k)) ∧
      (∀ n : ℕ, 1 ≤ n → T n n = ∏ p ∈ n.primeFactors, (1 - (p : ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diagAF_eq_diagonal]; exact convolution
  · rw [mul_comm, diagAF_eq_diagonal]; exact convolution
  · intro n k hn hk
    have hg : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k (by omega)
    rw [gcdFormula n k (by omega) (by omega), gcdFormula (n.gcd k) (n.gcd k) hg hg, Nat.gcd_self]
  · intro n hn
    rw [gcdFormula n n (by omega) (by omega), Nat.gcd_self, diagonal,
      prodPrimeFactors_apply (by omega)]

private theorem diagonal_eq_one_iff {d : ℕ} (hd : 1 ≤ d) : diagonal d = 1 ↔ d = 1 := by
  constructor
  · intro h
    by_contra hne
    have hd1 : 1 < d := by omega
    rw [diagonal, prodPrimeFactors_apply (by omega)] at h
    by_cases h2only : d.primeFactors = {2}
    · rw [h2only, prod_singleton] at h
      omega
    · have hex : ∃ p ∈ d.primeFactors, 3 ≤ p := by
        by_contra hall
        push Not at hall
        have hsub : d.primeFactors ⊆ {2} := by
          intro p hp
          have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          have hlt := hall p hp
          simp only [mem_singleton]
          omega
        have hne_pf : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hd1
        obtain ⟨p, hp⟩ := hne_pf
        have hp2 : p = 2 := mem_singleton.mp (hsub hp)
        apply h2only
        ext q
        constructor
        · exact fun hq => hsub hq
        · intro hq
          rw [mem_singleton.mp hq, ← hp2]
          exact hp
      obtain ⟨p, hp, hp3⟩ := hex
      have habs : (∏ q ∈ d.primeFactors, (1 - (q : ℤ))).natAbs =
          ∏ q ∈ d.primeFactors, (1 - (q : ℤ)).natAbs := by
        exact map_prod Int.natAbsHom _ _
      rw [h] at habs
      have hprod_ge : 2 ≤ ∏ q ∈ d.primeFactors, (1 - (q : ℤ)).natAbs := by
        rw [← Finset.mul_prod_erase _ _ hp]
        have h1 : 2 ≤ (1 - (p : ℤ)).natAbs := by omega
        have h2 : 1 ≤ ∏ q ∈ d.primeFactors.erase p, (1 - (q : ℤ)).natAbs := by
          apply Finset.one_le_prod'
          intro q hq
          have hq2 := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).two_le
          omega
        nlinarith
      norm_num at habs
      omega
  · rintro rfl
    exact diagonal_one

private theorem coprime_iff (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    T n k = 1 ↔ Nat.gcd n k = 1 := by
  rw [gcdFormula n k (by omega) (by omega)]
  exact diagonal_eq_one_iff (Nat.gcd_pos_of_pos_left k (by omega))

private def diagMob : ArithmeticFunction ℤ :=
  ⟨fun d => (moebius d : ℤ) * (d : ℤ), by simp⟩

private theorem diagonal_eq_sum_moebius_clean (m : ℕ) :
    diagonal m = ∑ d ∈ m.divisors, (moebius d : ℤ) * (d : ℤ) := by
  have heq : diagonal = diagMob * (zeta : ArithmeticFunction ℤ) := by
    have hdiag_mul : diagonal.IsMultiplicative := IsMultiplicative.prodPrimeFactors _
    have hdm_mul : diagMob.IsMultiplicative := by
      refine ⟨by simp [diagMob], ?_⟩
      intro a b hab
      simp only [diagMob, ArithmeticFunction.coe_mk]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab, Nat.cast_mul]
      ring
    have hrhs_mul : (diagMob * (zeta : ArithmeticFunction ℤ)).IsMultiplicative :=
      hdm_mul.mul isMultiplicative_zeta.natCast
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ hdiag_mul _ hrhs_mul).mpr
    intro p e hp
    cases e with
    | zero =>
      simp [diagonal_one, hrhs_mul.map_one]
    | succ e =>
      rw [diagonal_pow hp (by omega), mul_apply,
        Nat.sum_divisorsAntidiagonal (fun x y => diagMob x * (zeta : ArithmeticFunction ℤ) y),
        Nat.sum_divisors_prime_pow hp]
      have hterm : ∀ i ∈ range (e + 2),
          diagMob (p ^ i) * (zeta : ArithmeticFunction ℤ) (p ^ (e + 1) / p ^ i) =
            (moebius (p ^ i) : ℤ) * ((p ^ i : ℕ) : ℤ) := by
        intro i hi
        have hi' := mem_range.mp hi
        have hdiv : p ^ (e + 1) / p ^ i ≠ 0 := by
          rw [Nat.pow_div (by omega) hp.pos]
          exact pow_ne_zero _ hp.ne_zero
        simp [diagMob, natCoe_apply, zeta_apply, hdiv]
      rw [sum_congr rfl hterm, sum_range_succ', sum_range_succ']
      have hrest : ∑ i ∈ range e, (moebius (p ^ (i + 2)) : ℤ) * ((p ^ (i + 2) : ℕ) : ℤ) = 0 := by
        apply sum_eq_zero
        intro i _
        have hsq : ¬ Squarefree (p ^ (i + 2)) := by
          intro hsf
          have hdvd : p * p ∣ p ^ (i + 2) := by
            rw [show p ^ (i + 2) = p * p * p ^ i by ring]
            exact dvd_mul_right _ _
          exact Nat.isUnit_iff.not.mpr hp.ne_one (hsf p hdvd)
        rw [moebius_eq_zero_of_not_squarefree hsq]
        simp
      rw [hrest, zero_add, pow_one, pow_zero, moebius_apply_prime hp, moebius_apply_one]
      simp
      ring
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) heq
  rcases m with _ | m
  · simp [diagonal]
  · rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => diagMob x * (zeta : ArithmeticFunction ℤ) y)] at h
    rw [h]
    apply sum_congr rfl
    intro d hd
    have hdiv : (m + 1) / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)).ne'
    simp [diagMob, natCoe_apply, zeta_apply, hdiv]

private noncomputable def H (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)

private theorem partial_sum_eq (k N : ℕ) (hk : 1 ≤ k) :
    (∑ n ∈ Finset.Icc 1 N, (T n k : ℝ) / (n : ℝ)) =
      ∑ d ∈ k.divisors, (moebius d : ℝ) * H (N / d) := by
  have hT : ∀ n ∈ Finset.Icc 1 N,
      (T n k : ℝ) / (n : ℝ) =
        ∑ d ∈ k.divisors, if d ∣ n then (moebius d : ℝ) * (d : ℝ) / (n : ℝ) else 0 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [gcdFormula n k (by omega) (by omega), diagonal_eq_sum_moebius_clean]
    push_cast
    rw [Finset.sum_div]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hdn, hdk⟩, _⟩
        exact ⟨⟨hdk, by omega⟩, hdn⟩
      · rintro ⟨⟨hdk, _⟩, hdn⟩
        exact ⟨⟨hdn, hdk⟩, (Nat.gcd_pos_of_pos_left k (by omega)).ne'⟩
    · intro d _
      rfl
  rw [Finset.sum_congr rfl hT, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  rw [← Finset.sum_filter]
  unfold H
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_Icc]
    refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
    have hle : d ≤ n := Nat.le_of_dvd (by omega) hn.2
    exact Nat.div_pos hle hd_pos
  · intro n1 hn1 n2 hn2 heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    have h1 := Nat.mul_div_cancel' hn1.2
    have h2 := Nat.mul_div_cancel' hn2.2
    rw [← h1, ← h2, heq]
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d m⟩
    · exact Nat.mul_pos hd_pos hm.1
    · calc
        d * m ≤ d * (N / d) := Nat.mul_le_mul_left d hm.2
        _ ≤ N := Nat.mul_div_le N d
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hmul : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hn.2).symm
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    rw [hmul]
    field_simp

private theorem log_inv_le (m : ℕ) (hm : 1 ≤ m) :
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hm_pos.ne'] at h1
  have heq : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = (1 : ℝ) / (m : ℝ) := by
    push_cast
    field_simp
    ring
  linarith

private theorem inv_le_log (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    positivity
  have h1 : Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at h1
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have heq : ((m - 1 : ℕ) : ℝ) / (m : ℝ) - 1 = -((1 : ℝ) / (m : ℝ)) := by
    rw [hcast]
    field_simp
    ring
  linarith

private theorem harmonic_diff_bounds (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) ≤ H b - H a ∧
      H b - H a ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  have hsub : H b - H a = ∑ m ∈ Finset.Icc (a + 1) b, (1 : ℝ) / (m : ℝ) := by
    unfold H
    have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega
    have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hsub]
  have htel_lo :
      ∑ m ∈ Finset.Icc (a + 1) b, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) =
        Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) := by
    have hIcc : Finset.Icc (a + 1) b = Finset.Ico (a + 1) (b + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    exact Finset.sum_Ico_sub (fun m => Real.log (m : ℝ)) (by omega : a + 1 ≤ b + 1)
  have htel_hi :
      ∑ m ∈ Finset.Icc (a + 1) b, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
        Real.log (b : ℝ) - Real.log (a : ℝ) := by
    have hshift :
        ∑ m ∈ Finset.Icc (a + 1) b, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Ico a b, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_Ico]; omega
      · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_Icc] at hm1 hm2; omega
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        refine ⟨m + 1, ?_, by omega⟩
        simp only [Finset.mem_Icc]; omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [show m - 1 + 1 = m by omega]
    rw [hshift]
    exact Finset.sum_Ico_sub (fun m => Real.log (m : ℝ)) hab
  constructor
  · rw [← htel_lo]
    apply Finset.sum_le_sum
    intro m hm
    exact log_inv_le m (by simp only [Finset.mem_Icc] at hm; omega)
  · rw [← htel_hi]
    apply Finset.sum_le_sum
    intro m hm
    exact inv_le_log m (by simp only [Finset.mem_Icc] at hm; omega)

private theorem tendsto_harmonic_diff (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun N : ℕ => H (N / d) - H N) atTop (nhds (-Real.log (d : ℝ))) := by
  have hhd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlo : Tendsto (fun N : ℕ => -(Real.log (N : ℝ) - Real.log ((N / d : ℕ) : ℝ)))
      atTop (nhds (-Real.log (d : ℝ))) := by
    have hratio : Tendsto (fun N : ℕ => (N : ℝ) / ((N / d : ℕ) : ℝ)) atTop (nhds (d : ℝ)) := by
      have hhi_lim : Tendsto (fun N : ℕ => (d : ℝ) * ((N : ℝ) / ((N : ℝ) - (d : ℝ))))
          atTop (nhds (d : ℝ)) := by
        have h0 : Tendsto (fun N : ℕ => (d : ℝ) / (N : ℝ)) atTop (nhds 0) :=
          (tendsto_const_nhds (x := (d : ℝ))).div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - (d : ℝ) / (N : ℝ)) atTop (nhds 1) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        have h2 : Tendsto (fun N : ℕ => (d : ℝ) / (1 - (d : ℝ) / (N : ℝ))) atTop (nhds (d : ℝ)) := by
          simpa only [div_eq_mul_inv, inv_one, mul_one] using
            (h1.inv₀ (by norm_num)).const_mul (d : ℝ)
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop d] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hNd : (N : ℝ) - (d : ℝ) ≠ 0 := by
          have : (d : ℝ) < (N : ℝ) := by exact_mod_cast hN
          linarith
        field_simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop d] with N hN
        have hq_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by
          have : 1 ≤ N / d := Nat.div_pos hN (by omega)
          positivity
        rw [le_div_iff₀ hq_pos]
        exact_mod_cast Nat.mul_div_le N d
      · filter_upwards [eventually_gt_atTop d] with N hN
        have hq_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by
          have : 1 ≤ N / d := Nat.div_pos (by omega) (by omega)
          positivity
        have hNd_pos : (0 : ℝ) < (N : ℝ) - (d : ℝ) := by
          have : (d : ℝ) < (N : ℝ) := by exact_mod_cast hN
          linarith
        have hmod : N < d * (N / d) + d := by
          have h1 := Nat.div_add_mod N d
          have h2 := Nat.mod_lt N (by omega : 0 < d)
          omega
        have hmodR : (N : ℝ) - (d : ℝ) ≤ (d : ℝ) * ((N / d : ℕ) : ℝ) := by
          have : (N : ℝ) < (d : ℝ) * ((N / d : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast hmod
          linarith
        rw [div_le_iff₀ hq_pos]
        calc
          (N : ℝ) = (N : ℝ) / ((N : ℝ) - (d : ℝ)) * ((N : ℝ) - (d : ℝ)) := by
            field_simp
          _ ≤ (N : ℝ) / ((N : ℝ) - (d : ℝ)) * ((d : ℝ) * ((N / d : ℕ) : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hmodR (by positivity)
          _ = (d : ℝ) * ((N : ℝ) / ((N : ℝ) - (d : ℝ))) * ((N / d : ℕ) : ℝ) := by ring
    have hlog := (Real.continuousAt_log hhd_pos.ne').tendsto.comp hratio
    have hneg := hlog.neg
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop d] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hq_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by
      have : 1 ≤ N / d := Nat.div_pos hN (by omega)
      positivity
    simp only [Function.comp_apply, Real.log_div hN_pos.ne' hq_pos.ne']
  have hhi : Tendsto (fun N : ℕ => -(Real.log ((N + 1 : ℕ) : ℝ) - Real.log ((N / d + 1 : ℕ) : ℝ)))
      atTop (nhds (-Real.log (d : ℝ))) := by
    have hratio : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / ((N / d + 1 : ℕ) : ℝ))
        atTop (nhds (d : ℝ)) := by
      have hlo_lim : Tendsto (fun N : ℕ => (d : ℝ) * ((N : ℝ) / ((N : ℝ) + (d : ℝ))))
          atTop (nhds (d : ℝ)) := by
        have h0 : Tendsto (fun N : ℕ => (d : ℝ) / (N : ℝ)) atTop (nhds 0) :=
          (tendsto_const_nhds (x := (d : ℝ))).div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun N : ℕ => (1 : ℝ) + (d : ℝ) / (N : ℝ)) atTop (nhds 1) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
        have h2 : Tendsto (fun N : ℕ => (d : ℝ) / (1 + (d : ℝ) / (N : ℝ))) atTop (nhds (d : ℝ)) := by
          simpa only [div_eq_mul_inv, inv_one, mul_one] using
            (h1.inv₀ (by norm_num)).const_mul (d : ℝ)
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hNd : (N : ℝ) + (d : ℝ) ≠ 0 := by positivity
        field_simp
      have hhi_lim : Tendsto (fun N : ℕ => (d : ℝ) * (((N : ℝ) + 1) / (N : ℝ)))
          atTop (nhds (d : ℝ)) := by
        have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun N : ℕ => (1 : ℝ) + (1 : ℝ) / (N : ℝ)) atTop (nhds 1) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
        have h2 : Tendsto (fun N : ℕ => (d : ℝ) * (1 + (1 : ℝ) / (N : ℝ))) atTop (nhds (d : ℝ)) := by
          simpa only [mul_one] using (tendsto_const_nhds (x := (d : ℝ))).mul h1
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        field_simp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hq_pos : (0 : ℝ) < ((N / d + 1 : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ hq_pos]
        have hle : d * (N / d + 1) ≤ N + d := by
          rw [Nat.mul_add, mul_one]
          have := Nat.mul_div_le N d
          omega
        have hleR : (d : ℝ) * ((N / d + 1 : ℕ) : ℝ) ≤ (N : ℝ) + (d : ℝ) := by exact_mod_cast hle
        calc
          (d : ℝ) * ((N : ℝ) / ((N : ℝ) + (d : ℝ))) * ((N / d + 1 : ℕ) : ℝ)
              = (N : ℝ) / ((N : ℝ) + (d : ℝ)) * ((d : ℝ) * ((N / d + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (N : ℝ) / ((N : ℝ) + (d : ℝ)) * ((N : ℝ) + (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hleR (by positivity)
          _ = (N : ℝ) := by field_simp
          _ ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      · filter_upwards [eventually_ge_atTop 1] with N hN
        have hq_pos : (0 : ℝ) < ((N / d + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hq_pos]
        have hgt : N ≤ d * (N / d + 1) := by
          rw [Nat.mul_add, mul_one]
          have h1 := Nat.div_add_mod N d
          have h2 := Nat.mod_lt N (by omega : 0 < d)
          omega
        have hgtR : (N : ℝ) ≤ (d : ℝ) * ((N / d + 1 : ℕ) : ℝ) := by exact_mod_cast hgt
        calc
          ((N + 1 : ℕ) : ℝ) = (((N : ℝ) + 1) / (N : ℝ)) * (N : ℝ) := by
            push_cast
            have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
            field_simp
          _ ≤ (((N : ℝ) + 1) / (N : ℝ)) * ((d : ℝ) * ((N / d + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hgtR (by positivity)
          _ = (d : ℝ) * (((N : ℝ) + 1) / (N : ℝ)) * ((N / d + 1 : ℕ) : ℝ) := by ring
    have hlog := (Real.continuousAt_log hhd_pos.ne').tendsto.comp hratio
    have hneg := hlog.neg
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    simp only [Function.comp_apply, Real.log_div (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)
      (by positivity : ((N / d + 1 : ℕ) : ℝ) ≠ 0)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop d] with N hN
    have hb := (harmonic_diff_bounds (N / d) N (Nat.div_pos hN (by omega)) (Nat.div_le_self N d)).2
    linarith
  · filter_upwards [eventually_ge_atTop d] with N hN
    have hb := (harmonic_diff_bounds (N / d) N (Nat.div_pos hN (by omega)) (Nat.div_le_self N d)).1
    linarith

private theorem sum_moebius_eq_zero (k : ℕ) (hk : 2 ≤ k) :
    (∑ d ∈ k.divisors, (moebius d : ℝ)) = 0 := by
  have hmz : (∑ d ∈ k.divisors, (moebius d : ℤ)) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f k) moebius_mul_coe_zeta
    rw [one_apply_ne (by omega : k ≠ 1), mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun x y => (moebius x : ℤ) * (zeta : ArithmeticFunction ℤ) y)] at h
    rw [← h]
    apply sum_congr rfl
    intro d hd
    have hdiv : k / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)).ne'
    simp [natCoe_apply, zeta_apply, hdiv]
  exact_mod_cast hmz

private theorem sum_moebius_log (k : ℕ) (hk : 2 ≤ k) :
    (∑ d ∈ k.divisors, (moebius d : ℝ) * (-Real.log (d : ℝ))) =
      ArithmeticFunction.vonMangoldt k := by
  have hmzR : (∑ d ∈ k.divisors, (moebius d : ℝ)) = 0 := sum_moebius_eq_zero k hk
  have hzm : (zeta : ArithmeticFunction ℝ) * (moebius : ArithmeticFunction ℝ) = 1 := by
    simp
  have hinv : (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) =
      (moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.log : ArithmeticFunction ℝ) := by
    have h1 := ArithmeticFunction.vonMangoldt_mul_zeta
    calc
      (vonMangoldt : ArithmeticFunction ℝ)
          = vonMangoldt * 1 := (mul_one _).symm
      _ = vonMangoldt * (zeta * (moebius : ArithmeticFunction ℝ)) := by rw [hzm]
      _ = (vonMangoldt * zeta) * (moebius : ArithmeticFunction ℝ) := by ring
      _ = (ArithmeticFunction.log : ArithmeticFunction ℝ) * (moebius : ArithmeticFunction ℝ) := by
            rw [h1]
      _ = (moebius : ArithmeticFunction ℝ) * (ArithmeticFunction.log : ArithmeticFunction ℝ) :=
            mul_comm _ _
  have hk_eq := congrArg (fun f : ArithmeticFunction ℝ => f k) hinv
  rw [mul_apply, Nat.sum_divisorsAntidiagonal
    (fun x y => (moebius : ArithmeticFunction ℝ) x * ArithmeticFunction.log y)] at hk_eq
  rw [hk_eq]
  have hstep :
      (∑ d ∈ k.divisors, (moebius : ArithmeticFunction ℝ) d * ArithmeticFunction.log (k / d)) =
      (∑ d ∈ k.divisors, (moebius d : ℝ) * Real.log (k : ℝ)) +
        ∑ d ∈ k.divisors, (moebius d : ℝ) * (-Real.log (d : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hdiv_cast : ((k / d : ℕ) : ℝ) = (k : ℝ) / (d : ℝ) := by
      rw [Nat.cast_div hdvd (by positivity)]
    simp only [intCoe_apply, log_apply, hdiv_cast,
      Real.log_div (by positivity : (k : ℝ) ≠ 0) (by positivity : (d : ℝ) ≠ 0)]
    ring
  rw [hstep, ← Finset.sum_mul, hmzR, zero_mul, zero_add]

private theorem mangoldt_tendsto (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (T n k : ℝ) / (n : ℝ))
      atTop (nhds (ArithmeticFunction.vonMangoldt k)) := by
  have hmzR : (∑ d ∈ k.divisors, (moebius d : ℝ)) = 0 := sum_moebius_eq_zero k hk
  have hrew : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (T n k : ℝ) / (n : ℝ)) =
      fun N : ℕ => ∑ d ∈ k.divisors, (moebius d : ℝ) * (H (N / d) - H N) := by
    funext N
    rw [partial_sum_eq k N (by omega)]
    have h0 : ∑ d ∈ k.divisors, (moebius d : ℝ) * H N = 0 := by
      rw [← Finset.sum_mul, hmzR, zero_mul]
    calc
      ∑ d ∈ k.divisors, (moebius d : ℝ) * H (N / d)
          = (∑ d ∈ k.divisors, (moebius d : ℝ) * H (N / d)) -
              ∑ d ∈ k.divisors, (moebius d : ℝ) * H N := by rw [h0, sub_zero]
      _ = ∑ d ∈ k.divisors, (moebius d : ℝ) * (H (N / d) - H N) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro d _; ring
  rw [hrew, ← sum_moebius_log k hk]
  exact tendsto_finsetSum k.divisors fun d hd =>
    (tendsto_harmonic_diff d (Nat.pos_of_mem_divisors hd)).const_mul (moebius d : ℝ)

end OMA.P_oeis_a191898_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a191898_c2.main :=
  ⟨OMA.P_oeis_a191898_c2.nonzero, OMA.P_oeis_a191898_c2.diag_part,
    OMA.P_oeis_a191898_c2.mangoldt_tendsto, OMA.P_oeis_a191898_c2.coprime_iff⟩
