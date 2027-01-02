import OMAStatements.S_mo_369122_c2
import Mathlib

/-!
# Proof of `mo-369122-c2` (MathOverflow 369122)

Complete resolution of all three questions in MathOverflow 369122 (Stanley Yao Xiao, 2020):
1. Perfect powers: reuses the elementary proof of `mo-369122` (by @marcusbuffett, PR #57279)
   showing that `P_k` exists for every `k`, `P_3 = (X * (X + 1) / 2) ^ 2`, and `P_k = Q ^ s`
   with `s ≥ 2` forces `k = 3`, without appealing to Catalan's conjecture / Mihăilescu's theorem.
2. Reducibility of `Q_k = P_k / (X * (X + 1))`: represents `P_k` uniformly via the Bernoulli
   polynomial `P_k(X) = (k + 1)⁻¹ * (B_{k+1}(X + 1) - bernoulli' (k + 1))`. This gives
   `X * (X + 1) ∣ P_k` for all `k ≥ 1`, `X ^ 2 ∣ P_k` for all odd `k ≥ 3` (hence `X ∣ Q_k`), and
   `(2 * X + 1) ∣ P_k` for all even `k ≥ 2` (hence `(2 * X + 1) ∣ Q_k`), proving
   `HasReducibleQuotient k ↔ 3 ≤ k` and `S(X) / X → 1`.
3. Square-freeness of `P_k` over `ℂ`: for odd `k ≥ 3`, `X ^ 2 ∣ P_k` rules out square-freeness.
   For `k = 0, 1` square-freeness is direct, and for even `k = 2 * m ≥ 2` we give a self-contained
   proof of Brillhart's 1969 theorem that `B_{2m+1}` and `B_{2m}` are coprime in `ℚ[X]`, using
   the 2-adic property `2 * B_{2r} ≡ 1 (mod 2)` in `ℤ_{(2)}` and reduction modulo `2` together
   with Gauss's lemma. Hence `IsSquarefreeOverComplex k ↔ Even k ∨ k = 1` and `T(X) / X → 1 / 2`.
-/

namespace OMA.P_mo_369122_c2

open OMA.S_mo_369122_c2 Polynomial Finset

/-! ### Section 1: Explicit Bernoulli representation and uniqueness of `P_k` -/

/-- Explicit formula for the power-sum polynomial `P_k` valid for all `k : ℕ`. -/
noncomputable def P_poly (k : ℕ) : Polynomial ℚ :=
  C (1 / ((k : ℚ) + 1)) * ((Polynomial.bernoulli (k + 1)).comp (X + 1) - C (bernoulli' (k + 1)))

private theorem P_poly_isPowerSum (k : ℕ) : IsPowerSum k (P_poly k) := by
  intro n
  induction n with
  | zero =>
    simp only [P_poly, Nat.cast_zero, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X,
      eval_one, zero_add, bernoulli_eval_one, sub_self, mul_zero]
    simp
  | succ n ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_add_one_right_eq_Icc, ← ih]
    simp only [P_poly, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    have hadd := Polynomial.bernoulli_eval_one_add (k + 1) ((n : ℚ) + 1)
    have hstep : ((n + 1 : ℕ) : ℚ) + 1 = 1 + ((n : ℚ) + 1) := by push_cast; ring
    rw [hstep, hadd]
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hk]
    ring

private theorem isPowerSum_unique {k : ℕ} {P₁ P₂ : Polynomial ℚ}
    (h1 : IsPowerSum k P₁) (h2 : IsPowerSum k P₂) : P₁ = P₂ := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective
  intro n
  simp only [Set.mem_ofPred_eq, h1 n, h2 n]

private theorem isPowerSum_eq_P_poly {k : ℕ} {P : Polynomial ℚ} (hP : IsPowerSum k P) :
    P = P_poly k :=
  isPowerSum_unique hP (P_poly_isPowerSum k)

private theorem bernoulli_monic_and_natDegree (n : ℕ) :
    (Polynomial.bernoulli n).Monic ∧ (Polynomial.bernoulli n).natDegree = n := by
  have hle : (Polynomial.bernoulli n).natDegree ≤ n := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
    intro m hm
    rw [Polynomial.coeff_bernoulli, if_neg (by omega)]
  have hcoeff : (Polynomial.bernoulli n).coeff n = 1 := by
    rw [Polynomial.coeff_bernoulli, if_pos (le_refl n), Nat.sub_self, _root_.bernoulli_zero,
      Nat.choose_self, Nat.cast_one, mul_one]
  have hge : n ≤ (Polynomial.bernoulli n).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; norm_num)
  have hdeg : (Polynomial.bernoulli n).natDegree = n := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff]

private theorem P_poly_natDegree (k : ℕ) : (P_poly k).natDegree = k + 1 := by
  have hbd := (bernoulli_monic_and_natDegree (k + 1)).2
  have hcomp_deg : ((Polynomial.bernoulli (k + 1)).comp (X + 1)).natDegree = k + 1 := by
    rw [Polynomial.natDegree_comp, hbd, ← map_one C, Polynomial.natDegree_X_add_C, mul_one]
  have hsub_deg :
      ((Polynomial.bernoulli (k + 1)).comp (X + 1) - C (bernoulli' (k + 1))).natDegree = k + 1 := by
    rw [Polynomial.natDegree_sub_C, hcomp_deg]
  have hsub_ne : (Polynomial.bernoulli (k + 1)).comp (X + 1) - C (bernoulli' (k + 1)) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hsub_deg
    omega
  have hc_ne : C (1 / ((k : ℚ) + 1)) ≠ 0 := by
    simp only [ne_eq, Polynomial.C_eq_zero, one_div, inv_eq_zero]
    positivity
  unfold P_poly
  rw [Polynomial.natDegree_mul hc_ne hsub_ne, Polynomial.natDegree_C, zero_add, hsub_deg]

private theorem P_poly_ne_zero (k : ℕ) : P_poly k ≠ 0 := by
  intro h0
  have h := P_poly_natDegree k
  rw [h0, Polynomial.natDegree_zero] at h
  omega

private theorem derivative_P_poly (k : ℕ) :
    Polynomial.derivative (P_poly k) = (Polynomial.bernoulli k).comp (X + 1) := by
  unfold P_poly
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_comp, Polynomial.derivative_bernoulli_add_one,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one, add_zero,
    one_mul]
  have h1 : (((k : ℚ[X]) + 1) * Polynomial.bernoulli k).comp (X + 1) =
      C ((k : ℚ) + 1) * (Polynomial.bernoulli k).comp (X + 1) := by
    rw [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.natCast_comp, Polynomial.one_comp,
      map_add, map_natCast, map_one]
  rw [h1, ← mul_assoc, ← map_mul]
  have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [one_div_mul_cancel hk, map_one, one_mul]

private theorem P_poly_zero : P_poly 0 = X := by
  symm
  apply isPowerSum_eq_P_poly
  intro n
  simp

private theorem P_poly_one : P_poly 1 = C (1 / 2 : ℚ) * (X * (X + 1)) := by
  symm
  apply isPowerSum_eq_P_poly
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_add_one_right_eq_Icc, ← ih]
    simp only [eval_mul, eval_C, eval_X, eval_add, eval_one]
    push_cast
    ring

private theorem P_poly_two : P_poly 2 = C (1 / 6 : ℚ) * (X * (X + 1) * (2 * X + 1)) := by
  symm
  apply isPowerSum_eq_P_poly
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_add_one_right_eq_Icc, ← ih]
    simp only [eval_mul, eval_C, eval_X, eval_add, eval_one, eval_ofNat]
    push_cast
    ring

/-! ### Section 2: Part (i) — Perfect powers (`mo-369122` by @marcusbuffett, PR #57279) -/

private theorem exists_P (k : ℕ) : ∃ P : Polynomial ℚ, IsPowerSum k P :=
  ⟨P_poly k, P_poly_isPowerSum k⟩

private theorem sum_cubes (n : ℕ) :
    ∑ m ∈ Icc 1 n, (m : ℚ) ^ 3 = ((n : ℚ) * (n + 1) / 2) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega),
      Finset.Ico_add_one_right_eq_Icc, ih]
    push_cast
    ring

private theorem cube_square (P : Polynomial ℚ) (hP : IsPowerSum 3 P) :
    ∃ Q : Polynomial ℚ, P = Q ^ 2 := by
  refine ⟨C (1 / 2 : ℚ) * X * (X + 1), ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℚ)) Nat.cast_injective
  intro n
  simp only [Set.mem_ofPred_eq, hP n, sum_cubes, eval_pow, eval_mul, eval_C, eval_X, eval_add,
    eval_one]
  ring

private theorem sq_eq (w k : ℕ) (h : w ^ 2 = 1 + 2 ^ k) : k = 3 := by
  have hw : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp at h
      exact absurd h.symm (by positivity)
    · exact hw
  have hmul : (w - 1) * (w + 1) = 2 ^ k := by
    have : (w - 1) * (w + 1) + 1 = w ^ 2 := by
      obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    omega
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ hmul)
  obtain ⟨j, hj, hj'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ hmul)
  have hk : 2 ^ i * 2 ^ j = 2 ^ k := by rw [← hi', ← hj', hmul]
  rw [← pow_add] at hk
  have hk' := Nat.pow_right_injective (le_refl 2) hk
  have hd : 2 ^ j = 2 ^ i + 2 := by omega
  rcases i with _ | _ | i
  · have : (2 : ℕ) ^ j % 2 = 1 := by rw [hd]; norm_num
    rcases j with _ | j
    · norm_num at hd
    · rw [pow_succ] at this; omega
  · have : j = 2 := by
      have h4 : (2 : ℕ) ^ j = 2 ^ 2 := by rw [hd]; norm_num
      exact Nat.pow_right_injective (le_refl 2) h4
    omega
  · rcases j with _ | _ | j
    · rw [pow_succ, pow_succ] at hd; norm_num at hd
    · rw [pow_succ, pow_succ] at hd; norm_num at hd
    · have e1 : (2 : ℕ) ^ (i + 1 + 1) = 2 ^ i * 2 * 2 := by ring
      have e2 : (2 : ℕ) ^ (j + 1 + 1) = 2 ^ j * 2 * 2 := by ring
      rw [e1, e2] at hd
      omega

private theorem int_pow_eq (y : ℤ) (s k : ℕ) (hs : 2 ≤ s) (h : y ^ s = 1 + 2 ^ k) : k = 3 := by
  rcases Nat.even_or_odd s with ⟨t, rfl⟩ | hodd
  · apply sq_eq (y ^ t).natAbs k
    have : ((y ^ t).natAbs : ℤ) ^ 2 = 1 + 2 ^ k := by
      rw [Int.natAbs_sq, ← pow_mul, mul_two, h]
    exact_mod_cast this
  · exfalso
    have hpos : 0 < y ^ s := by rw [h]; positivity
    have hy : 0 < y := hodd.pow_pos_iff.1 hpos
    have hk0 : k ≠ 0 := by
      rintro rfl
      have h2 : y ^ s = 2 := by rw [h]; norm_num
      have : (2 : ℤ) ^ s ≤ y ^ s := by
        rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | h2y
        · simp at h2
        · exact pow_le_pow_left₀ (by norm_num) h2y s
      have : (2 : ℤ) ^ 2 ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
      omega
    have hyodd : Odd y := by
      have : Odd (y ^ s) := by
        rw [h]; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact ⟨2 ^ k', by ring⟩
      exact (Int.odd_pow.1 this).resolve_right (by omega)
    set g := ∑ i ∈ range s, y ^ i with hg
    have hgm : g * (y - 1) = 2 ^ k := by rw [hg, geom_sum_mul, h]; ring
    have hgodd : Odd g := by
      have : ∀ n : ℕ, Odd (∑ i ∈ range n, y ^ i) ↔ Odd n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, Int.odd_add, Nat.odd_add_one, ← ih]
          have : ¬ Even (y ^ n) := Int.not_even_iff_odd.2 hyodd.pow
          tauto
      exact (this s).2 hodd
    have hy2 : 2 ≤ y := by
      rcases (show y = 1 ∨ 2 ≤ y by omega) with rfl | h2y
      · simp at h
      · exact h2y
    have hg2 : 1 + y ≤ g := by
      obtain ⟨u, rfl⟩ : ∃ u, s = u + 2 := ⟨s - 2, by omega⟩
      rw [hg, sum_range_succ, sum_range_succ]
      have h1 : 1 ≤ y ^ u := one_le_pow₀ (by omega)
      have h2 : y ≤ y ^ (u + 1) := le_self_pow₀ (by omega) (by omega)
      have h3 : 0 ≤ ∑ i ∈ range u, y ^ i := Finset.sum_nonneg fun i _ => by positivity
      linarith
    have hgpos : 0 < g := by omega
    have hdvd : g.natAbs ∣ 2 ^ k := by
      have : (g.natAbs : ℤ) ∣ (2 : ℤ) ^ k := by
        rw [Int.natAbs_of_nonneg hgpos.le]; exact Dvd.intro _ hgm
      exact_mod_cast this
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    have hgn : (g.natAbs : ℤ) = g := Int.natAbs_of_nonneg hgpos.le
    rcases i with _ | i
    · simp at hi; omega
    · have : Even g := by
        rw [← hgn, hi]; push_cast; exact ⟨2 ^ i, by ring⟩
      exact (Int.not_even_iff_odd.2 hgodd) this

private theorem only_cube (k s : ℕ) (hs : 2 ≤ s) (P Q : Polynomial ℚ) (hP : IsPowerSum k P)
    (hPQ : P = Q ^ s) : k = 3 := by
  have h2 : (Q.eval 2) ^ s = 1 + 2 ^ k := by
    have := hP 2
    rw [hPQ, eval_pow] at this
    rw [show ((2 : ℕ) : ℚ) = 2 by norm_num] at this
    rw [this, show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide, Finset.sum_pair (by norm_num)]
    push_cast
    ring
  obtain ⟨y, hy⟩ : ∃ y : ℤ, Q.eval 2 = y := by
    by_contra hn
    have hx : ((Q.eval 2 : ℚ) : ℝ) ^ s = ((1 + 2 ^ k : ℤ) : ℝ) := by
      have := congrArg (fun r : ℚ => (r : ℝ)) h2
      push_cast at this ⊢
      exact this
    exact Rat.not_irrational _ (irrational_nrt_of_notint_nrt s _ hx
      (fun ⟨y, hy'⟩ => hn ⟨y, by exact_mod_cast hy'⟩) (by omega))
  rw [hy] at h2
  exact int_pow_eq y s k hs (by exact_mod_cast h2)

/-! ### Section 3: Part (ii) — Divisibility, reducibility of `Q_k`, and `S(X) / X → 1` -/

private theorem X_dvd_P_poly (k : ℕ) : X ∣ P_poly k := by
  rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
  have h := P_poly_isPowerSum k 0
  simpa using h

private theorem X_add_one_dvd_P_poly {k : ℕ} (hk : 1 ≤ k) : (X + 1) ∣ P_poly k := by
  have hsub : X + 1 = X - C (-1 : ℚ) := by simp [sub_neg_eq_add]
  rw [hsub, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
  simp only [P_poly, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one,
    neg_add_cancel, bernoulli_eval_zero]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), sub_self, mul_zero]

private theorem isCoprime_X_X_add_one : IsCoprime (X : ℚ[X]) (X + 1) :=
  ⟨-1, 1, by ring⟩

private theorem X_mul_X_add_one_dvd_P_poly {k : ℕ} (hk : 1 ≤ k) :
    X * (X + 1) ∣ P_poly k :=
  isCoprime_X_X_add_one.mul_dvd (X_dvd_P_poly k) (X_add_one_dvd_P_poly hk)

private theorem X_sq_dvd_P_poly_of_odd {k : ℕ} (hodd : Odd k) (hk : 3 ≤ k) :
    X ^ 2 ∣ P_poly k := by
  obtain ⟨R, hR⟩ := X_dvd_P_poly k
  have hderiv : (Polynomial.derivative (P_poly k)).eval 0 = 0 := by
    rw [derivative_P_poly, eval_comp, eval_add, eval_X, eval_one, zero_add, bernoulli_eval_one,
      bernoulli'_eq_zero_of_odd hodd (by omega)]
  have hR0 : R.eval 0 = 0 := by
    rw [hR, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, eval_add, eval_mul,
      eval_X, zero_mul, add_zero] at hderiv
    exact hderiv
  obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.2 hR0
  refine ⟨S, ?_⟩
  rw [hR, hS, map_zero, sub_zero]
  ring

private theorem two_X_add_one_dvd_P_poly_of_even {k : ℕ} (heven : Even k) (hk : 2 ≤ k) :
    (2 * X + 1) ∣ P_poly k := by
  have hodd : Odd (k + 1) := heven.add_one
  have hb0 : (Polynomial.bernoulli (k + 1)).eval (1 / 2 : ℚ) = 0 := by
    have hsym := Polynomial.bernoulli_eval_one_sub (k + 1) (1 / 2 : ℚ)
    have hhalf : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, hodd.neg_one_pow] at hsym
    linarith
  have hroot : (P_poly k).eval (-1 / 2 : ℚ) = 0 := by
    simp only [P_poly, eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    have hhalf : (-1 / 2 : ℚ) + 1 = 1 / 2 := by norm_num
    rw [hhalf, hb0, bernoulli'_eq_zero_of_odd hodd (by omega), sub_self, mul_zero]
  obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  refine ⟨C (1 / 2 : ℚ) * R, ?_⟩
  have hlin : (2 * X + 1 : ℚ[X]) * C (1 / 2 : ℚ) = X - C (-1 / 2 : ℚ) := by
    have h2 : (2 : ℚ[X]) * C (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    have h1 : C (1 / 2 : ℚ) = -C (-1 / 2 : ℚ) := by
      rw [← map_neg]; norm_num
    calc (2 * X + 1 : ℚ[X]) * C (1 / 2 : ℚ)
        = (2 * C (1 / 2 : ℚ)) * X + C (1 / 2 : ℚ) := by ring
      _ = 1 * X + (-C (-1 / 2 : ℚ)) := by rw [h2, h1]
      _ = X - C (-1 / 2 : ℚ) := by ring
  calc P_poly k = (X - C (-1 / 2 : ℚ)) * R := hR
    _ = ((2 * X + 1) * C (1 / 2 : ℚ)) * R := by rw [hlin]
    _ = (2 * X + 1) * (C (1 / 2 : ℚ) * R) := by ring

private theorem isReducible_of_factor {Q A B : ℚ[X]} (hQ : Q = A * B)
    (hA : 1 ≤ A.natDegree) (hB : 1 ≤ B.natDegree) : IsReducible Q := by
  have hAne : A ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hA; omega
  have hBne : B ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hB; omega
  have hAnu : ¬ IsUnit A := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hBnu : ¬ IsUnit B := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ]; exact mul_ne_zero hAne hBne
  · intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hQ, Polynomial.natDegree_mul hAne hBne] at hd
    omega
  · intro hirr
    rcases hirr.isUnit_or_isUnit hQ with hu | hu
    · exact hAnu hu
    · exact hBnu hu

private theorem hasReducibleQuotient_iff (k : ℕ) : HasReducibleQuotient k ↔ 3 ≤ k := by
  constructor
  · rintro ⟨P, Q, hP, hPQ, hQne, hQnu, hQni⟩
    rw [isPowerSum_eq_P_poly hP] at hPQ
    by_contra hlt
    push Not at hlt
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · rw [P_poly_zero] at hPQ
      have hdeg := congrArg Polynomial.natDegree hPQ
      have hX1_deg : (X + 1 : ℚ[X]).natDegree = 1 := by
        rw [← map_one C, Polynomial.natDegree_X_add_C]
      have hX1_ne : (X + 1 : ℚ[X]) ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hX1_deg; omega
      have hXX1 : (X * (X + 1) : ℚ[X]).natDegree = 2 := by
        rw [Polynomial.natDegree_mul X_ne_zero hX1_ne, Polynomial.natDegree_X, hX1_deg]
      have hXX1_ne : (X * (X + 1) : ℚ[X]) ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hXX1; omega
      rw [Polynomial.natDegree_X, Polynomial.natDegree_mul hXX1_ne hQne, hXX1] at hdeg
      omega
    · rw [P_poly_one] at hPQ
      have hXX1_ne : (X * (X + 1) : ℚ[X]) ≠ 0 := by
        intro h0; have := congrArg (eval 1) h0; simp at this
      have hQeq : Q = C (1 / 2 : ℚ) := by
        apply mul_left_cancel₀ hXX1_ne
        rw [← hPQ]; ring
      rw [hQeq] at hQnu
      exact hQnu (Polynomial.isUnit_C.2 (by norm_num))
    · rw [P_poly_two] at hPQ
      have hXX1_ne : (X * (X + 1) : ℚ[X]) ≠ 0 := by
        intro h0; have := congrArg (eval 1) h0; simp at this
      have hQeq : Q = C (1 / 6 : ℚ) * (2 * X + 1) := by
        apply mul_left_cancel₀ hXX1_ne
        rw [← hPQ]; ring
      have h2X_nd : (2 * X + 1 : ℚ[X]).natDegree = 1 := by
        have h2X : (2 * X + 1 : ℚ[X]) = C (2 : ℚ) * X + C 1 := by rw [map_ofNat, map_one]
        rw [h2X, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0), Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0),
            Polynomial.natDegree_X]; omega
      have hQ_nd : Q.natDegree = 1 := by
        rw [hQeq, Polynomial.natDegree_C_mul (by norm_num : (1 / 6 : ℚ) ≠ 0), h2X_nd]
      have hdeg : Q.degree = 1 := by
        rw [Polynomial.degree_eq_natDegree hQne, hQ_nd]; rfl
      exact hQni (Polynomial.irreducible_of_degree_eq_one hdeg)
  · intro hk
    obtain ⟨Q, hQ⟩ := X_mul_X_add_one_dvd_P_poly (by omega : 1 ≤ k)
    refine ⟨P_poly k, Q, P_poly_isPowerSum k, hQ, ?_⟩
    have hQne : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ; exact P_poly_ne_zero k hQ
    have hX1_deg : (X + 1 : ℚ[X]).natDegree = 1 := by
      rw [← map_one C, Polynomial.natDegree_X_add_C]
    have hX1_ne : (X + 1 : ℚ[X]) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hX1_deg; omega
    have hXX1_deg : (X * (X + 1) : ℚ[X]).natDegree = 2 := by
      rw [Polynomial.natDegree_mul X_ne_zero hX1_ne, Polynomial.natDegree_X, hX1_deg]
    have hXX1_ne : (X * (X + 1) : ℚ[X]) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hXX1_deg; omega
    have hQdeg : Q.natDegree = k - 1 := by
      have hd := P_poly_natDegree k
      rw [hQ, Polynomial.natDegree_mul hXX1_ne hQne, hXX1_deg] at hd
      omega
    rcases Nat.even_or_odd k with heven | hodd
    · have hdvd : (2 * X + 1) ∣ X * (X + 1) * Q := by
        rw [← hQ]; exact two_X_add_one_dvd_P_poly_of_even heven (by omega)
      have hcop1 : IsCoprime (2 * X + 1 : ℚ[X]) X := ⟨1, -2, by ring⟩
      have hcop2 : IsCoprime (2 * X + 1 : ℚ[X]) (X + 1) := ⟨-1, 2, by ring⟩
      have hcop : IsCoprime (2 * X + 1 : ℚ[X]) (X * (X + 1)) := hcop1.mul_right hcop2
      obtain ⟨R, hR⟩ := hcop.dvd_of_dvd_mul_left hdvd
      have h2X_deg : (2 * X + 1 : ℚ[X]).natDegree = 1 := by
        have h2X : (2 * X + 1 : ℚ[X]) = C (2 : ℚ) * X + C 1 := by rw [map_ofNat, map_one]
        rw [h2X, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · rw [Polynomial.natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0), Polynomial.natDegree_X]
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul (by norm_num : (2 : ℚ) ≠ 0),
            Polynomial.natDegree_X]; omega
      have h2X_ne : (2 * X + 1 : ℚ[X]) ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at h2X_deg; omega
      have hRne : R ≠ 0 := by intro h0; rw [h0, mul_zero] at hR; exact hQne hR
      have hRdeg : 1 ≤ R.natDegree := by
        rw [hR, Polynomial.natDegree_mul h2X_ne hRne, h2X_deg] at hQdeg
        omega
      exact isReducible_of_factor hR (by omega) hRdeg
    · have hdvd : X ^ 2 ∣ X * (X + 1) * Q := by
        rw [← hQ]; exact X_sq_dvd_P_poly_of_odd hodd hk
      have hXdvd : X ∣ (X + 1) * Q := by
        obtain ⟨W, hW⟩ := hdvd
        refine ⟨W, mul_left_cancel₀ X_ne_zero ?_⟩
        calc X * ((X + 1) * Q) = X * (X + 1) * Q := by ring
          _ = X ^ 2 * W := hW
          _ = X * (X * W) := by ring
      obtain ⟨R, hR⟩ := isCoprime_X_X_add_one.dvd_of_dvd_mul_left hXdvd
      have hRne : R ≠ 0 := by intro h0; rw [h0, mul_zero] at hR; exact hQne hR
      have hRdeg : 1 ≤ R.natDegree := by
        rw [hR, Polynomial.natDegree_mul X_ne_zero hRne, Polynomial.natDegree_X] at hQdeg
        omega
      exact isReducible_of_factor hR (by rw [Polynomial.natDegree_X]) hRdeg

private theorem S_eq (X : ℕ) (hX : 2 ≤ X) : S X = X - 2 := by
  classical
  unfold S
  have hfilt : (Finset.Icc 1 X).filter HasReducibleQuotient = Finset.Icc 3 X := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hasReducibleQuotient_iff]
    omega
  rw [hfilt, Nat.card_Icc]
  omega

private theorem tendsto_S :
    Filter.Tendsto (fun X : ℕ => (S X : ℝ) / (X : ℝ)) Filter.atTop (nhds (1 : ℝ)) := by
  have hlim : Filter.Tendsto (fun X : ℕ => (1 : ℝ) - 2 / (X : ℝ)) Filter.atTop (nhds (1 : ℝ)) := by
    have h0 : Filter.Tendsto (fun X : ℕ => (2 : ℝ) / (X : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with X hX
  rw [S_eq X hX]
  have hXpos : (X : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hX, Nat.cast_ofNat]
  field_simp [hXpos]

/-! ### Section 4: Part (iii) — Brillhart's theorem, square-freeness over `ℂ`, and `T(X) / X → 1/2` -/

private theorem odd_cast_zmod2 {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  rcases hn with ⟨k, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]
  ring

private theorem even_cast_zmod2 {n : ℕ} (hn : Even n) : (n : ZMod 2) = 0 := by
  rcases hn with ⟨k, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [show (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) by ring, h2, zero_mul]

private theorem odd_int_cast_zmod2 {a : ℤ} (ha : Odd a) : (a : ZMod 2) = 1 := by
  rcases ha with ⟨k, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]
  ring

private theorem even_int_cast_zmod2 {a : ℤ} (ha : Even a) : (a : ZMod 2) = 0 := by
  rcases ha with ⟨k, rfl⟩
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [show (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) by ring, h2, zero_mul]

private theorem zmod2_eq_one_iff_odd_int (a : ℤ) : (a : ZMod 2) = 1 ↔ Odd a := by
  constructor
  · intro h
    rcases Int.even_or_odd a with he | ho
    · rw [even_int_cast_zmod2 he] at h; exact absurd h (by decide)
    · exact ho
  · exact odd_int_cast_zmod2

private theorem zmod2_eq_zero_iff_even_int (a : ℤ) : (a : ZMod 2) = 0 ↔ Even a := by
  constructor
  · intro h
    rcases Int.even_or_odd a with he | ho
    · exact he
    · rw [odd_int_cast_zmod2 ho] at h; exact absurd h (by decide)
  · exact even_int_cast_zmod2

/-- Rational numbers with odd denominator (`ℤ_{(2)}`). -/
private def IsTwoInt (q : ℚ) : Prop := Odd q.den

private theorem isTwoInt_of_eq {q : ℚ} {a : ℤ} {b : ℕ} (hb : Odd b) (hq : q = (a : ℚ) / (b : ℚ)) :
    IsTwoInt q ∧ (q.num : ZMod 2) = (a : ZMod 2) := by
  have hbne : (b : ℚ) ≠ 0 := by
    intro h0
    have hb0 : b = 0 := by exact_mod_cast h0
    rw [hb0] at hb
    exact (Nat.not_odd_iff_even.2 ⟨0, rfl⟩) hb
  have hmul : (q.num : ℤ) * (b : ℤ) = a * (q.den : ℤ) := by
    have hq' : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
      rw [Rat.num_div_den, hq]
    have hdne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    have hq'' : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp [hdne, hbne] at hq'
      linarith
    exact_mod_cast hq''
  have hdvd : (q.den : ℕ) ∣ b := by
    have h1 : (q.den : ℤ) ∣ (q.num : ℤ) * (b : ℤ) := ⟨a, by linarith⟩
    have hcop : IsCoprime (q.den : ℤ) (q.num : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using q.reduced.symm)
    have h2 : (q.den : ℤ) ∣ (b : ℤ) := hcop.dvd_of_dvd_mul_left h1
    exact_mod_cast h2
  have hden_odd : Odd q.den := by
    rcases hdvd with ⟨c, hc⟩
    rw [hc, Nat.odd_mul] at hb
    exact hb.1
  refine ⟨hden_odd, ?_⟩
  have hcast := congrArg (Int.castRingHom (ZMod 2)) hmul
  simp only [map_mul, map_natCast, odd_cast_zmod2 hb, odd_cast_zmod2 hden_odd, mul_one] at hcast
  exact hcast

private theorem isTwoInt_int (a : ℤ) : IsTwoInt (a : ℚ) ∧ ((a : ℚ).num : ZMod 2) = (a : ZMod 2) :=
  isTwoInt_of_eq (a := a) (b := 1) odd_one (by simp)

private theorem isTwoInt_add {q₁ q₂ : ℚ} (h1 : IsTwoInt q₁) (h2 : IsTwoInt q₂) :
    IsTwoInt (q₁ + q₂) ∧ ((q₁ + q₂).num : ZMod 2) = (q₁.num : ZMod 2) + (q₂.num : ZMod 2) := by
  have hb : Odd (q₁.den * q₂.den) := h1.mul h2
  have heq : q₁ + q₂ =
      (((q₁.num : ℤ) * (q₂.den : ℤ) + (q₂.num : ℤ) * (q₁.den : ℤ) : ℤ) : ℚ) /
        ((q₁.den * q₂.den : ℕ) : ℚ) := by
    have hd1 : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q₁.den_nz
    have hd2 : (q₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q₂.den_nz
    conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    push_cast
    field_simp [hd1, hd2]
  have ⟨hden, hmod⟩ := isTwoInt_of_eq hb heq
  refine ⟨hden, ?_⟩
  rw [hmod]
  push_cast
  rw [odd_cast_zmod2 h1, odd_cast_zmod2 h2]
  ring

private theorem isTwoInt_mul {q₁ q₂ : ℚ} (h1 : IsTwoInt q₁) (h2 : IsTwoInt q₂) :
    IsTwoInt (q₁ * q₂) ∧ ((q₁ * q₂).num : ZMod 2) = (q₁.num : ZMod 2) * (q₂.num : ZMod 2) := by
  have hb : Odd (q₁.den * q₂.den) := h1.mul h2
  have heq : q₁ * q₂ = (((q₁.num : ℤ) * (q₂.num : ℤ) : ℤ) : ℚ) / ((q₁.den * q₂.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂]
    push_cast
    ring
  have ⟨hden, hmod⟩ := isTwoInt_of_eq hb heq
  refine ⟨hden, ?_⟩
  rw [hmod]
  push_cast
  rfl

private theorem isTwoInt_neg {q : ℚ} (h : IsTwoInt q) :
    IsTwoInt (-q) ∧ ((-q).num : ZMod 2) = -(q.num : ZMod 2) := by
  have heq : -q = ((-q.num : ℤ) : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    ring
  have ⟨hden, hmod⟩ := isTwoInt_of_eq h heq
  refine ⟨hden, ?_⟩
  rw [hmod]
  push_cast
  rfl

private theorem isTwoInt_div_odd {q : ℚ} {n : ℕ} (hq : IsTwoInt q) (hn : Odd n) :
    IsTwoInt (q / (n : ℚ)) ∧ ((q / (n : ℚ)).num : ZMod 2) = (q.num : ZMod 2) := by
  have hb : Odd (q.den * n) := hq.mul hn
  have heq : q / (n : ℚ) = (q.num : ℚ) / ((q.den * n : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    ring
  exact isTwoInt_of_eq hb heq

private theorem isTwoInt_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsTwoInt (f i)) :
    IsTwoInt (∑ i ∈ s, f i) ∧
      ((∑ i ∈ s, f i).num : ZMod 2) = ∑ i ∈ s, ((f i).num : ZMod 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := isTwoInt_int 0
    simpa using h0
  | insert a s ha ih =>
    have hf1 : IsTwoInt (f a) := hf a (Finset.mem_insert_self a s)
    have ⟨hsum_den, hsum_mod⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ⟨hd, hm⟩ := isTwoInt_add hf1 hsum_den
    exact ⟨hd, by rw [hm, hsum_mod]⟩

private theorem sum_range_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ s ∈ Finset.range m, (f (2 * s) + f (2 * s + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private theorem sum_even_choose_odd (r : ℕ) (hr : 1 ≤ r) :
    ∑ s ∈ Finset.Ico 1 r, ((2 * r + 1).choose (2 * s) : ZMod 2) = 0 := by
  have hpos : ∑ k ∈ Finset.range (2 * r + 2), ((2 * r + 1).choose k : ℤ) = 2 ^ (2 * r + 1) := by
    have := Nat.sum_range_choose (2 * r + 1)
    exact_mod_cast this
  have halt : ∑ k ∈ Finset.range (2 * r + 2), (-1 : ℤ) ^ k * ((2 * r + 1).choose k : ℤ) = 0 := by
    have := Int.alternating_sum_range_choose (n := 2 * r + 1)
    simpa [mul_comm, show 2 * r + 1 ≠ 0 by omega] using this
  have hcomb :
      ∑ k ∈ Finset.range (2 * (r + 1)), (1 + (-1 : ℤ) ^ k) * ((2 * r + 1).choose k : ℤ) =
        2 ^ (2 * r + 1) := by
    rw [show 2 * (r + 1) = 2 * r + 2 by omega]
    calc ∑ k ∈ Finset.range (2 * r + 2), (1 + (-1 : ℤ) ^ k) * ((2 * r + 1).choose k : ℤ)
        = (∑ k ∈ Finset.range (2 * r + 2), ((2 * r + 1).choose k : ℤ)) +
          (∑ k ∈ Finset.range (2 * r + 2), (-1 : ℤ) ^ k * ((2 * r + 1).choose k : ℤ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = 2 ^ (2 * r + 1) + 0 := by rw [hpos, halt]
      _ = 2 ^ (2 * r + 1) := add_zero _
  rw [sum_range_two_mul] at hcomb
  have hpair :
      ∑ s ∈ Finset.range (r + 1),
        ((1 + (-1 : ℤ) ^ (2 * s)) * ((2 * r + 1).choose (2 * s) : ℤ) +
          (1 + (-1 : ℤ) ^ (2 * s + 1)) * ((2 * r + 1).choose (2 * s + 1) : ℤ)) =
        2 * ∑ s ∈ Finset.range (r + 1), ((2 * r + 1).choose (2 * s) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have he : (-1 : ℤ) ^ (2 * s) = 1 := by simp [pow_mul]
    have ho : (-1 : ℤ) ^ (2 * s + 1) = -1 := by rw [pow_succ, he]; norm_num
    rw [he, ho]; ring
  rw [hpair] at hcomb
  have hsum : ∑ s ∈ Finset.range (r + 1), (2 * r + 1).choose (2 * s) = 2 ^ (2 * r) := by
    have hpow : (2 : ℤ) ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by rw [pow_succ]; ring
    rw [hpow] at hcomb
    have hcancel : ∑ s ∈ Finset.range (r + 1), ((2 * r + 1).choose (2 * s) : ℤ) = 2 ^ (2 * r) := by
      linarith
    exact_mod_cast hcancel
  have hsplit : ∑ s ∈ Finset.range (r + 1), (2 * r + 1).choose (2 * s) =
      1 + (∑ s ∈ Finset.Ico 1 r, (2 * r + 1).choose (2 * s)) + (2 * r + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_symm_of_eq_add (by omega : 2 * r + 1 = 2 * r + 1),
      Nat.choose_one_right]
    have hrange : Finset.range r = insert 0 (Finset.Ico 1 r) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), mul_zero, Nat.choose_zero_right]
  rw [hsplit] at hsum
  have hcast := congrArg (Nat.cast (R := ZMod 2)) hsum
  push_cast at hcast
  have h2pow : (2 : ZMod 2) ^ (2 * r) = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega)]
  have h2r : (2 : ZMod 2) * (r : ZMod 2) = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h2pow] at hcast
  linear_combination hcast - h2r - h11

/-- For every `r ≥ 1`, `2 * B_{2r}` has odd denominator and odd numerator (i.e. `2 * B_{2r} ≡ 1`
in `ℤ_{(2)}`). Proved by elementary strong induction from the Bernoulli recurrence. -/
private theorem two_mul_bernoulli_even (r : ℕ) (hr : 1 ≤ r) :
    IsTwoInt (2 * _root_.bernoulli (2 * r)) ∧
      ((2 * _root_.bernoulli (2 * r)).num : ZMod 2) = 1 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hrec := _root_.sum_bernoulli (2 * r + 1)
    rw [if_neg (by omega)] at hrec
    rw [Finset.sum_range_succ] at hrec
    rw [Nat.choose_symm_of_eq_add (by omega : 2 * r + 1 = 2 * r + 1), Nat.choose_one_right] at hrec
    have h2rec :
        ((2 * r + 1 : ℕ) : ℚ) * (2 * _root_.bernoulli (2 * r)) =
          -(∑ k ∈ Finset.range (2 * r),
            (((2 * r + 1).choose k : ℕ) : ℚ) * (2 * _root_.bernoulli k)) := by
      have hmul : 2 * (∑ k ∈ Finset.range (2 * r),
          (((2 * r + 1).choose k : ℕ) : ℚ) * _root_.bernoulli k +
          ((2 * r + 1 : ℕ) : ℚ) * _root_.bernoulli (2 * r)) = 0 := by
        rw [hrec, mul_zero]
      rw [mul_add, Finset.mul_sum] at hmul
      have hrewrite :
          ∑ k ∈ Finset.range (2 * r), 2 * ((((2 * r + 1).choose k : ℕ) : ℚ) * _root_.bernoulli k) =
          ∑ k ∈ Finset.range (2 * r), (((2 * r + 1).choose k : ℕ) : ℚ) * (2 * _root_.bernoulli k) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hrewrite] at hmul
      linarith
    have hsplit :
        ∑ k ∈ Finset.range (2 * r),
          (((2 * r + 1).choose k : ℕ) : ℚ) * (2 * _root_.bernoulli k) =
        2 - ((2 * r + 1 : ℕ) : ℚ) +
          ∑ s ∈ Finset.Ico 1 r,
            (((2 * r + 1).choose (2 * s) : ℕ) : ℚ) * (2 * _root_.bernoulli (2 * s)) := by
      rw [sum_range_two_mul]
      have hrange : Finset.range r = insert 0 (Finset.Ico 1 r) := by
        ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have h0 : (((2 * r + 1).choose (2 * 0) : ℕ) : ℚ) * (2 * _root_.bernoulli (2 * 0)) +
          (((2 * r + 1).choose (2 * 0 + 1) : ℕ) : ℚ) * (2 * _root_.bernoulli (2 * 0 + 1)) =
          2 - ((2 * r + 1 : ℕ) : ℚ) := by
        simp only [mul_zero, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
          _root_.bernoulli_zero, _root_.bernoulli_one, Nat.cast_one]
        ring
      rw [h0]
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_Ico] at hs
      rw [_root_.bernoulli_eq_zero_of_odd ⟨s, rfl⟩ (by omega), mul_zero, mul_zero, add_zero]
    have hne : ((2 * r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hsol :
        2 * _root_.bernoulli (2 * r) =
          (-(2 - ((2 * r + 1 : ℕ) : ℚ) +
            ∑ s ∈ Finset.Ico 1 r,
              (((2 * r + 1).choose (2 * s) : ℕ) : ℚ) * (2 * _root_.bernoulli (2 * s)))) /
            ((2 * r + 1 : ℕ) : ℚ) := by
      rw [eq_div_iff hne, mul_comm, h2rec, hsplit]
    have hsum_ti :
        IsTwoInt (∑ s ∈ Finset.Ico 1 r,
          (((2 * r + 1).choose (2 * s) : ℕ) : ℚ) * (2 * _root_.bernoulli (2 * s))) ∧
        ((∑ s ∈ Finset.Ico 1 r,
          (((2 * r + 1).choose (2 * s) : ℕ) : ℚ) * (2 * _root_.bernoulli (2 * s))).num : ZMod 2) =
          ∑ s ∈ Finset.Ico 1 r, ((2 * r + 1).choose (2 * s) : ZMod 2) := by
      have hterm : ∀ s ∈ Finset.Ico 1 r,
          IsTwoInt ((((2 * r + 1).choose (2 * s) : ℕ) : ℚ) * (2 * _root_.bernoulli (2 * s))) ∧
          (((((2 * r + 1).choose (2 * s) : ℕ) : ℚ) * (2 * _root_.bernoulli (2 * s))).num : ZMod 2) =
            ((2 * r + 1).choose (2 * s) : ZMod 2) := by
        intro s hs
        rw [Finset.mem_Ico] at hs
        have ⟨hbd, hbm⟩ := ih s hs.2 hs.1
        have hch := isTwoInt_int (((2 * r + 1).choose (2 * s) : ℕ) : ℤ)
        simp only [Int.cast_natCast] at hch
        have ⟨hmd, hmm⟩ := isTwoInt_mul hch.1 hbd
        refine ⟨hmd, ?_⟩
        rw [hmm, hch.2, hbm, mul_one]
      have ⟨hsd, hsm⟩ := isTwoInt_sum (Finset.Ico 1 r) _ (fun s hs => (hterm s hs).1)
      refine ⟨hsd, ?_⟩
      rw [hsm]
      exact Finset.sum_congr rfl fun s hs => (hterm s hs).2
    have hfront : IsTwoInt (2 - ((2 * r + 1 : ℕ) : ℚ)) ∧
        ((2 - ((2 * r + 1 : ℕ) : ℚ)).num : ZMod 2) = 1 := by
      have heq : (2 : ℚ) - ((2 * r + 1 : ℕ) : ℚ) = (((2 - (2 * r + 1 : ℤ) : ℤ) : ℚ)) := by
        push_cast; ring
      rw [heq]
      have ⟨hd, hm⟩ := isTwoInt_int (2 - (2 * r + 1 : ℤ))
      refine ⟨hd, ?_⟩
      rw [hm]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2]
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      ring_nf
      exact hneg1
    have ⟨hadd_d, hadd_m⟩ := isTwoInt_add hfront.1 hsum_ti.1
    have ⟨hneg_d, hneg_m⟩ := isTwoInt_neg hadd_d
    have ⟨hdiv_d, hdiv_m⟩ := isTwoInt_div_odd hneg_d (⟨r, rfl⟩ : Odd (2 * r + 1))
    rw [hsol]
    refine ⟨hdiv_d, ?_⟩
    rw [hdiv_m, hneg_m, hadd_m, hfront.2, hsum_ti.2, sum_even_choose_odd r hr, add_zero]
    decide

private theorem two_mul_bernoulli_isTwoInt (j : ℕ) : IsTwoInt (2 * _root_.bernoulli j) := by
  rcases j with _ | _ | j
  · rw [_root_.bernoulli_zero, mul_one]; exact (isTwoInt_int 2).1
  · rw [_root_.bernoulli_one]; norm_num [IsTwoInt]
  · rcases Nat.even_or_odd (j + 2) with ⟨r, hr⟩ | hodd
    · rw [show j + 2 = 2 * r by omega]
      exact (two_mul_bernoulli_even r (by omega)).1
    · rw [_root_.bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]
      exact (isTwoInt_int 0).1

private theorem choose_even_odd_even (m r : ℕ) (hr : 1 ≤ r) :
    Even ((2 * m).choose (2 * r - 1)) := by
  rcases m with _ | m
  · rw [mul_zero, show 2 * r - 1 = (2 * r - 2) + 1 by omega, Nat.choose_zero_succ]
    exact ⟨0, rfl⟩
  · have hmul := Nat.add_one_mul_choose_eq (2 * m + 1) (2 * r - 2)
    have heq : (2 * (m + 1)) * (2 * m + 1).choose (2 * r - 2) =
        (2 * r - 1) * (2 * (m + 1)).choose (2 * r - 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        show 2 * r - 1 = (2 * r - 2) + 1 by omega]
      linarith
    have h2dvd : 2 ∣ (2 * r - 1) * (2 * (m + 1)).choose (2 * r - 1) :=
      ⟨(m + 1) * (2 * m + 1).choose (2 * r - 2), by linarith⟩
    have hcop : Nat.Coprime 2 (2 * r - 1) := by
      have hodd : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
      exact (Nat.prime_two.coprime_iff_not_dvd).2 (fun h => by
        rcases h with ⟨t, ht⟩
        rcases hodd with ⟨u, hu⟩
        omega)
    have h2 : 2 ∣ (2 * (m + 1)).choose (2 * r - 1) := hcop.dvd_of_dvd_mul_left h2dvd
    exact even_iff_two_dvd.2 h2

private theorem dvd_X_pow_zmod2 {p : (ZMod 2)[X]} {k : ℕ} (hp : p ∣ X ^ k) :
    ∃ j ≤ k, p = X ^ j := by
  have hz2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  induction k generalizing p with
  | zero =>
    rw [pow_zero] at hp
    have hu : IsUnit p := isUnit_of_dvd_one hp
    obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.1 hu
    have hc1 : c = 1 := hz2 c hc.1.ne_zero
    exact ⟨0, le_refl 0, by rw [← hc.2, hc1, map_one, pow_zero]⟩
  | succ k ih =>
    by_cases hX : X ∣ p
    · obtain ⟨q, rfl⟩ := hX
      have hq : q ∣ X ^ k := by
        obtain ⟨r, hr⟩ := hp
        refine ⟨r, mul_left_cancel₀ (X_ne_zero (R := ZMod 2)) ?_⟩
        calc X * X ^ k = X ^ (k + 1) := by rw [pow_succ']
          _ = (X * q) * r := hr
          _ = X * (q * r) := by ring
      obtain ⟨j, hj, rfl⟩ := ih hq
      exact ⟨j + 1, by omega, by rw [pow_succ']⟩
    · have hp0 : p.coeff 0 ≠ 0 := fun h0 => hX (Polynomial.X_dvd_iff.2 h0)
      have hp0_one : p.coeff 0 = 1 := hz2 (p.coeff 0) hp0
      have hcop : IsCoprime p (X : (ZMod 2)[X]) := by
        obtain ⟨q, hq⟩ : X ∣ p - 1 :=
          Polynomial.X_dvd_iff.2 (by rw [Polynomial.coeff_sub, hp0_one, Polynomial.coeff_one_zero,
            sub_self])
        exact ⟨1, -q, by linear_combination hq⟩
      have hpk : p ∣ X ^ k := by
        rw [pow_succ'] at hp
        exact hcop.dvd_of_dvd_mul_left hp
      obtain ⟨j, hj, rfl⟩ := ih hpk
      exact ⟨j, by omega, rfl⟩

/-- Brillhart's theorem (1969, Theorem 7): for every `m ≥ 1`, the Bernoulli polynomials
`B_{2m+1}` and `B_{2m}` are coprime in `ℚ[X]`. -/
private theorem bernoulli_odd_coprime_even (m : ℕ) (hm : 1 ≤ m) :
    IsCoprime (Polynomial.bernoulli (2 * m + 1)) (Polynomial.bernoulli (2 * m)) := by
  set B1 := Polynomial.bernoulli (2 * m + 1) with hB1_def
  set B0 := Polynomial.bernoulli (2 * m) with hB0_def
  set d := EuclideanDomain.gcd B1 B0 with hd_def
  have hd_dvd1 : d ∣ B1 := EuclideanDomain.gcd_dvd_left B1 B0
  have hd_dvd0 : d ∣ B0 := EuclideanDomain.gcd_dvd_right B1 B0
  have hB1_ne : B1 ≠ 0 := (bernoulli_monic_and_natDegree (2 * m + 1)).1.ne_zero
  have hd_ne : d ≠ 0 := fun h0 => by
    rw [h0, zero_dvd_iff] at hd_dvd1
    exact hB1_ne hd_dvd1
  by_cases hdeg : d.natDegree = 0
  · have hu : IsUnit d := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
      refine Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 ?_)
      intro h0
      apply hd_ne
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
    obtain ⟨u, hu'⟩ := hu
    have hbez := EuclideanDomain.gcd_eq_gcd_ab B1 B0
    rw [← hd_def, ← hu'] at hbez
    refine ⟨u⁻¹.val * EuclideanDomain.gcdA B1 B0, u⁻¹.val * EuclideanDomain.gcdB B1 B0, ?_⟩
    calc (u⁻¹.val * EuclideanDomain.gcdA B1 B0) * B1 +
            (u⁻¹.val * EuclideanDomain.gcdB B1 B0) * B0
        = u⁻¹.val * (B1 * EuclideanDomain.gcdA B1 B0 + B0 * EuclideanDomain.gcdB B1 B0) := by ring
      _ = u⁻¹.val * u.val := by rw [← hbez]
      _ = 1 := u.inv_val
  · exfalso
    have hd_deg : 1 ≤ d.natDegree := by omega
    -- Step 1: clear denominators of `d` and take its primitive part `h : ℤ[X]`
    set M : ℕ := ∏ i ∈ Finset.range (d.natDegree + 1), (d.coeff i).den with hM_def
    have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (d.coeff i).den_nz
    have hM_qne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM_ne
    set h₀ : ℤ[X] := ∑ i ∈ Finset.range (d.natDegree + 1),
        Polynomial.monomial i (((M / (d.coeff i).den : ℕ) : ℤ) * (d.coeff i).num) with hh₀_def
    have hh₀_map : h₀.map (Int.castRingHom ℚ) = C (M : ℚ) * d := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hh₀_def, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      by_cases hi : i < d.natDegree + 1
      · rw [if_pos hi]
        have hdvd_den : (d.coeff i).den ∣ M :=
          Finset.dvd_prod_of_mem (fun j => (d.coeff j).den) (Finset.mem_range.2 hi)
        have hmul_den : ((M / (d.coeff i).den : ℕ) : ℚ) * ((d.coeff i).den : ℚ) = (M : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd_den
        have hden_ne : ((d.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (d.coeff i).den_nz
        simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
        conv_rhs => rw [← Rat.num_div_den (d.coeff i)]
        field_simp [hden_ne]
        rw [← hmul_den]
        ring
      · rw [if_neg hi, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    set h : ℤ[X] := h₀.primPart with hh_def
    have hh_prim : h.IsPrimitive := h₀.isPrimitive_primPart
    have hh_deg : h.natDegree = d.natDegree := by
      rw [hh_def, Polynomial.natDegree_primPart]
      have h1 : (h₀.map (Int.castRingHom ℚ)).natDegree = h₀.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective h₀
      rw [← h1, hh₀_map, Polynomial.natDegree_C_mul hM_qne]
    have hh_dvd_d : h.map (Int.castRingHom ℚ) ∣ d := by
      have h1 : h.map (Int.castRingHom ℚ) ∣ h₀.map (Int.castRingHom ℚ) :=
        Polynomial.map_dvd (Int.castRingHom ℚ) h₀.primPart_dvd
      rw [hh₀_map] at h1
      obtain ⟨w, hw⟩ := h1
      refine ⟨C ((M : ℚ)⁻¹) * w, ?_⟩
      calc d = C ((M : ℚ)⁻¹) * (C (M : ℚ) * d) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hM_qne, map_one, one_mul]
        _ = C ((M : ℚ)⁻¹) * (h.map (Int.castRingHom ℚ) * w) := by rw [hw]
        _ = h.map (Int.castRingHom ℚ) * (C ((M : ℚ)⁻¹) * w) := by ring
    -- Step 2: construct odd `N` clearing all denominators of `2 * B_j` for `j ≤ 2m+1`
    set N : ℕ := ∏ j ∈ Finset.range (2 * m + 2), (2 * _root_.bernoulli j).den with hN_def
    have hN_odd : Odd N := by
      rw [hN_def]
      induction (Finset.range (2 * m + 2)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact (two_mul_bernoulli_isTwoInt a).mul ih
    have hN_ne : N ≠ 0 := by
      intro h0
      rw [h0] at hN_odd
      exact (Nat.not_odd_iff_even.2 ⟨0, rfl⟩) hN_odd
    -- Construct integer polynomials `F = 2N * B_{2m+1}` and `G = 2N * B_{2m}`
    let mkCoeff (n i : ℕ) : ℤ :=
      (((N / (2 * _root_.bernoulli (n - i)).den : ℕ) : ℤ) *
        (2 * _root_.bernoulli (n - i)).num) * ((n.choose i : ℕ) : ℤ)
    have hmkCoeff_cast : ∀ n i, n ≤ 2 * m + 1 → i ≤ n →
        (mkCoeff n i : ℚ) = (N : ℚ) * (2 * _root_.bernoulli (n - i)) * ((n.choose i : ℕ) : ℚ) := by
      intro n i hn hi
      dsimp only [mkCoeff]
      set q : ℚ := 2 * _root_.bernoulli (n - i)
      have hdvd : q.den ∣ N :=
        Finset.dvd_prod_of_mem (fun j => (2 * _root_.bernoulli j).den)
          (Finset.mem_range.2 (by omega))
      have hmul : ((N / q.den : ℕ) : ℚ) * (q.den : ℚ) = (N : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
      simp only [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [← Rat.num_div_den q]
      field_simp [hden_ne]
      rw [← hmul]
      ring
    set F : ℤ[X] := ∑ i ∈ Finset.range (2 * m + 2), Polynomial.monomial i (mkCoeff (2 * m + 1) i)
      with hF_def
    set G : ℤ[X] := ∑ i ∈ Finset.range (2 * m + 1), Polynomial.monomial i (mkCoeff (2 * m) i)
      with hG_def
    have hF_coeff : ∀ i, F.coeff i = if i ≤ 2 * m + 1 then mkCoeff (2 * m + 1) i else 0 := by
      intro i
      rw [hF_def, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      by_cases hi : i ≤ 2 * m + 1
      · rw [if_pos (by omega), if_pos hi]
      · rw [if_neg (by omega), if_neg hi]
    have hG_coeff : ∀ i, G.coeff i = if i ≤ 2 * m then mkCoeff (2 * m) i else 0 := by
      intro i
      rw [hG_def, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      by_cases hi : i ≤ 2 * m
      · rw [if_pos (by omega), if_pos hi]
      · rw [if_neg (by omega), if_neg hi]
    have hF_map : F.map (Int.castRingHom ℚ) = C (2 * (N : ℚ)) * B1 := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hB1_def, Polynomial.coeff_bernoulli,
        hF_coeff]
      split_ifs with hi
      · simp only [Int.coe_castRingHom, hmkCoeff_cast (2 * m + 1) i (le_refl _) hi]
        ring
      · simp
    have hG_map : G.map (Int.castRingHom ℚ) = C (2 * (N : ℚ)) * B0 := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hB0_def, Polynomial.coeff_bernoulli,
        hG_coeff]
      split_ifs with hi
      · simp only [Int.coe_castRingHom, hmkCoeff_cast (2 * m) i (by omega) hi]
        ring
      · simp
    -- Step 3: Gauss's lemma gives `h ∣ F` and `h ∣ G` in `ℤ[X]`
    have hh_dvd_F : h ∣ F := by
      rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast h F hh_prim, hF_map]
      exact dvd_mul_of_dvd_right (hh_dvd_d.trans hd_dvd1) _
    have hh_dvd_G : h ∣ G := by
      rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast h G hh_prim, hG_map]
      exact dvd_mul_of_dvd_right (hh_dvd_d.trans hd_dvd0) _
    -- Step 4: reduction modulo 2
    let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
    have hmkCoeff_mod2 : ∀ n i, n ≤ 2 * m + 1 → i ≤ n →
        φ (mkCoeff n i) =
          (((2 * _root_.bernoulli (n - i)).num : ZMod 2)) * ((n.choose i : ℕ) : ZMod 2) := by
      intro n i hn hi
      dsimp only [mkCoeff, φ]
      have hdvd : (2 * _root_.bernoulli (n - i)).den ∣ N :=
        Finset.dvd_prod_of_mem (fun j => (2 * _root_.bernoulli j).den)
          (Finset.mem_range.2 (by omega))
      have hdiv_odd : Odd (N / (2 * _root_.bernoulli (n - i)).den) := by
        have hmul := Nat.div_mul_cancel hdvd
        rw [← hmul, Nat.odd_mul] at hN_odd
        exact hN_odd.1
      simp only [Int.coe_castRingHom, map_mul, map_natCast, odd_cast_zmod2 hdiv_odd, one_mul]
    have hF_mod2 : F.map φ = X ^ (2 * m) + X * G.map φ := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow]
      rcases i with _ | i
      · -- i = 0
        rw [if_neg (by omega), Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul,
          add_zero, hF_coeff, if_pos (by omega),
          hmkCoeff_mod2 (2 * m + 1) 0 (le_refl _) (Nat.zero_le _), Nat.sub_zero,
          _root_.bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega)]
        simp
      · -- i + 1
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_map]
        by_cases hlt : i + 1 < 2 * m
        · rw [if_neg (by omega), zero_add, hF_coeff, if_pos (by omega), hG_coeff, if_pos (by omega),
            hmkCoeff_mod2 (2 * m + 1) (i + 1) (le_refl _) (by omega),
            hmkCoeff_mod2 (2 * m) i (by omega) (by omega)]
          have hsub : 2 * m + 1 - (i + 1) = 2 * m - i := by omega
          rw [hsub]
          rcases Nat.even_or_odd (2 * m - i) with ⟨r, hr⟩ | hodd
          · have hr1 : 1 ≤ r := by omega
            have hchoose : ((2 * m + 1).choose (i + 1) : ZMod 2) = ((2 * m).choose i : ZMod 2) := by
              rw [Nat.choose_succ_succ, Nat.cast_add]
              have hi_odd : ∃ t, 1 ≤ t ∧ i.succ = 2 * t - 1 := ⟨m - r + 1, by omega, by omega⟩
              rcases hi_odd with ⟨t, ht1, ht⟩
              rw [ht, even_cast_zmod2 (choose_even_odd_even m t ht1), add_zero]
            rw [hchoose]
          · by_cases h1 : 2 * m - i = 1
            · omega
            · rw [_root_.bernoulli_eq_zero_of_odd hodd (by omega)]
              simp
        · by_cases heq : i + 1 = 2 * m
          · rw [if_pos heq, hF_coeff, if_pos (by omega), hG_coeff, if_pos (by omega),
              hmkCoeff_mod2 (2 * m + 1) (i + 1) (le_refl _) (by omega),
              hmkCoeff_mod2 (2 * m) i (by omega) (by omega)]
            rw [show 2 * m + 1 - (i + 1) = 1 by omega, show 2 * m - i = 1 by omega,
              _root_.bernoulli_one]
            have h2m1 : ((2 * m + 1).choose (2 * m) : ZMod 2) = 1 := by
              rw [Nat.choose_symm_of_eq_add (by omega : 2 * m + 1 = 2 * m + 1),
                Nat.choose_one_right]
              exact odd_cast_zmod2 ⟨m, rfl⟩
            have h2m : ((2 * m).choose (2 * m - 1) : ZMod 2) = 0 := by
              rw [Nat.choose_symm_of_eq_add (by omega : 2 * m = (2 * m - 1) + 1),
                Nat.choose_one_right]
              exact even_cast_zmod2 ⟨m, by omega⟩
            rw [heq, show i = 2 * m - 1 by omega, h2m1, h2m]
            norm_num
            decide
          · by_cases heq2 : i + 1 = 2 * m + 1
            · rw [if_neg (by omega), zero_add, hF_coeff, if_pos (by omega), hG_coeff,
                if_pos (by omega),
                hmkCoeff_mod2 (2 * m + 1) (i + 1) (le_refl _) (by omega),
                hmkCoeff_mod2 (2 * m) i (by omega) (by omega)]
              rw [show 2 * m + 1 - (i + 1) = 0 by omega, show 2 * m - i = 0 by omega,
                _root_.bernoulli_zero]
              norm_num
              right
              decide
            · rw [if_neg (by omega), zero_add, hF_coeff, if_neg (by omega), hG_coeff,
                if_neg (by omega), map_zero]
    have hG_mod2_0 : (G.map φ).coeff 0 = 1 := by
      rw [Polynomial.coeff_map, hG_coeff, if_pos (Nat.zero_le _),
        hmkCoeff_mod2 (2 * m) 0 (by omega) (Nat.zero_le _), Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one]
      exact (two_mul_bernoulli_even m hm).2
    -- Step 5: deduce `h.map φ = 1`
    have hh_mod2_dvdF : h.map φ ∣ F.map φ := Polynomial.map_dvd φ hh_dvd_F
    have hh_mod2_dvdG : h.map φ ∣ G.map φ := Polynomial.map_dvd φ hh_dvd_G
    have hh_mod2_dvdX : h.map φ ∣ X ^ (2 * m) := by
      have hsub : F.map φ - X * G.map φ = X ^ (2 * m) := by rw [hF_mod2]; ring
      rw [← hsub]
      exact dvd_sub hh_mod2_dvdF (dvd_mul_of_dvd_right hh_mod2_dvdG X)
    obtain ⟨j, _, hj⟩ := dvd_X_pow_zmod2 hh_mod2_dvdX
    have hj0 : j = 0 := by
      by_contra hjne
      have hXdvd : (X : (ZMod 2)[X]) ∣ G.map φ := by
        have h1 : (X : (ZMod 2)[X]) ∣ (X : (ZMod 2)[X]) ^ j := dvd_pow_self _ hjne
        rw [← hj] at h1
        exact h1.trans hh_mod2_dvdG
      have hc0 : (G.map φ).coeff 0 = 0 := Polynomial.X_dvd_iff.1 hXdvd
      rw [hG_mod2_0] at hc0
      exact absurd hc0 (by decide)
    have hh_mod2 : h.map φ = 1 := by rw [hj, hj0, pow_zero]
    -- Step 6: deduce `h.natDegree = 1`, `h = C (2 * c) * X + C b` with `Odd b`, `Odd c`
    obtain ⟨q, hq⟩ := hh_dvd_F
    have hq_mod2 : q.map φ = F.map φ := by
      have := congrArg (Polynomial.map φ) hq
      rw [Polynomial.map_mul, hh_mod2, one_mul] at this
      exact this.symm
    have hF_mod2_2m : (F.map φ).coeff (2 * m) = 1 := by
      rw [hF_mod2, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl,
        show (2 * m : ℕ) = (2 * m - 1) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.coeff_map,
        hG_coeff, if_pos (by omega), hmkCoeff_mod2 (2 * m) (2 * m - 1) (by omega) (by omega),
        show 2 * m - (2 * m - 1) = 1 by omega, _root_.bernoulli_one,
        Nat.choose_symm_of_eq_add (by omega : 2 * m = (2 * m - 1) + 1), Nat.choose_one_right,
        even_cast_zmod2 ⟨m, by omega⟩, mul_zero, add_zero]
    have hq_coeff_ne : q.coeff (2 * m) ≠ 0 := by
      intro h0
      have := congrArg (fun p : (ZMod 2)[X] => p.coeff (2 * m)) hq_mod2
      rw [Polynomial.coeff_map, h0, map_zero, hF_mod2_2m] at this
      exact absurd this (by decide)
    have hq_deg_ge : 2 * m ≤ q.natDegree := Polynomial.le_natDegree_of_ne_zero hq_coeff_ne
    have hF_coeff_top : F.coeff (2 * m + 1) = 2 * (N : ℤ) := by
      have hcast : (F.coeff (2 * m + 1) : ℚ) = (2 * (N : ℤ) : ℚ) := by
        have := congrArg (fun p : ℚ[X] => p.coeff (2 * m + 1)) hF_map
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hB1_def, Polynomial.coeff_bernoulli,
          if_pos (le_refl _), Nat.sub_self, _root_.bernoulli_zero, Nat.choose_self] at this
        simpa using this
      exact_mod_cast hcast
    have hF_deg : F.natDegree = 2 * m + 1 := by
      apply le_antisymm
      · apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
        intro i hi; rw [hF_coeff, if_neg (by omega)]
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hF_coeff_top]; omega)
    have hF_ne : F ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hF_deg; omega
    have hh_ne : h ≠ 0 := fun h0 => hF_ne (by rw [hq, h0, zero_mul])
    have hq_ne : q ≠ 0 := fun h0 => hF_ne (by rw [hq, h0, mul_zero])
    have hdeg_add : h.natDegree + q.natDegree = 2 * m + 1 := by
      rw [← Polynomial.natDegree_mul hh_ne hq_ne, ← hq, hF_deg]
    have hh_deg1 : h.natDegree = 1 := by omega
    set a : ℤ := h.coeff 1
    set b : ℤ := h.coeff 0
    have hh_eq : h = C a * X + C b := by
      ext i
      rcases i with _ | _ | i
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
          Polynomial.coeff_C_zero, zero_add, b]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_succ, add_zero,
          zero_add, Polynomial.coeff_X_one, mul_one, a]
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C_succ, add_zero]
        rw [if_neg (by omega), mul_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree < i + 2)]
    have hb_odd : Odd b := by
      rw [← zmod2_eq_one_iff_odd_int]
      have := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hh_mod2
      simpa [φ, b] using this
    have ha_even : Even a := by
      rw [← zmod2_eq_zero_iff_even_int]
      have := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) hh_mod2
      simpa [φ, a, Polynomial.coeff_one] using this
    rcases ha_even with ⟨c, hc⟩
    have ha_eq : a = 2 * c := by omega
    have hlc_F : F.leadingCoeff = 2 * (N : ℤ) := by
      rw [Polynomial.leadingCoeff, hF_deg, hF_coeff_top]
    have hlc_h : h.leadingCoeff = a := by
      rw [Polynomial.leadingCoeff, hh_deg1]
    have hlc_mul : 2 * (N : ℤ) = (2 * c) * q.leadingCoeff := by
      rw [← hlc_F, hq, Polynomial.leadingCoeff_mul, hlc_h, ha_eq]
    have hc_odd : Odd c := by
      have hN_eq : (N : ℤ) = c * q.leadingCoeff := by linarith
      have hN_odd_int : Odd (N : ℤ) := by
        rcases hN_odd with ⟨t, ht⟩; exact ⟨t, by rw [ht]; push_cast; ring⟩
      rw [hN_eq, Int.odd_mul] at hN_odd_int
      exact hN_odd_int.1
    have hc_ne : c ≠ 0 := by
      intro h0; rw [h0] at hc_odd; exact (Int.not_odd_iff_even.2 ⟨0, rfl⟩) hc_odd
    -- Step 7: evaluate `G` at `-b / (2c)` and clear denominators by `2^(2m-1) * c^(2m)`
    have hG_root : (G.map (Int.castRingHom ℚ)).eval (-(b : ℚ) / (2 * (c : ℚ))) = 0 := by
      obtain ⟨r, hr⟩ := hh_dvd_G
      rw [hr, Polynomial.map_mul, eval_mul, hh_eq]
      have h0 : ((C a * X + C b).map (Int.castRingHom ℚ)).eval (-(b : ℚ) / (2 * (c : ℚ))) = 0 := by
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Int.coe_castRingHom, eval_add, eval_mul, eval_C, eval_X, ha_eq]
        have hc_qne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc_ne
        push_cast
        field_simp [hc_qne]
        ring
      rw [h0, zero_mul]
    have hG_deg_le : G.natDegree ≤ 2 * m := by
      apply Polynomial.natDegree_le_iff_coeff_eq_zero.2
      intro i hi; rw [hG_coeff, if_neg (by omega)]
    have hG_coeff_top : G.coeff (2 * m) = 2 * (N : ℤ) := by
      have hcast : (G.coeff (2 * m) : ℚ) = (2 * (N : ℤ) : ℚ) := by
        have := congrArg (fun p : ℚ[X] => p.coeff (2 * m)) hG_map
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hB0_def, Polynomial.coeff_bernoulli,
          if_pos (le_refl _), Nat.sub_self, _root_.bernoulli_zero, Nat.choose_self] at this
        simpa using this
      exact_mod_cast hcast
    have hG_coeff_sub1 : G.coeff (2 * m - 1) = -(2 * (m : ℤ) * (N : ℤ)) := by
      have hcast : (G.coeff (2 * m - 1) : ℚ) = (-(2 * (m : ℤ) * (N : ℤ)) : ℚ) := by
        have := congrArg (fun p : ℚ[X] => p.coeff (2 * m - 1)) hG_map
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, hB0_def, Polynomial.coeff_bernoulli,
          if_pos (by omega), show 2 * m - (2 * m - 1) = 1 by omega, _root_.bernoulli_one,
          Nat.choose_symm_of_eq_add (by omega : 2 * m = (2 * m - 1) + 1),
          Nat.choose_one_right] at this
        simp only [Int.coe_castRingHom] at this
        push_cast at this ⊢
        linarith
      exact_mod_cast hcast
    have hsum_zero :
        (N : ℤ) * (-b) ^ (2 * m) +
          (-(2 * (m : ℤ) * (N : ℤ))) * (-b) ^ (2 * m - 1) * c +
          ∑ i ∈ Finset.range (2 * m - 1),
            G.coeff i * (-b) ^ i * 2 ^ (2 * m - 1 - i) * c ^ (2 * m - i) = 0 := by
      have heval :
          ∑ i ∈ Finset.range (2 * m + 1),
            (G.coeff i : ℚ) * (-(b : ℚ) / (2 * (c : ℚ))) ^ i = 0 := by
        have hGmap_lt : (G.map (Int.castRingHom ℚ)).natDegree < 2 * m + 1 := by
          have hle : (G.map (Int.castRingHom ℚ)).natDegree ≤ G.natDegree :=
            Polynomial.natDegree_map_le
          omega
        rw [← hG_root, Polynomial.eval_eq_sum_range' hGmap_lt]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Polynomial.coeff_map]
        rfl
      have hmul0 :
          (2 : ℚ) ^ (2 * m - 1) * (c : ℚ) ^ (2 * m) *
            (∑ i ∈ Finset.range (2 * m + 1),
              (G.coeff i : ℚ) * (-(b : ℚ) / (2 * (c : ℚ))) ^ i) = 0 := by
        rw [heval, mul_zero]
      rw [Finset.mul_sum] at hmul0
      have hrange :
          Finset.range (2 * m + 1) =
            insert (2 * m) (insert (2 * m - 1) (Finset.range (2 * m - 1))) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)] at hmul0
      have hc_qne : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc_ne
      have hterm_top :
          (2 : ℚ) ^ (2 * m - 1) * (c : ℚ) ^ (2 * m) *
            ((G.coeff (2 * m) : ℚ) * (-(b : ℚ) / (2 * (c : ℚ))) ^ (2 * m)) =
          ((N : ℤ) * (-b) ^ (2 * m) : ℤ) := by
        rw [hG_coeff_top, div_pow, mul_pow]
        have h2pow : (2 : ℚ) ^ (2 * m) = 2 * (2 : ℚ) ^ (2 * m - 1) := by
          rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
        rw [h2pow]
        push_cast
        field_simp [hc_qne]
      have hterm_sub1 :
          (2 : ℚ) ^ (2 * m - 1) * (c : ℚ) ^ (2 * m) *
            ((G.coeff (2 * m - 1) : ℚ) * (-(b : ℚ) / (2 * (c : ℚ))) ^ (2 * m - 1)) =
          ((-(2 * (m : ℤ) * (N : ℤ))) * (-b) ^ (2 * m - 1) * c : ℤ) := by
        rw [hG_coeff_sub1, div_pow, mul_pow]
        have hcpow : (c : ℚ) ^ (2 * m) = (c : ℚ) ^ (2 * m - 1) * (c : ℚ) := by
          rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
        rw [hcpow]
        push_cast
        field_simp [hc_qne]
      have hterm_rest :
          ∑ i ∈ Finset.range (2 * m - 1),
            (2 : ℚ) ^ (2 * m - 1) * (c : ℚ) ^ (2 * m) *
              ((G.coeff i : ℚ) * (-(b : ℚ) / (2 * (c : ℚ))) ^ i) =
          (∑ i ∈ Finset.range (2 * m - 1),
            G.coeff i * (-b) ^ i * 2 ^ (2 * m - 1 - i) * c ^ (2 * m - i) : ℤ) := by
        push_cast
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [div_pow, mul_pow]
        have h2pow : (2 : ℚ) ^ (2 * m - 1) = (2 : ℚ) ^ i * (2 : ℚ) ^ (2 * m - 1 - i) := by
          rw [← pow_add, show i + (2 * m - 1 - i) = 2 * m - 1 by omega]
        have hcpow : (c : ℚ) ^ (2 * m) = (c : ℚ) ^ i * (c : ℚ) ^ (2 * m - i) := by
          rw [← pow_add, show i + (2 * m - i) = 2 * m by omega]
        rw [h2pow, hcpow]
        field_simp [hc_qne]
      rw [hterm_top, hterm_sub1, hterm_rest] at hmul0
      exact_mod_cast (by linarith :
        (((N : ℤ) * (-b) ^ (2 * m) : ℤ) : ℚ) +
          ((-(2 * (m : ℤ) * (N : ℤ))) * (-b) ^ (2 * m - 1) * c : ℤ) +
          (∑ i ∈ Finset.range (2 * m - 1),
            G.coeff i * (-b) ^ i * 2 ^ (2 * m - 1 - i) * c ^ (2 * m - i) : ℤ) = 0)
    have hcast0 := congrArg (Int.castRingHom (ZMod 2)) hsum_zero
    rw [map_zero, map_add, map_add, map_sum] at hcast0
    have h1 : (Int.castRingHom (ZMod 2)) ((N : ℤ) * (-b) ^ (2 * m)) = 1 := by
      simp only [Int.coe_castRingHom, map_mul, map_pow, map_neg, map_natCast,
        odd_cast_zmod2 hN_odd, odd_int_cast_zmod2 hb_odd]
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      rw [hneg1, one_pow, mul_one]
    have h2 : (Int.castRingHom (ZMod 2))
        ((-(2 * (m : ℤ) * (N : ℤ))) * (-b) ^ (2 * m - 1) * c) = 0 := by
      simp only [Int.coe_castRingHom, map_mul, map_neg, map_ofNat]
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [h2z]
      ring
    have h3 : ∑ i ∈ Finset.range (2 * m - 1),
        (Int.castRingHom (ZMod 2))
          (G.coeff i * (-b) ^ i * 2 ^ (2 * m - 1 - i) * c ^ (2 * m - i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [Int.coe_castRingHom, map_mul, map_pow, map_ofNat]
      rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega)]
      ring
    rw [h1, h2, h3, add_zero, add_zero] at hcast0
    exact absurd hcast0 (by decide)

private theorem squarefree_map_complex_of_isCoprime {P : ℚ[X]}
    (hcop : IsCoprime P (Polynomial.derivative P)) :
    Squarefree (P.map (algebraMap ℚ ℂ)) := by
  obtain ⟨u, v, huv⟩ := hcop
  set Pc := P.map (algebraMap ℚ ℂ)
  have hbez : u.map (algebraMap ℚ ℂ) * Pc +
      v.map (algebraMap ℚ ℂ) * Polynomial.derivative Pc = 1 := by
    have := congrArg (Polynomial.map (algebraMap ℚ ℂ)) huv
    simpa [Pc, Polynomial.derivative_map] using this
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hr_dvd_P : r ∣ Pc := ⟨r * q, by rw [hq]; ring⟩
  have hr_dvd_dP : r ∣ Polynomial.derivative Pc := by
    have hd : Polynomial.derivative Pc =
        r * (2 * Polynomial.derivative r * q + r * Polynomial.derivative q) := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_mul]
      ring
    exact ⟨_, hd⟩
  have hr_dvd_one : r ∣ 1 := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right hr_dvd_P _) (dvd_mul_of_dvd_right hr_dvd_dP _)
  exact isUnit_of_dvd_one hr_dvd_one

private theorem isSquarefreeOverComplex_iff (k : ℕ) :
    IsSquarefreeOverComplex k ↔ Even k ∨ k = 1 := by
  constructor
  · rintro ⟨P, hP, hsq⟩
    rw [isPowerSum_eq_P_poly hP] at hsq
    by_contra h
    push Not at h
    have hodd : Odd k := Nat.not_even_iff_odd.1 h.1
    have hk3 : 3 ≤ k := by
      rcases hodd with ⟨m, rfl⟩
      omega
    have hX2 : (X : ℂ[X]) * X ∣ (P_poly k).map (algebraMap ℚ ℂ) := by
      rw [← sq]
      simpa using Polynomial.map_dvd (algebraMap ℚ ℂ) (X_sq_dvd_P_poly_of_odd hodd hk3)
    have hu : IsUnit (X : ℂ[X]) := hsq X hX2
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X] at hdeg
    omega
  · intro hk
    refine ⟨P_poly k, P_poly_isPowerSum k, ?_⟩
    rcases hk with heven | rfl
    · rcases heven with ⟨m, rfl⟩
      rcases m with _ | m
      · rw [show 0 + 0 = 0 by rfl, P_poly_zero]
        apply squarefree_map_complex_of_isCoprime
        exact ⟨0, 1, by simp⟩
      · have hm1 : 1 ≤ m + 1 := by omega
        have hcop := bernoulli_odd_coprime_even (m + 1) hm1
        obtain ⟨u, v, huv⟩ := hcop
        apply squarefree_map_complex_of_isCoprime
        have h2m : m + 1 + (m + 1) = 2 * (m + 1) := by omega
        rw [h2m]
        have hP_even : P_poly (2 * (m + 1)) =
            C (1 / ((2 * (m + 1) : ℚ) + 1)) *
              (Polynomial.bernoulli (2 * (m + 1) + 1)).comp (X + 1) := by
          unfold P_poly
          rw [bernoulli'_eq_zero_of_odd ⟨m + 1, rfl⟩ (by omega), map_zero, sub_zero]
          push_cast; rfl
        have hcomp : u.comp (X + 1) * (Polynomial.bernoulli (2 * (m + 1) + 1)).comp (X + 1) +
            v.comp (X + 1) * (Polynomial.bernoulli (2 * (m + 1))).comp (X + 1) = 1 := by
          have := congrArg (fun p : ℚ[X] => p.comp (X + 1)) huv
          simpa [Polynomial.add_comp, Polynomial.mul_comp] using this
        refine ⟨C ((2 * (m + 1) : ℚ) + 1) * u.comp (X + 1), v.comp (X + 1), ?_⟩
        rw [derivative_P_poly, hP_even]
        have hne : ((2 * (m + 1) : ℚ) + 1) ≠ 0 := by positivity
        calc C ((2 * (m + 1) : ℚ) + 1) * u.comp (X + 1) *
                (C (1 / ((2 * (m + 1) : ℚ) + 1)) *
                  (Polynomial.bernoulli (2 * (m + 1) + 1)).comp (X + 1)) +
              v.comp (X + 1) * (Polynomial.bernoulli (2 * (m + 1))).comp (X + 1)
            = (C ((2 * (m + 1) : ℚ) + 1) * C (1 / ((2 * (m + 1) : ℚ) + 1))) *
                (u.comp (X + 1) * (Polynomial.bernoulli (2 * (m + 1) + 1)).comp (X + 1)) +
              v.comp (X + 1) * (Polynomial.bernoulli (2 * (m + 1))).comp (X + 1) := by ring
          _ = u.comp (X + 1) * (Polynomial.bernoulli (2 * (m + 1) + 1)).comp (X + 1) +
              v.comp (X + 1) * (Polynomial.bernoulli (2 * (m + 1))).comp (X + 1) := by
                rw [← map_mul, mul_one_div_cancel hne, map_one, one_mul]
          _ = 1 := hcomp
    · rw [P_poly_one]
      apply squarefree_map_complex_of_isCoprime
      have hd : Polynomial.derivative (C (1 / 2 : ℚ) * (X * (X + 1))) =
          C (1 / 2 : ℚ) * (2 * X + 1) := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_X,
          Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_one]
        ring
      rw [hd]
      refine ⟨C (-8 : ℚ), C (2 : ℚ) * (2 * X + 1), ?_⟩
      have hC8 : C (-8 : ℚ) * C (1 / 2 : ℚ) = -4 := by
        rw [← map_mul, show (-8 : ℚ) * (1 / 2) = -4 by norm_num, map_neg, map_ofNat]
      have hC2 : C (2 : ℚ) * C (1 / 2 : ℚ) = 1 := by
        rw [← map_mul]; norm_num
      calc C (-8 : ℚ) * (C (1 / 2 : ℚ) * (X * (X + 1))) +
              C (2 : ℚ) * (2 * X + 1) * (C (1 / 2 : ℚ) * (2 * X + 1))
          = (C (-8 : ℚ) * C (1 / 2 : ℚ)) * (X * (X + 1)) +
              (C (2 : ℚ) * C (1 / 2 : ℚ)) * (2 * X + 1) ^ 2 := by ring
        _ = (-4 : ℚ[X]) * (X * (X + 1)) + 1 * (2 * X + 1) ^ 2 := by rw [hC8, hC2]
        _ = 1 := by ring

private theorem T_eq (X : ℕ) (hX : 1 ≤ X) : T X = X / 2 + 1 := by
  classical
  unfold T
  have hfilt :
      (Finset.Icc 1 X).filter IsSquarefreeOverComplex =
        insert 1 ((Finset.Icc 1 (X / 2)).image (fun m => 2 * m)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, isSquarefreeOverComplex_iff,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkX⟩, ⟨m, rfl⟩ | rfl⟩
      · right; exact ⟨m, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
    · rintro (rfl | ⟨m, ⟨hm1, hmX⟩, rfl⟩)
      · exact ⟨⟨le_refl 1, hX⟩, Or.inr rfl⟩
      · exact ⟨⟨by omega, by omega⟩, Or.inl ⟨m, by omega⟩⟩
  rw [hfilt, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (fun a b h => by omega),
    Nat.card_Icc]
  · omega
  · simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    intro m _ h
    omega

private theorem tendsto_T :
    Filter.Tendsto (fun X : ℕ => (T X : ℝ) / (X : ℝ)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hlo : Filter.Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) Filter.atTop (nhds (1 / 2 : ℝ)) :=
    tendsto_const_nhds
  have hhi : Filter.Tendsto (fun X : ℕ => (1 / 2 : ℝ) + 1 / (X : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have h0 : Filter.Tendsto (fun X : ℕ => (1 : ℝ) / (X : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    rw [T_eq X hX]
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    rw [le_div_iff₀ hXpos]
    have hdiv : X ≤ 2 * (X / 2 + 1) := by omega
    have hdiv_r : (X : ℝ) ≤ 2 * (((X / 2 + 1 : ℕ) : ℝ)) := by exact_mod_cast hdiv
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    rw [T_eq X hX]
    have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
    rw [div_le_iff₀ hXpos]
    have hdiv : 2 * (X / 2) ≤ X := by omega
    have hdiv_r : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hdiv
    have hXne : (X : ℝ) ≠ 0 := ne_of_gt hXpos
    push_cast
    field_simp [hXne]
    linarith

private theorem part2_dvd (k : ℕ) (hk : 1 ≤ k) (P : Polynomial ℚ) (hP : IsPowerSum k P) :
    Polynomial.X * (Polynomial.X + 1) ∣ P := by
  rw [isPowerSum_eq_P_poly hP]
  exact X_mul_X_add_one_dvd_P_poly hk

end OMA.P_mo_369122_c2

open OMA.S_mo_369122_c2 OMA.P_mo_369122_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_369122_c2.main :=
  ⟨⟨exists_P, cube_square, only_cube⟩,
    ⟨part2_dvd, hasReducibleQuotient_iff, tendsto_S⟩,
    ⟨isSquarefreeOverComplex_iff, tendsto_T⟩⟩
