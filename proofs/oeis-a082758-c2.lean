import OMAStatements.S_oeis_a082758_c2
import Mathlib

/-! Part (i), copied from upstream main proofs/oeis-a082758.lean (PR 15050 by mbilenko03,
shortened in PR 384527 by Ixionnyu), namespace renamed. Both sides satisfy the same order-2 P-recurrence
`n(2n-1)(4n-5) x(n) = (4n-3)(20n²-30n+7) x(n-1) - 9(n-1)(2n-3)(4n-1) x(n-2)`
and agree at n = 0, 1. By reflection the left side is the central coefficient
of (1+X+X²)^(2n). For each side, we exhibit a series G for which the desired
relation is the coefficient of degree k in XG' - kG. -/

namespace OMA.S_oeis_a082758_c2

private def A (n : ℤ) := (n+2)*(2*n+3)*(4*n+3)
private def B (n : ℤ) := (4*n+5)*(20*(n+2)^2-30*(n+2)+7)
private def D (n : ℤ) := 9*(n+1)*(2*n+1)*(4*n+7)

section U
open Polynomial Finset

noncomputable def P : ℤ[X] := 1 + X + X^2
noncomputable def T (m k : ℕ) : ℤ := (P^m).coeff k

lemma natDeg_pow (n : ℕ) : (P^n).natDegree ≤ 2*n := by
  have : P.natDegree ≤ 2 := by unfold P; compute_degree
  calc (P^n).natDegree ≤ n * P.natDegree := natDegree_pow_le
    _ ≤ n * 2 := Nat.mul_le_mul_left n this
    _ = 2 * n := by ring

lemma reflP (n : ℕ) : reflect (2*n) (P^n) = P^n := by
  have hr : reflect 2 P = P := by
    ext i
    rw [coeff_reflect]
    rcases i with _ | _ | _ | i
    · rw [revAt_le (by norm_num)]; simp [P, coeff_X, coeff_one, coeff_X_pow]
    · rw [revAt_le (by norm_num)]
    · rw [revAt_le (by norm_num)]; simp [P, coeff_X, coeff_one, coeff_X_pow]
    · rw [revAt_eq_self_of_lt (by omega)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show 2*(n+1) = 2*n + 2 by ring, reflect_mul _ _ (natDeg_pow n) (by unfold P; compute_degree),
      ih, hr]

lemma sym (n k : ℕ) (hk : k ≤ 2*n) : T n k = T n (2*n - k) := by
  unfold T
  conv_lhs => rw [← reflP n]
  rw [coeff_reflect, revAt_le hk]

lemma aU (n : ℕ) : a n = T (2*n) (2*n) := by
  unfold T
  rw [show 2*n = n + n by ring, pow_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (P^n).coeff i * (P^n).coeff j) (n+n)]
  unfold a
  rw [show 2*n = n + n by ring]
  refine sum_congr rfl (fun k hk => ?_)
  simp at hk
  have := sym n k (by omega)
  unfold T at this
  rw [show n + n = 2 * n by ring, ← this, sq]; rfl

private noncomputable def U (n : ℤ) : ℤ[X] :=
  C (8*n^2+18*n+9) * (X^6-1) + C (32*n^2+76*n+39) * (X^5-X) +
  C (8*n^2+10*n-3) * (X^4-X^2)

private lemma recU (n : ℕ) :
    A n * a (n+2) - B n * a (n+1) + D n * a n = 0 := by
  let G := U n * P^(2*n+1)
  have cert : X * derivative G - C (2*(n:ℤ)+4) * G =
      C 2 * (C (A n) * P^(2*n+4) - C (B n) * (X^2 * P^(2*n+2)) +
        C (D n) * (X^4 * P^(2*n))) := by
    unfold G
    rw [derivative_mul, derivative_pow_succ]
    unfold U P A B D
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_pow, derivative_one, Nat.cast_ofNat, Nat.cast_mul, pow_add]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_natCast, map_pow]
    ring
  have e := congrArg (fun q : ℤ[X] => q.coeff (2*n+4)) cert
  rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul, coeff_C_mul, coeff_add, coeff_sub,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul _ 2 (2*n+2), coeff_X_pow_mul] at e
  push_cast at e
  rw [aU,aU,aU,show 2*(n+2)=2*n+4 by omega, show 2*(n+1)=2*n+2 by omega]
  unfold T
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  linear_combination -e

end U

section D
open PowerSeries

noncomputable def Cf (m k : ℕ) : ℤ := coeff k (F ^ m)

lemma hI : (1 - X : ℤ⟦X⟧) ^ 2 * invOfUnit ((1 - X) ^ 2) 1 = 1 :=
  mul_invOfUnit _ _ (by simp)

lemma hQ (m : ℕ) : (1 - X : ℤ⟦X⟧) ^ 2 * F ^ (m+1) = (1 + X + X ^ 3 + X ^ 4) * F ^ m := by
  rw [pow_succ]; unfold F
  linear_combination ((1 + X + X ^ 3 + X ^ 4) * ((1 + X + X ^ 3 + X ^ 4) * invOfUnit ((1 - X) ^ 2) 1) ^ m) * hI

lemma hdI : (1 - X : ℤ⟦X⟧) * d⁄dX ℤ (invOfUnit ((1 - X) ^ 2) 1) = 2 * invOfUnit ((1 - X) ^ 2) 1 := by
  have h := congrArg (d⁄dX ℤ) hI
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, derivative_X, Derivation.map_one_eq_zero,
    smul_eq_mul, nsmul_eq_mul] at h
  push_cast at h
  linear_combination (-(1 - X) * d⁄dX ℤ (invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1)
    + 2 * invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) * hI + ((1 - X) * invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) * h

lemma hF' : (1 - X : ℤ⟦X⟧) * (1 + X + X ^ 3 + X ^ 4) * d⁄dX ℤ F =
    ((1 + 3 * X ^ 2 + 4 * X ^ 3) * (1 - X) + 2 * (1 + X + X ^ 3 + X ^ 4)) * F := by
  unfold F
  set I := invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, derivative_X, Derivation.map_one_eq_zero,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  linear_combination ((1 + X + X ^ 3 + X ^ 4) ^ 2) * hdI

lemma hD (m : ℕ) : (1 - X ^ 2 + X ^ 3 - X ^ 5 : ℤ⟦X⟧) * d⁄dX ℤ (F ^ m) =
    (m : ℤ⟦X⟧) * ((3 + X + 3 * X ^ 2 + 3 * X ^ 3 - 2 * X ^ 4) * F ^ m) := by
  rcases m with _ | m
  · simp
  · rw [Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    linear_combination ((m + 1 : ℤ⟦X⟧) * F ^ m) * hF'

private noncomputable def V (n : ℤ) : ℤ⟦X⟧ :=
  C (-8*n^2-18*n-9) * (1+X^4) + C (32*n^2+88*n+54) * (X+X^3) +
  C (-16*n^2-52*n-42) * X^2

set_option maxHeartbeats 600000 in
private lemma recD (n : ℕ) :
    A n * Cf (n+2) (n+2) - B n * Cf (n+1) (n+1) + D n * Cf n n = 0 := by
  let S : ℤ⟦X⟧ := 1-X
  let L : ℤ⟦X⟧ := 1+X^3
  let H := V n * L * F^n
  let G := S * invOfUnit ((1-X)^2) 1 ^ 2 * H
  have clearG : S^3 * G = H := by
    have hi : S^2 * invOfUnit ((1-X)^2) 1 = 1 := hI
    rw [show S^3 * G = (S^2 * invOfUnit ((1-X)^2) 1)^2 * H by unfold G; ring, hi]
    simp
  have diff : S^4 * d⁄dX ℤ G = S * d⁄dX ℤ H + 3*H := by
    have d := congrArg (d⁄dX ℤ) clearG
    simp [S, Derivation.leibniz] at d
    linear_combination (norm := (unfold S; ring)) S*d + 3*clearG
  have slope : S * L * d⁄dX ℤ (F^n) =
      (n : ℤ⟦X⟧) * (3 - 2*X + 5*X^2 - 2*X^3) * F^n := by
    apply mul_left_cancel₀ (show (1+X : ℤ⟦X⟧) ≠ 0 from
      fun e => by simpa using congrArg constantCoeff e)
    unfold S L
    linear_combination hD n
  have cert : X * d⁄dX ℤ G - C ((n:ℤ)+2) * G =
      C (A n) * F^(n+2) - C (B n) * (X * F^(n+1)) + C (D n) * (X^2 * F^n) := by
    apply mul_left_cancel₀ (show S^4 ≠ 0 from pow_ne_zero _
      (fun e => by simpa [S] using congrArg constantCoeff e))
    linear_combination (norm := (unfold H S L V A B D
                                 simp only [Derivation.leibniz, Derivation.leibniz_pow,
                                   smul_eq_mul, nsmul_eq_mul, map_add, derivative_X, derivative_C,
                                   Derivation.map_one_eq_zero]
                                 simp only [map_add, map_mul, map_sub, map_neg, map_ofNat, map_natCast, map_pow, map_one, Nat.cast_ofNat]
                                 ring))
      X*diff - C ((n:ℤ)+2)*S*clearG + X*V n*slope -
      C (A n) * (S^2*hQ (n+1) + (1+X+X^3+X^4)*hQ n) +
      C (B n) * X*S^2*hQ n
  have e := congrArg (coeff (n+2)) cert
  rw [map_sub, coeff_succ_X_mul, coeff_derivative, coeff_C_mul, map_add, map_sub,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul] at e
  push_cast at e
  unfold Cf
  linear_combination -e

theorem solution_main : ∀ n : ℕ, a n = coeff n (F^n) := by
  intro n
  change a n = Cf n n
  induction n using Nat.twoStepInduction with
  | zero => simp [a, Cf]
  | one =>
    have h := hQ 0
    simp only [pow_zero, mul_one, sub_sq, one_pow] at h
    have h0 := congrArg (coeff 0) h
    have h1 := congrArg (coeff 1) h
    simp [-eq_intCast, ← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_X, coeff_X_pow_mul'] at h0 h1
    norm_num [a, Cf, Finset.sum_range_succ, Polynomial.coeff_X, Polynomial.coeff_one]
    linarith
  | more n u v =>
    have e := recU n
    rw [u,v] at e
    apply mul_left_cancel₀ (show A n ≠ 0 by unfold A; positivity)
    linear_combination e - recD n
end D
end OMA.S_oeis_a082758_c2



namespace A082758c2
open Finset

lemma asc (a b : ℕ) : ∀ m : ℕ, ((a + b + m).choose (b + m) : ℤ) * ∏ x ∈ range m, ((b + x + 1 : ℕ) : ℤ) =
    ((a + b).choose b : ℤ) * ∏ x ∈ range m, ((a + b + x + 1 : ℕ) : ℤ) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.add_one_mul_choose_eq (a + b + m) (b + m)
    have h' : ((a + b + m + 1 : ℕ) : ℤ) * ((a + b + m).choose (b + m) : ℤ) =
        ((a + b + m + 1).choose (b + m + 1) : ℤ) * ((b + m + 1 : ℕ) : ℤ) := by exact_mod_cast h
    rw [prod_range_succ, prod_range_succ, show a + b + (m + 1) = a + b + m + 1 by ring,
      show b + (m + 1) = b + m + 1 by ring]
    linear_combination (∏ x ∈ range m, ((b + x + 1 : ℕ) : ℤ)) * h'.symm +
      ((a + b + m + 1 : ℕ) : ℤ) * ih

/-- the numbers below `p*j` prime to `p` -/
def I (p j : ℕ) : Finset ℕ := (range (p * j)).filter (fun i => ¬ p ∣ i)

lemma block (p j : ℕ) (hp : 2 ≤ p) (g : ℕ → ℤ) :
    ∏ i ∈ I p (j + 1), g i = (∏ i ∈ I p j, g i) * ∏ x ∈ range (p - 1), g (p * j + x + 1) := by
  unfold I
  rw [prod_filter, prod_filter, show p * (j + 1) = p * j + p by ring, prod_range_add]
  congr 1
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [prod_range_succ', Nat.add_sub_cancel]
  simp only [add_zero, dvd_mul_right, not_true_eq_false, if_false, mul_one]
  apply prod_congr rfl
  intro x hx
  rw [mem_range] at hx
  rw [if_pos, add_assoc]
  intro hd
  rw [Nat.dvd_add_right (dvd_mul_right _ j)] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

lemma ratio (p d : ℕ) (hp : 2 ≤ p) : ∀ j : ℕ,
    ((p * (d + j)).choose (p * j) : ℤ) * ∏ i ∈ I p j, (i : ℤ) =
      ((d + j).choose j : ℤ) * ∏ i ∈ I p j, ((i : ℤ) + (p * d : ℕ)) := by
  intro j
  induction j with
  | zero => simp [I]
  | succ j ih =>
    rw [block p j hp, block p j hp]
    have A := asc (p * d) (p * j) p
    conv at A => rw [show p = (p - 1) + 1 by omega]
    rw [prod_range_succ, prod_range_succ] at A
    rw [show p - 1 + 1 = p by omega] at A
    have B := Nat.add_one_mul_choose_eq (d + j) j
    have B' : ((d + j + 1 : ℕ) : ℤ) * ((d + j).choose j : ℤ) =
        ((d + j + 1).choose (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) := by exact_mod_cast B
    have e1 : p * (d + (j + 1)) = p * d + p * j + p := by ring
    have e2 : p * (j + 1) = p * j + p := by ring
    rw [e1, e2, show d + (j + 1) = d + j + 1 by ring]
    have hX : ∏ x ∈ range (p - 1), ((p * j + x + 1 : ℕ) : ℤ) =
        ∏ x ∈ range (p - 1), (((p * j + x + 1 : ℕ) : ℤ)) := rfl
    have hY : ∏ x ∈ range (p - 1), (((p * j + x + 1 : ℕ) : ℤ) + ((p * d : ℕ) : ℤ)) =
        ∏ x ∈ range (p - 1), ((p * d + p * j + x + 1 : ℕ) : ℤ) := by
      apply prod_congr rfl; intro x _; push_cast; ring
    rw [hY]
    have hne : ((p : ℤ) * ((j + 1 : ℕ) : ℤ)) ≠ 0 := by
      have : (0 : ℤ) < p := by omega
      positivity
    apply mul_right_cancel₀ hne
    rw [show p * j + (p - 1) + 1 = p * j + p by omega,
      show p * d + p * j + (p - 1) + 1 = p * d + p * j + p by omega] at A
    have c1 : ((p * j + p : ℕ) : ℤ) = (p : ℤ) * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    have c2 : ((p * d + p * j + p : ℕ) : ℤ) = (p : ℤ) * ((d + j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [c1, c2] at A
    rw [mul_add] at ih
    set X := ∏ x ∈ range (p - 1), ((p * j + x + 1 : ℕ) : ℤ)
    set Y := ∏ x ∈ range (p - 1), ((p * d + p * j + x + 1 : ℕ) : ℤ)
    set P0 := ∏ i ∈ I p j, (i : ℤ)
    set Q0 := ∏ i ∈ I p j, ((i : ℤ) + (p * d : ℕ))
    linear_combination P0 * A + (p : ℤ) * Y * ((d + j + 1 : ℕ) : ℤ) * ih + (p : ℤ) * Q0 * Y * B'

def E (S : Finset ℕ) : ℤ := ∑ s ∈ S, ∏ x ∈ S.erase s, (x : ℤ)

lemma expand1 (u : ℤ) (S : Finset ℕ) :
    ∃ R : ℤ, ∏ s ∈ S, ((s : ℤ) + u) = ∏ s ∈ S, (s : ℤ) + u * E S + u ^ 2 * R := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [E]⟩
  | insert a S ha ih =>
    obtain ⟨R, hR⟩ := ih
    have hE : E (insert a S) = ∏ x ∈ S, (x : ℤ) + (a : ℤ) * E S := by
      unfold E
      rw [sum_insert ha, Finset.erase_insert ha, mul_sum]
      congr 1
      apply sum_congr rfl
      intro x hx
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      rw [Finset.erase_insert_of_ne (Ne.symm hxa), prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    refine ⟨E S + (a : ℤ) * R + u * R, ?_⟩
    rw [prod_insert ha, prod_insert ha, hR, hE]
    ring

lemma Ediv (p j t : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hj : p ^ (t + 1) ∣ p * j) :
    ((p ^ (t + 1) : ℕ) : ℤ) ∣ E (I p j) := by
  set M := p ^ (t + 1)
  have cop : ∀ s ∈ I p j, Nat.Coprime s M := by
    intro s hs
    simp only [I, mem_filter] at hs
    exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hs.2).symm
  have inv1 : ∀ s ∈ I p j, (s : ZMod M) * (s : ZMod M)⁻¹ = 1 := fun s hs => ZMod.coe_mul_inv_eq_one s (cop s hs)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hE : ((E (I p j) : ℤ) : ZMod M) =
      (∏ x ∈ I p j, (x : ZMod M)) * ∑ s ∈ I p j, (s : ZMod M)⁻¹ := by
    unfold E
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [← prod_erase_mul _ _ hs, mul_assoc, inv1 s hs, mul_one]
  rw [hE]
  have hpj : ((p * j : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hj
  have hrefl : ∑ s ∈ I p j, (s : ZMod M)⁻¹ = -∑ s ∈ I p j, (s : ZMod M)⁻¹ := by
    have : ∑ s ∈ I p j, (s : ZMod M)⁻¹ = ∑ s ∈ I p j, ((p * j - s : ℕ) : ZMod M)⁻¹ := by
      apply Finset.sum_nbij' (fun i => p * j - i) (fun i => p * j - i)
      · intro s hs
        simp only [I, mem_filter, mem_range] at hs ⊢
        have s0 : 0 < s := Nat.pos_of_ne_zero (fun h => hs.2 (h ▸ dvd_zero p))
        refine ⟨by omega, fun hd => hs.2 ?_⟩
        have := Nat.dvd_sub (dvd_mul_right p j) hd
        rwa [Nat.sub_sub_self (by omega)] at this
      · intro s hs
        simp only [I, mem_filter, mem_range] at hs ⊢
        have s0 : 0 < s := Nat.pos_of_ne_zero (fun h => hs.2 (h ▸ dvd_zero p))
        refine ⟨by omega, fun hd => hs.2 ?_⟩
        have := Nat.dvd_sub (dvd_mul_right p j) hd
        rwa [Nat.sub_sub_self (by omega)] at this
      · intro s hs
        simp only [I, mem_filter, mem_range] at hs
        exact Nat.sub_sub_self (by omega)
      · intro s hs
        simp only [I, mem_filter, mem_range] at hs
        exact Nat.sub_sub_self (by omega)
      · intro s hs
        simp only [I, mem_filter, mem_range] at hs
        have hsub : p * j - (p * j - s) = s := by omega
        rw [hsub]
    conv_lhs => rw [this]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro s hs
    have hs' := hs
    simp only [I, mem_filter, mem_range] at hs'
    have hm : p * j - s ∈ I p j := by
      simp only [I, mem_filter, mem_range]
      have s0 : 0 < s := Nat.pos_of_ne_zero (fun h => hs'.2 (h ▸ dvd_zero p))
      refine ⟨by omega, fun hd => hs'.2 ?_⟩
      have := Nat.dvd_sub (dvd_mul_right p j) hd
      rwa [Nat.sub_sub_self (by omega)] at this
    have a1 := inv1 s hs
    have a2 := inv1 _ hm
    set c := ((p * j - s : ℕ) : ZMod M)⁻¹
    set b := (s : ZMod M)⁻¹
    rw [Nat.cast_sub hs'.1.le, hpj, zero_sub] at a2
    linear_combination -c * a1 - b * a2
  have two : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by
    have h := ZMod.coe_mul_inv_eq_one (n := M) 2 (Nat.Coprime.pow_right (t + 1)
      ((Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp2)))
    exact_mod_cast h
  have hW : ∑ s ∈ I p j, (s : ZMod M)⁻¹ = 0 := by
    linear_combination (2 : ZMod M)⁻¹ * hrefl - (∑ s ∈ I p j, (s : ZMod M)⁻¹) * two
  rw [hW, mul_zero]

lemma choose_pow_dvd (p n j v e j' : ℕ) (hp : p.Prime) (hn : p ^ v ∣ n) (hj0 : 0 < j)
    (hj : j = p ^ e * j') (hj' : ¬ p ∣ j') (he : e ≤ v) : p ^ (v - e) ∣ n.choose j := by
  rcases Nat.eq_zero_or_pos n with rfl | npos
  · rw [Nat.choose_eq_zero_of_lt hj0]
    exact dvd_zero _
  have h := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
  rw [Nat.sub_add_cancel npos, Nat.sub_add_cancel hj0] at h
  have h1 : p ^ (v - e) * p ^ e ∣ n.choose j * j' * p ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
    calc p ^ v ∣ n * (n - 1).choose (j - 1) := Dvd.dvd.mul_right hn _
      _ = n.choose j * j' * p ^ e := by rw [h, hj]; ring
  have h2 := Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos e) h1
  exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hj')).dvd_of_dvd_mul_right h2

lemma binom_sq (p n j v : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hn : p ^ v ∣ n) (hjn : j ≤ n) :
    ((p : ℤ) ^ (2 + 2 * v)) ∣ ((p * n).choose (p * j) : ℤ) ^ 2 - (n.choose j : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  obtain ⟨e, j', hj', hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj0.ne' p hp.one_lt.ne'
  set t := min v e with ht
  have htj : p ^ t ∣ j := hj ▸ Dvd.dvd.mul_right (pow_dvd_pow p (min_le_right v e)) _
  have htn : p ^ t ∣ n := (pow_dvd_pow p (min_le_left v e)).trans hn
  have hC : p ^ (v - t) ∣ n.choose j := by
    rcases le_total v e with hve | hev
    · rw [show v - t = 0 by omega, pow_zero]; exact one_dvd _
    · rw [show t = e by omega]; exact choose_pow_dvd p n j v e j' hp hn hj0 hj hj' hev
  obtain ⟨d, rfl⟩ : ∃ d, n = d + j := ⟨n - j, by omega⟩
  have htd : p ^ t ∣ d := by
    have := Nat.dvd_sub htn htj; rwa [Nat.add_sub_cancel] at this
  have hr := ratio p d hp.two_le j
  obtain ⟨R, hR⟩ := expand1 ((p * d : ℕ) : ℤ) (I p j)
  have hE := Ediv p j t hp hp2 (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p htj)
  set P := ∏ i ∈ I p j, (i : ℤ)
  set Q := ∏ i ∈ I p j, ((i : ℤ) + (p * d : ℕ))
  have hu : ((p : ℤ) ^ (t + 1)) ∣ ((p * d : ℕ) : ℤ) := by
    rw [pow_succ']; push_cast; exact mul_dvd_mul_left _ (by exact_mod_cast htd)
  have hQP : ((p : ℤ) ^ (2 + 2 * t)) ∣ Q - P := by
    rw [show Q - P = ((p * d : ℕ) : ℤ) * E (I p j) + ((p * d : ℕ) : ℤ) ^ 2 * R by rw [hR]; ring]
    apply dvd_add
    · rw [show 2 + 2 * t = (t + 1) + (t + 1) by ring, pow_add]
      exact mul_dvd_mul hu (by exact_mod_cast hE)
    · rw [show 2 + 2 * t = (t + 1) * 2 by ring, pow_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hu 2) _
  have hCz : ((p : ℤ) ^ (v - t)) ∣ ((d + j).choose j : ℤ) := by exact_mod_cast hC
  have key : ((p : ℤ) ^ (2 + 2 * v)) ∣
      (((p * (d + j)).choose (p * j) : ℤ) ^ 2 - ((d + j).choose j : ℤ) ^ 2) * P ^ 2 := by
    have : (((p * (d + j)).choose (p * j) : ℤ) ^ 2 - ((d + j).choose j : ℤ) ^ 2) * P ^ 2 =
        ((d + j).choose j : ℤ) ^ 2 * (Q - P) * (Q + P) := by
      linear_combination (((p * (d + j)).choose (p * j) : ℤ) * P + ((d + j).choose j : ℤ) * Q) * hr
    rw [this]
    apply Dvd.dvd.mul_right
    rw [show 2 + 2 * v = (v - t) * 2 + (2 + 2 * t) by omega, pow_add, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hCz 2) hQP
  have cop : IsCoprime ((p : ℤ) ^ (2 + 2 * v)) (P ^ 2) := by
    apply IsCoprime.pow
    have : P = ((∏ i ∈ I p j, i : ℕ) : ℤ) := by push_cast; rfl
    rw [this]
    apply Nat.isCoprime_iff_coprime.mpr
    apply Nat.Coprime.prod_right
    intro i hi
    simp only [I, mem_filter] at hi
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hi.2
  exact cop.dvd_of_dvd_mul_right key

open Polynomial

noncomputable def T (N : ℕ) : ℤ := ((1 + X + X ^ 2 : ℤ[X]) ^ N).coeff N

lemma omega_id {R : Type*} [CommRing R] (ζ : R) (h : ζ ^ 2 + ζ + 1 = 0) (N : ℕ) :
    ∑ k ∈ range (N + 1), ((N.choose k : R) ^ 2) * ζ ^ (2 * k) = (-ζ) ^ N * (T N : R) := by
  have key : ((1 + X : R[X]) ^ N).comp (C (ζ ^ 2) * X) * (1 + X) ^ N =
      (((1 + X + X ^ 2 : ℤ[X]) ^ N).map (Int.castRingHom R)).comp (C (-ζ) * X) := by
    rw [Polynomial.map_pow, pow_comp, pow_comp, ← mul_pow]
    congr 1
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, Polynomial.map_pow,
      add_comp, one_comp, X_comp, pow_comp]
    have h2 : ζ ^ 2 + 1 = -ζ := by linear_combination h
    have : C (ζ ^ 2) + 1 = C (-ζ) := by rw [← h2]; simp
    have h3 : (C (-ζ)) ^ 2 = C (ζ ^ 2) := by rw [← C_pow, neg_sq]
    linear_combination (X : R[X]) * this - X ^ 2 * h3
  have e := congrArg (fun q : R[X] => q.coeff N) key
  simp only [comp_C_mul_X_coeff, coeff_map, eq_intCast] at e
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (((1 + X : R[X]) ^ N).comp (C (ζ ^ 2) * X)).coeff i * ((1 + X : R[X]) ^ N).coeff j)] at e
  simp only [comp_C_mul_X_coeff, coeff_one_add_X_pow] at e
  rw [T, mul_comm, ← e]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.choose_symm (by simpa [Nat.lt_succ_iff] using hk)]
  ring


/-- weights `ω^m + ω^(2m)`. -/
def e (m : ℕ) : ℤ := if 3 ∣ m then 2 else -1

lemma e_root {R : Type*} [CommRing R] (ζ : R) (h : ζ ^ 2 + ζ + 1 = 0) (m : ℕ) :
    ζ ^ m + (ζ ^ 2) ^ m = (e m : R) := by
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * h
  have hz : ∀ m, ζ ^ m = ζ ^ (m % 3) := by
    intro m
    conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, h3, one_pow, one_mul]
  rw [← pow_mul, hz m, hz (2 * m), show 2 * m % 3 = 2 * (m % 3) % 3 by omega]
  unfold e
  have hr : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hh : m % 3
  · rw [if_pos (by omega)]; norm_num
  · rw [if_neg (by omega)]; push_cast; linear_combination h
  · rw [if_neg (by omega)]; push_cast; linear_combination h

lemma shifted {R : Type*} [CommRing R] (ζ : R) (h : ζ ^ 2 + ζ + 1 = 0) (N : ℕ) :
    ∑ k ∈ range (N + 1), ((N.choose k : R) ^ 2) * ζ ^ (2 * k + 2 * N) = (-1) ^ N * (T N : R) := by
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * h
  simp only [pow_add, ← mul_assoc]
  rw [← Finset.sum_mul, omega_id ζ h N, neg_pow, mul_comm 2 N, pow_mul]
  have : ζ ^ N * (ζ ^ N) ^ 2 = 1 := by rw [← pow_succ', ← pow_mul, mul_comm, pow_mul, h3, one_pow]
  linear_combination (-1) ^ N * (T N : R) * this

lemma int_id (N : ℕ) :
    ∑ k ∈ range (N + 1), ((N.choose k : ℤ) ^ 2) * e (2 * k + 2 * N) = 2 * (-1) ^ N * T N := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have h1 : ω ^ 2 + ω + 1 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at this
    linear_combination this
  have h3 : ω ^ 3 = 1 := hω.pow_eq_one
  have h2 : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
    linear_combination ω * h3 + h1
  apply Int.cast_injective (α := ℂ)
  push_cast
  have A := shifted ω h1 N
  have B := shifted (ω ^ 2) h2 N
  simp only [← e_root ω h1, mul_add, Finset.sum_add_distrib, A, B]
  ring

lemma nonmult (p n k v : ℕ) (hp : p.Prime) (hn : p ^ v ∣ n) (hk : ¬ p ∣ k) :
    p ^ (1 + v) ∣ (p * n).choose k := by
  have hk0 : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
  rcases Nat.eq_zero_or_pos (p * n) with h0 | hpos
  · rw [h0, Nat.choose_eq_zero_of_lt hk0]; exact dvd_zero _
  have h := Nat.add_one_mul_choose_eq (p * n - 1) (k - 1)
  rw [Nat.sub_add_cancel hpos, Nat.sub_add_cancel hk0] at h
  have h1 : p ^ (1 + v) ∣ (p * n).choose k * k := by
    rw [← h, pow_add, pow_one]
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_left p hn) _
  exact (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk)).dvd_of_dvd_mul_right h1

lemma e_mul (p m : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) : e (p * m) = e m := by
  unfold e
  have hc : Nat.Coprime 3 p := (Nat.coprime_primes (by norm_num) hp).mpr (Ne.symm hp3)
  by_cases h : 3 ∣ m
  · rw [if_pos h, if_pos (Dvd.dvd.mul_left h p)]
  · rw [if_neg h, if_neg (fun h' => h (hc.dvd_of_dvd_mul_left h'))]

lemma super (p n v : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hn : p ^ v ∣ n) :
    ((p : ℤ) ^ (2 + 2 * v)) ∣ T (p * n) - T n := by
  have A := int_id (p * n)
  have B := int_id n
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [pow_mul, hodd.neg_one_pow] at A
  set f : ℕ → ℤ := fun k => ((p * n).choose k : ℤ) ^ 2 * e (2 * k + 2 * (p * n)) with hf
  have himg : (range (p * n + 1)).filter (fun k => p ∣ k) = (range (n + 1)).image (fun j => p * j) := by
    ext k
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hk, c, rfl⟩
      exact ⟨c, by
        by_contra hc
        have : p * (n + 1) ≤ p * c := Nat.mul_le_mul_left p (by omega)
        have := hp.two_le
        nlinarith, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by nlinarith, dvd_mul_right p c⟩
  have hsplit : ∑ k ∈ range (p * n + 1), f k =
      ∑ j ∈ range (n + 1), ((p * n).choose (p * j) : ℤ) ^ 2 * e (2 * j + 2 * n) +
        ∑ k ∈ (range (p * n + 1)).filter (fun k => ¬ p ∣ k), f k := by
    rw [← sum_filter_add_sum_filter_not (range (p * n + 1)) (fun k => p ∣ k), himg,
      sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    congr 1
    apply sum_congr rfl
    intro j _
    simp only [hf]
    rw [show 2 * (p * j) + 2 * (p * n) = p * (2 * j + 2 * n) by ring, e_mul p _ hp hp3]
  have hdiff : 2 * (-1) ^ n * (T (p * n) - T n) =
      ∑ j ∈ range (n + 1), (((p * n).choose (p * j) : ℤ) ^ 2 - (n.choose j : ℤ) ^ 2) * e (2 * j + 2 * n) +
        ∑ k ∈ (range (p * n + 1)).filter (fun k => ¬ p ∣ k), f k := by
    simp only [sub_mul, sum_sub_distrib]
    linear_combination -A + B + hsplit
  have hdvd : ((p : ℤ) ^ (2 + 2 * v)) ∣ 2 * (-1) ^ n * (T (p * n) - T n) := by
    rw [hdiff]
    apply dvd_add
    · apply dvd_sum
      intro j hj
      exact Dvd.dvd.mul_right (binom_sq p n j v hp hp2 hn (by simpa [Nat.lt_succ_iff] using hj)) _
    · apply dvd_sum
      intro k hk
      simp only [mem_filter] at hk
      have h1 : ((p : ℤ) ^ (1 + v)) ∣ ((p * n).choose k : ℤ) := by exact_mod_cast nonmult p n k v hp hn hk.2
      simp only [hf]
      rw [show 2 + 2 * v = (1 + v) * 2 by ring, pow_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h1 2) _
  have cop : IsCoprime ((p : ℤ) ^ (2 + 2 * v)) (2 * (-1) ^ n) := by
    apply IsCoprime.mul_right
    · apply IsCoprime.pow_left
      have : ((2 : ℕ) : ℤ) = 2 := rfl
      rw [← this]
      exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp (by norm_num)).mpr hp2)
    · exact (isCoprime_one_right.neg_right).pow_right
  exact cop.dvd_of_dvd_mul_left hdvd

lemma gauss (p m k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ((p : ℤ) ^ k) ∣ T (p ^ k * m) - T (p ^ (k - 1) * m) := by
  have := Fact.mk hp
  set P : ℤ[X] := 1 + X + X ^ 2 with hP
  have h1 : (p : ℤ[X]) ∣ P ^ p - expand ℤ p P := by
    rw [← map_natCast C, C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc := Polynomial.coeff_map (p := P ^ p - expand ℤ p P) (Int.castRingHom (ZMod p)) i
    simp only [eq_intCast] at hc
    rw [← hc, Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self, coeff_zero]
  have e1 : p ^ k * m = p * (p ^ (k - 1) * m) := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  have h2 := (dvd_sub_pow_of_dvd_sub h1 (k - 1)).trans (sub_dvd_pow_sub_pow _ _ m)
  rw [Nat.sub_add_cancel hk] at h2
  have ea : ((P ^ p) ^ p ^ (k - 1)) ^ m = P ^ (p ^ k * m) := by
    rw [← pow_mul, ← pow_mul, e1]
  have eb : ((expand ℤ p P) ^ p ^ (k - 1)) ^ m = expand ℤ p (P ^ (p ^ (k - 1) * m)) := by
    rw [← pow_mul, map_pow]
  rw [ea, eb, ← map_natCast C, ← C_pow, C_dvd_iff_dvd_coeff] at h2
  have h3 := h2 (p ^ k * m)
  rw [coeff_sub] at h3
  conv at h3 => rhs; rhs; rw [e1, coeff_expand_mul' hp.pos]
  exact h3

end A082758c2

namespace A082758c2
open PowerSeries


lemma Iv_pow (d : ℕ) : (invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) ^ (d + 1) =
    mk fun m => ((2 * d + 1 + m).choose m : ℤ) := by
  have hI : (1 - X : ℤ⟦X⟧) ^ 2 * invOfUnit ((1 - X) ^ 2) 1 = 1 := mul_invOfUnit _ _ (by simp)
  have h1 : (1 - X : ℤ⟦X⟧) ^ (2 * d + 2) * (invOfUnit ((1 - X) ^ 2) 1) ^ (d + 1) = 1 := by
    rw [show 2 * d + 2 = 2 * (d + 1) by ring, pow_mul, ← mul_pow, hI, one_pow]
  have h2 := (invOneSubPow ℤ (2 * d + 2)).inv_val
  rw [invOneSubPow_inv_eq_one_sub_pow, show 2 * d + 2 = (2 * d + 1) + 1 by ring,
    invOneSubPow_val_succ_eq_mk_add_choose] at h2
  rw [show 2 * d + 2 = (2 * d + 1) + 1 by ring] at h1
  have : (mk fun m => ((2 * d + 1 + m).choose m : ℤ)) = mk fun m => ((2 * d + 1 + m).choose (2 * d + 1) : ℤ) := by
    ext m; simp [Nat.choose_symm_add]
  rw [this]
  calc (invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) ^ (d + 1)
      = ((1 - X) ^ (2 * d + 1 + 1) * (mk fun m => ((2 * d + 1 + m).choose (2 * d + 1) : ℤ))) *
          (invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) ^ (d + 1) := by rw [h2, one_mul]
    _ = (mk fun m => ((2 * d + 1 + m).choose (2 * d + 1) : ℤ)) := by
          rw [mul_comm ((1 - X : ℤ⟦X⟧) ^ _), mul_assoc, h1, mul_one]

lemma double_sum (n : ℕ) : coeff n (OMA.S_oeis_a082758_c2.F ^ n) =
    ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      if 3 * j + k ≤ n then
        ((n.choose k : ℤ) * (n.choose j : ℤ) * ((3 * n - 3 * j - k - 1).choose (n - 3 * j - k) : ℤ))
      else 0 := by
  rcases n with _ | d
  · simp
  set n := d + 1 with hn
  have hF : OMA.S_oeis_a082758_c2.F ^ n = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      ((n.choose j : ℤ) * (n.choose k : ℤ)) • (X ^ (j + 3 * k) *
        (invOfUnit ((1 - X : ℤ⟦X⟧) ^ 2) 1) ^ n) := by
    unfold OMA.S_oeis_a082758_c2.F
    rw [show (1 + X + X ^ 3 + X ^ 4 : ℤ⟦X⟧) = (X + 1) * (X ^ 3 + 1) by ring, mul_pow, mul_pow,
      add_pow, add_pow, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [one_pow, mul_one, zsmul_eq_mul]
    push_cast
    ring
  rw [hF, map_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [LinearMap.map_smul_of_tower, coeff_X_pow_mul', hn, Iv_pow, smul_eq_mul]
  by_cases h : 3 * k + j ≤ d + 1
  · rw [if_pos (by omega), if_pos h, coeff_mk]
    rw [show 3 * (d + 1) - 3 * k - j - 1 = 2 * d + 1 + (d + 1 - (j + 3 * k)) by omega,
      show d + 1 - 3 * k - j = d + 1 - (j + 3 * k) by omega]
  · rw [if_neg (by omega), if_neg h, mul_zero]

end A082758c2

namespace A082758c2

lemma T_eq (N : ℕ) : T N = OMA.S_oeis_a082758_c2.T N N := rfl

theorem final : (∀ n : ℕ, OMA.S_oeis_a082758_c2.a n =
      PowerSeries.coeff n (OMA.S_oeis_a082758_c2.F ^ n)) ∧
    (∀ n : ℕ, OMA.S_oeis_a082758_c2.a n = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      if 3 * j + k ≤ n then
        ((n.choose k : ℤ) * (n.choose j : ℤ) * ((3 * n - 3 * j - k - 1).choose (n - 3 * j - k) : ℤ))
      else 0) ∧
    (∀ p n k : ℕ, p.Prime → 0 < n → 0 < k →
      OMA.S_oeis_a082758_c2.a (n * p ^ k) ≡ OMA.S_oeis_a082758_c2.a (n * p ^ (k - 1)) [ZMOD (p : ℤ) ^ k]) ∧
    (∀ p n k : ℕ, p.Prime → 5 ≤ p → 0 < n → 0 < k →
      OMA.S_oeis_a082758_c2.a (n * p ^ k) ≡ OMA.S_oeis_a082758_c2.a (n * p ^ (k - 1))
        [ZMOD (p : ℤ) ^ (2 * k)]) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℤ) * (2 * n - 1) * (4 * n - 5) * OMA.S_oeis_a082758_c2.a n =
      (9 - 9 * n) * (4 * n - 1) * (2 * n - 3) * OMA.S_oeis_a082758_c2.a (n - 2) +
        (4 * n - 3) * (20 * n ^ 2 - 30 * n + 7) * OMA.S_oeis_a082758_c2.a (n - 1)) := by
  have hU : ∀ n, OMA.S_oeis_a082758_c2.a n = T (2 * n) := fun n => by
    rw [T_eq, OMA.S_oeis_a082758_c2.aU]
  refine ⟨OMA.S_oeis_a082758_c2.solution_main, fun n => ?_, fun p n k hp _ hk => ?_,
    fun p n k hp hp5 _ hk => ?_, fun n hn => ?_⟩
  · rw [OMA.S_oeis_a082758_c2.solution_main, double_sum]
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, hU, hU, show 2 * (n * p ^ k) = p ^ k * (2 * n) by ring,
      show 2 * (n * p ^ (k - 1)) = p ^ (k - 1) * (2 * n) by ring]
    exact gauss p (2 * n) k hp hk
  · apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, hU, hU]
    have e1 : 2 * (n * p ^ k) = p * (2 * n * p ^ (k - 1)) := by
      rw [show 2 * (n * p ^ k) = 2 * n * p ^ k by ring]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have h := super p (2 * n * p ^ (k - 1)) (k - 1) hp (by omega) (by omega) (dvd_mul_left _ _)
    rw [show 2 + 2 * (k - 1) = 2 * k by omega] at h
    rw [e1, show 2 * (n * p ^ (k - 1)) = 2 * n * p ^ (k - 1) by ring]
    exact h
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := OMA.S_oeis_a082758_c2.recU m
    unfold OMA.S_oeis_a082758_c2.A OMA.S_oeis_a082758_c2.B OMA.S_oeis_a082758_c2.D at h
    rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega]
    push_cast at h ⊢
    linear_combination h

end A082758c2

theorem OMA.solution : type_of% @OMA.S_oeis_a082758_c2.main := A082758c2.final
