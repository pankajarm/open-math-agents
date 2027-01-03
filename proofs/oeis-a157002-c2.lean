import OMAStatements.S_oeis_a157002_c2

/-!
# Proof of A157002 (complete edition)

Proves all four conjuncts for OEIS A157002:
1. Mathar's order-4 recurrence for `a`, adapting the current upstream proof of `oeis-a157002`
   on main (`@Cameron-Lyons`, shortening `@Ixionnyu` PR 402819, `@hodgen-ai` PR 61880, and
   `@ivillar` PR 33546).
2. Exact equivalence `aCatalan n = a n` for all `n : ℕ`, by substituting `y = X * (1 - X^2)`
   into the Catalan generating function `C = 1 + X * C^2`, computing the coefficients of
   `G = (1 - X) * C.subst y` as `aCatalan n`, and comparing with `F = PowerSeries.mk a` via
   their shared quadratic equation `F = 1 + X * (F * F - 1 + X * (F * F))`.
3. Mathar's order-4 recurrence directly for `aCatalan`.
4. Both algebraic generating-function identities for `PowerSeries.mk aCatalan`.

Credit: `@pankajarm`; extending `oeis-a157002` by `@vivanpoddar` (statement PR 16874),
`@ivillar` (first proof PR 33546), `@hodgen-ai` (PR 61880), `@Ixionnyu` (PR 402819), and
`@Cameron-Lyons` (current proof on main).
-/

open PowerSeries Finset OMA.S_oeis_a157002_c2

namespace OMA.P_oeis_a157002_c2

private lemma catalan_gf :
    let C : PowerSeries ℤ := PowerSeries.mk (fun k => (catalan k : ℤ))
    C = 1 + X * (C * C) := by
  intro C
  ext n
  cases n with
  | zero => simp [C, catalan_zero]
  | succ n =>
    rw [map_add, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
      coeff_succ_X_mul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      catalan_succ, Finset.sum_range]
    push_cast
    simp [C]

private lemma coeff_riordan_col (k n : ℕ) :
    coeff n ((1 - X : PowerSeries ℤ) * (X * (1 - X ^ 2)) ^ k) =
      if k ≤ n then (-1 : ℤ) ^ ((n - k + 1) / 2) * (k.choose ((n - k) / 2) : ℤ) else 0 := by
  rw [mul_pow, ← mul_assoc, mul_comm (1 - X : PowerSeries ℤ) (X ^ k), mul_assoc, coeff_X_pow_mul']
  split_ifs with hkn
  · set d := n - k
    have hpow : (1 - X ^ 2 : PowerSeries ℤ) ^ k =
        ∑ j ∈ range (k + 1), PowerSeries.C ((-1 : ℤ) ^ j * (k.choose j : ℤ)) * X ^ (2 * j) := by
      have hcomm : Commute (-X ^ 2 : PowerSeries ℤ) (1 : PowerSeries ℤ) := Commute.one_right _
      rw [sub_eq_add_neg, add_comm, hcomm.add_pow]
      refine sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      have hC : ((-1 : PowerSeries ℤ) ^ j * (k.choose j : PowerSeries ℤ)) =
          PowerSeries.C ((-1 : ℤ) ^ j * (k.choose j : ℤ)) := by
        simp [map_mul, map_pow]
      calc
        (-1 : PowerSeries ℤ) ^ j * X ^ (2 * j) * (k.choose j : PowerSeries ℤ) =
            ((-1 : PowerSeries ℤ) ^ j * (k.choose j : PowerSeries ℤ)) * X ^ (2 * j) := by ring
        _ = PowerSeries.C ((-1 : ℤ) ^ j * (k.choose j : ℤ)) * X ^ (2 * j) := by rw [hC]
    rw [hpow, sub_mul, one_mul, map_sub, mul_sum, map_sum, map_sum]
    have h1 : ∀ j ∈ range (k + 1),
        coeff d (PowerSeries.C ((-1 : ℤ) ^ j * (k.choose j : ℤ)) * X ^ (2 * j)) =
          if d = 2 * j then (-1 : ℤ) ^ j * (k.choose j : ℤ) else 0 := by
      intro j _
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs <;> ring
    have h2 : ∀ j ∈ range (k + 1),
        coeff d (X * (PowerSeries.C ((-1 : ℤ) ^ j * (k.choose j : ℤ)) * X ^ (2 * j))) =
          if d = 2 * j + 1 then (-1 : ℤ) ^ j * (k.choose j : ℤ) else 0 := by
      intro j _
      rw [show X * (PowerSeries.C ((-1 : ℤ) ^ j * (k.choose j : ℤ)) * X ^ (2 * j)) =
          PowerSeries.C ((-1 : ℤ) ^ j * (k.choose j : ℤ)) * X ^ (2 * j + 1) by
        rw [pow_succ]; ring]
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs <;> ring
    rw [sum_congr rfl h1, sum_congr rfl h2]
    rcases Nat.even_or_odd d with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hd2 : d = 2 * j := by omega
      have hdiv1 : (d + 1) / 2 = j := by omega
      have hdiv2 : d / 2 = j := by omega
      rw [hdiv1, hdiv2]
      have hsum2 : ∑ i ∈ range (k + 1), (if d = 2 * i + 1 then (-1 : ℤ) ^ i * (k.choose i : ℤ) else 0) = 0 :=
        sum_eq_zero fun i _ => if_neg (by omega)
      rw [hsum2, sub_zero]
      by_cases hjk : j ≤ k
      · rw [sum_eq_single j]
        · simp [hd2]
        · intro i _ hne; exact if_neg (by omega)
        · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < j), Nat.cast_zero, mul_zero]
        exact sum_eq_zero fun i hi => if_neg (by have := mem_range.mp hi; omega)
    · have hd2 : d = 2 * j + 1 := by omega
      have hdiv1 : (d + 1) / 2 = j + 1 := by omega
      have hdiv2 : d / 2 = j := by omega
      rw [hdiv1, hdiv2]
      have hsum1 : ∑ i ∈ range (k + 1), (if d = 2 * i then (-1 : ℤ) ^ i * (k.choose i : ℤ) else 0) = 0 :=
        sum_eq_zero fun i _ => if_neg (by omega)
      rw [hsum1, zero_sub]
      by_cases hjk : j ≤ k
      · rw [sum_eq_single j]
        · rw [if_pos hd2, pow_succ]; ring
        · intro i _ hne; exact if_neg (by omega)
        · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < j), Nat.cast_zero, mul_zero]
        have h0 : ∑ i ∈ range (k + 1), (if d = 2 * i + 1 then (-1 : ℤ) ^ i * (k.choose i : ℤ) else 0) = 0 :=
          sum_eq_zero fun i hi => if_neg (by have := mem_range.mp hi; omega)
        rw [h0, neg_zero]
  · rfl

private lemma aCatalan_gf :
    let F : PowerSeries ℤ := PowerSeries.mk aCatalan
    F = 1 + X * (F * F - 1 + X * (F * F)) := by
  let C : PowerSeries ℤ := PowerSeries.mk (fun k => (catalan k : ℤ))
  let y : PowerSeries ℤ := X * (1 - X ^ 2)
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero (by
    rw [map_mul]
    change constantCoeff X * _ = 0
    rw [constantCoeff_X, zero_mul])
  let G : PowerSeries ℤ := (1 - X) * C.subst y
  have hG_eq : G = PowerSeries.mk aCatalan := by
    ext n
    rw [coeff_mk]
    dsimp only [G]
    have hcoeff_subst : ∀ m : ℕ, coeff m (C.subst y) =
        ∑ k ∈ range (m + 1), (catalan k : ℤ) * coeff m (y ^ k) := by
      intro m
      change MvPowerSeries.coeff (Finsupp.single () m) (C.subst y) = _
      rw [PowerSeries.coeff_subst hy]
      rw [finsum_eq_sum_of_support_subset _ (s := range (m + 1))]
      · refine sum_congr rfl fun k _ => ?_
        change coeff k C * coeff m (y ^ k) = _
        simp [C]
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        rw [mem_coe, mem_range]
        by_contra hlt
        have hpow_y : y ^ k = X ^ k * (1 - X ^ 2) ^ k := mul_pow _ _ _
        have hz : MvPowerSeries.coeff (Finsupp.single () m) (y ^ k) = 0 := by
          change coeff m (y ^ k) = 0
          rw [hpow_y, coeff_X_pow_mul', if_neg (by omega)]
        exact hk (by simp [hz])
    -- Compute coeff n ((1 - X) * C.subst y) directly via sub_mul.
    rw [sub_mul, one_mul, map_sub, hcoeff_subst n]
    cases n with
    | zero =>
      simp [aCatalan, y, catalan_zero]
    | succ n =>
      rw [coeff_succ_X_mul, hcoeff_subst n]
      have hext : ∑ k ∈ range (n + 1), (catalan k : ℤ) * coeff n (y ^ k) =
          ∑ k ∈ range (n + 2), (catalan k : ℤ) * coeff n (y ^ k) := by
        symm
        rw [sum_range_succ]
        have hz : coeff n (y ^ (n + 1)) = 0 := by
          rw [show y ^ (n + 1) = X ^ (n + 1) * (1 - X ^ 2) ^ (n + 1) from mul_pow _ _ _,
            coeff_X_pow_mul', if_neg (by omega)]
        rw [hz, mul_zero, add_zero]
      rw [hext, ← sum_sub_distrib]
      unfold aCatalan
      refine sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n + 1 := mem_range_succ_iff.mp hk
      have hcol := coeff_riordan_col k (n + 1)
      rw [if_pos hkn] at hcol
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul] at hcol
      rw [← mul_sub, ← hcol]
      ring
  rw [← hG_eq]
  have hC : C = 1 + X * (C * C) := catalan_gf
  have hCy : C.subst y = 1 + y * (C.subst y * C.subst y) := by
    have h1 := congrArg (PowerSeries.subst y) hC
    have hsubst1 : (1 : PowerSeries ℤ).subst y = 1 := by
      ext m
      change MvPowerSeries.coeff (Finsupp.single () m) ((1 : PowerSeries ℤ).subst y) = _
      rw [PowerSeries.coeff_subst hy, finsum_eq_single _ 0]
      · change coeff 0 (1 : PowerSeries ℤ) * coeff m (y ^ 0) = coeff m (1 : PowerSeries ℤ)
        simp
      · intro k hk
        change coeff k (1 : PowerSeries ℤ) * _ = 0
        rw [coeff_one, if_neg hk, zero_mul]
    rw [PowerSeries.subst_add hy, hsubst1, PowerSeries.subst_mul hy,
      PowerSeries.subst_X hy, PowerSeries.subst_mul hy] at h1
    exact h1
  dsimp only [G, y] at hCy ⊢
  linear_combination (1 - X) * hCy

private lemma a_gf :
    let F : PowerSeries ℤ := PowerSeries.mk a
    F = 1 + X * (F * F - 1 + X * (F * F)) := by
  intro F
  ext (_ | _ | n) <;>
    simp [a, F, coeff_mul _ (mk a), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]

private lemma aCatalan_eq_a (n : ℕ) : aCatalan n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := congrArg (coeff n) aCatalan_gf
    have h2 := congrArg (coeff n) a_gf
    cases n with
    | zero =>
      simp only [coeff_mk, map_add, coeff_one, ite_true, coeff_zero_X_mul, add_zero] at h1 h2
      omega
    | succ n =>
      cases n with
      | zero =>
        rw [coeff_mk, map_add, coeff_one, if_neg (Nat.succ_ne_zero 0), zero_add,
          coeff_succ_X_mul, map_add, map_sub, coeff_zero_X_mul, coeff_one, if_pos rfl,
          coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1 h2
        simp only [range_one, sum_singleton, Nat.sub_zero, coeff_mk] at h1 h2
        have h0 : aCatalan 0 = a 0 := ih 0 (by omega)
        rw [h0] at h1
        rw [Nat.zero_add]
        linarith
      | succ n =>
        rw [coeff_mk, map_add, coeff_one, if_neg (Nat.succ_ne_zero _), zero_add,
          coeff_succ_X_mul, map_add, map_sub, coeff_one, if_neg (Nat.succ_ne_zero _),
          coeff_succ_X_mul, coeff_mul, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1 h2
        simp only [coeff_mk] at h1 h2
        have hsum1 : ∑ x ∈ range (n + 1).succ, aCatalan x * aCatalan (n + 1 - x) =
            ∑ x ∈ range (n + 1).succ, a x * a (n + 1 - x) := by
          refine sum_congr rfl fun x hx => ?_
          have hx' : x < n + 2 := mem_range.mp hx
          rw [ih x (by omega), ih (n + 1 - x) (by omega)]
        have hsum2 : ∑ x ∈ range n.succ, aCatalan x * aCatalan (n - x) =
            ∑ x ∈ range n.succ, a x * a (n - x) := by
          refine sum_congr rfl fun x hx => ?_
          have hx' : x < n + 1 := mem_range.mp hx
          rw [ih x (by omega), ih (n - x) (by omega)]
        rw [hsum1, hsum2] at h1
        linarith

private lemma parent_rec : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 1) * a n + 3 * (-(n : ℤ) + 1) * a (n - 1) + 2 * (-2 * (n : ℤ) + 1) * a (n - 2)
      + 2 * (2 * (n : ℤ) - 7) * a (n - 3) + 2 * (2 * (n : ℤ) - 7) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := le_iff_exists_add'.mp hn
  let F := PowerSeries.mk a
  have w : F = 1 + X * (F * F - 1 + X * (F * F)) := a_gf
  have h := congr(d⁄dX ℤ $w)
  simp at h
  let U := d⁄dX ℤ (X * F)
  have E : X * (X * (3 • U - 3 • F + X * (4 • U + 2 • F + X * (6 • F - 4 • U + X * (2 • F - 4 • U)))) - U) = 3 • X ^ 3 - X := by
    simp [U]
    grind
  apply_fun coeff (m + 5) at E
  simp [F, U, coeff_derivative, coeff_X, -nsmul_eq_mul, -Derivation.leibniz] at E ⊢
  linarith

end OMA.P_oeis_a157002_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a157002_c2.main := by
  refine ⟨OMA.P_oeis_a157002_c2.parent_rec, OMA.P_oeis_a157002_c2.aCatalan_eq_a, ?_, ?_⟩
  · intro n hn
    simp only [OMA.P_oeis_a157002_c2.aCatalan_eq_a]
    exact OMA.P_oeis_a157002_c2.parent_rec n hn
  · dsimp only
    have hgf : PowerSeries.mk aCatalan =
        1 + X * (PowerSeries.mk aCatalan * PowerSeries.mk aCatalan - 1 +
          X * (PowerSeries.mk aCatalan * PowerSeries.mk aCatalan)) :=
      OMA.P_oeis_a157002_c2.aCatalan_gf
    constructor
    · linear_combination -hgf
    · linear_combination -4 * X * (1 + X) * hgf
