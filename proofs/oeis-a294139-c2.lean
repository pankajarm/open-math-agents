import OMAStatements.S_oeis_a294139_c2

/-!
# Proof of `oeis-a294139-c2`

- Part 1 (`parent_conjuncts`): Barker's even and odd closed forms and order-7 linear recurrence,
  preserved from `proofs/oeis-a294139.lean` (`@ivillar` PR 13883, shortened by `@builtfirst-ops`
  PR 33926, `@jacksundaynature` PR 38824, and `@vubui` PR 49074).
- Part 2 (`a_init`): Direct verification of `a(0)..a(7)`.
- Part 3 (`gf_cleared`, `gf_explicit`): Coefficient-by-coefficient proof of Barker's omitted
  rational generating function `((1 - X)^4 * (1 + X)^3) * g = X^3 * (12 + 11*X + 11*X^2 + 2*X^3)`
  in `PowerSeries ℚ` from `a_init` (for `n ≤ 7`) and the order-7 recurrence (for `n > 7`),
  followed by inversion of the unit `(1 - X)^4 * (1 + X)^3`.
- Part 4 (`a_eq_rect_sum`): Bijection `i ↦ (i, n - i)` between `Finset.Icc 1 ((n - 1) / 2)` and
  positive-integer rectangles `(W, L)` with `1 ≤ W < L` and `W + L = n`.

Credit: `@pankajarm`; extending `oeis-a294139` by `@ivillar` (statement PR 10044, first proof
PR 13883), `@builtfirst-ops` (PR 33926), `@jacksundaynature` (PR 38824), and `@vubui` (PR 49074).
-/

namespace A294139C2

open PowerSeries OMA.S_oeis_a294139_c2

private lemma parent_conjuncts :
    (∀ n : ℕ, 1 ≤ n → Even n → (a n : ℚ) = (n : ℚ) * (6 * n - 1) * (n - 2) / 8) ∧
    (∀ n : ℕ, Odd n → (a n : ℚ) = (n : ℚ) * (3 * n - 1) * (n - 1) / 4) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) +
        a (n - 6) - a (n - 7)) := by
  have s n m (_ : m ≤ n) : (∑ i ∈ .Icc 1 m, (2 * i ^ 2 + 2 * (n - i) ^ 2 + i * (n - i)) : ℕ) =
      (m * (m + 1) * (2 * m + 1 - 3 * n) / 2 + 2 * n ^ 2 * m : ℚ) := by
    induction m <;> simp_all [Finset.sum_Icc_succ_top, le_of_lt]
    ring
  refine ⟨fun n h ⟨j, e⟩ => e ▸ ?_, fun n ⟨j, e⟩ => e ▸ ?_, fun n hn => (show n-8+8 = n by omega) ▸ ?_⟩
  all_goals
    qify
    simp (disch := omega) only [a, s, Nat.reduceSubDiff, push_cast,
      show ∀ x, (x+2)/2 = x/2+1 ∧ (x+x-1)/2 = x-1 ∧ 2*x/2 = x by omega]
    ring

private lemma a_init :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 12 ∧ a 4 = 23 ∧ a 5 = 70 ∧ a 6 = 105 ∧ a 7 = 210 := by
  decide

private lemma gf_cleared :
    ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ) * g =
      X ^ 3 * (12 + 11 * X + 11 * X ^ 2 + 2 * X ^ 3) := by
  have hL :
      ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ) * g =
        g - g * X - C 3 * (g * X ^ 2) + C 3 * (g * X ^ 3) + C 3 * (g * X ^ 4)
          - C 3 * (g * X ^ 5) - g * X ^ 6 + g * X ^ 7 := by
    simp only [map_ofNat]
    ring
  have hR :
      (X ^ 3 * (12 + 11 * X + 11 * X ^ 2 + 2 * X ^ 3) : PowerSeries ℚ) =
        C 12 * X ^ 3 + C 11 * X ^ 4 + C 11 * X ^ 5 + C 2 * X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext n
  have hrec := parent_conjuncts.2.2
  have hinit := a_init
  by_cases hn : 7 < n
  · obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 (show 8 ≤ n by omega)
    have hq :
        (a (k + 8) : ℚ) = (a (k + 7) : ℚ) + 3 * (a (k + 6) : ℚ) - 3 * (a (k + 5) : ℚ)
          - 3 * (a (k + 4) : ℚ) + 3 * (a (k + 3) : ℚ) + (a (k + 2) : ℚ) - (a (k + 1) : ℚ) := by
      have h := hrec (k + 8) (by omega)
      simp only [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega,
        show k + 8 - 3 = k + 5 by omega, show k + 8 - 4 = k + 4 by omega,
        show k + 8 - 5 = k + 3 by omega, show k + 8 - 6 = k + 2 by omega,
        show k + 8 - 7 = k + 1 by omega] at h
      exact_mod_cast h
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C, g, PowerSeries.coeff_mk]
    have h2 : 2 ≤ k + 8 := by omega
    have h3 : 3 ≤ k + 8 := by omega
    have h4 : 4 ≤ k + 8 := by omega
    have h5 : 5 ≤ k + 8 := by omega
    have h6 : 6 ≤ k + 8 := by omega
    have h7 : 7 ≤ k + 8 := by omega
    simp only [h2, h3, h4, h5, h6, h7, ↓reduceIte,
      show k + 8 - 2 = k + 6 by omega, show k + 8 - 3 = k + 5 by omega,
      show k + 8 - 4 = k + 4 by omega, show k + 8 - 5 = k + 3 by omega,
      show k + 8 - 6 = k + 2 by omega, show k + 8 - 7 = k + 1 by omega,
      show k + 5 ≠ 0 by omega, show k + 4 ≠ 0 by omega,
      show k + 3 ≠ 0 by omega, show k + 2 ≠ 0 by omega]
    linarith
  · interval_cases n <;>
      simp [PowerSeries.coeff_mul_X_pow', g, hinit] <;>
      norm_num

private lemma gf_explicit :
    g = X ^ 3 * (12 + 11 * X + 11 * X ^ 2 + 2 * X ^ 3) *
      ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ)⁻¹ := by
  have hd : constantCoeff ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ) ≠ 0 := by
    simp
  have hinv := PowerSeries.inv_mul_cancel ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ) hd
  calc
    g = 1 * g := (one_mul g).symm
    _ = (((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ)⁻¹ *
          ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ)) * g := by rw [hinv]
    _ = ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ)⁻¹ *
          (((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ) * g) := by rw [mul_assoc]
    _ = ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ)⁻¹ *
          (X ^ 3 * (12 + 11 * X + 11 * X ^ 2 + 2 * X ^ 3)) := by rw [gf_cleared]
    _ = X ^ 3 * (12 + 11 * X + 11 * X ^ 2 + 2 * X ^ 3) *
          ((1 - X) ^ 4 * (1 + X) ^ 3 : PowerSeries ℚ)⁻¹ := mul_comm _ _

private lemma a_eq_rect_sum (n : ℕ) :
    a n = ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 = n),
      (p.1 * p.2 + 2 * p.1 ^ 2 + 2 * p.2 ^ 2) := by
  unfold a
  refine Finset.sum_nbij (fun i => (i, n - i)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ h
    exact (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine ⟨p.1, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    · exact Prod.ext rfl (by dsimp only; omega)
  · intro i _
    dsimp only
    ring

end A294139C2

theorem OMA.solution : type_of% @OMA.S_oeis_a294139_c2.main :=
  ⟨A294139C2.parent_conjuncts.1, A294139C2.parent_conjuncts.2.1, A294139C2.parent_conjuncts.2.2,
   A294139C2.gf_cleared, A294139C2.gf_explicit, A294139C2.a_init, A294139C2.a_eq_rect_sum⟩
