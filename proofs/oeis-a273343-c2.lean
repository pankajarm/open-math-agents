import OMAStatements.S_oeis_a273343_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A273343 (first columns of bargraphs).

Plan. For height lists drawn after a column of height p let E p be the g.f. (x marks width plus
up steps) and Sg p = Sum_(j >= 0) x^j E (p+1+j). Removing the first column gives
E p = 1 + x (E 1 + ... + E p + x Sg p) and Sg p = E (p+1) + x Sg (p+1); the 2 x 2 step has
determinant x, so the determinants of neighbours vanish. Hence Sg p / E p is constant, E 0 E (p+1) = E 1 E p and
(1 - x) Sg p = E 0 E (p+1). The first-column sum is x^2 T 0 with T p = Sum_j (j+1) x^j E (p+1+j),
T p = Sg p + x T (p+1), and (1 - x) T p = E 0 Sg p follows since the difference is divisible by
every power of x. The quadratic for s = Sg 0 and its root give the series. The recurrence then
follows as in the former proof (PR 33877 by @PrimordialAA and its shortening); the square-root
lemmas are those of the proof of oeis-a273351 by @ivillar.
-/

namespace OMA.P_oeis_a273343_c2

open PowerSeries OMA.S_oeis_a273343_c2
/-- Lists of heights at least 1 with length plus up steps (after a column of height `p`) equal to `n`. -/
def L : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | p, n + 1 => (Finset.range (p + n)).biUnion fun i =>
      (L (i + 1) (n - (i + 1 - p))).map ⟨List.cons (i + 1), List.cons_injective⟩
termination_by _ n => n
decreasing_by omega

lemma L_zero (p : ℕ) : L p 0 = {[]} := by rw [L]

lemma L_succ (p n : ℕ) : L p (n + 1) = (Finset.range (p + n)).biUnion fun i =>
      (L (i + 1) (n - (i + 1 - p))).map ⟨List.cons (i + 1), List.cons_injective⟩ := by
  rw [L]

lemma mem_L (n : ℕ) : ∀ (p : ℕ) (l : List ℕ),
    l ∈ L p n ↔ (∀ x ∈ l, 1 ≤ x) ∧ l.length + upFrom p l = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p l
    cases n with
    | zero =>
      rw [L_zero]
      cases l with
      | nil => simp [upFrom]
      | cons x t => simp
    | succ n =>
      rw [L_succ]
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i, hi, t, ht, rfl⟩
        rw [ih _ (by omega)] at ht
        obtain ⟨h1, h2⟩ := ht
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact h1 x hx
        · simp only [List.length_cons, upFrom]
          omega
      · rintro ⟨h1, h2⟩
        cases l with
        | nil => simp [upFrom] at h2
        | cons x t =>
          have hx : 1 ≤ x := h1 x (List.mem_cons_self ..)
          simp only [List.length_cons, upFrom] at h2
          refine ⟨x - 1, by omega, t, ?_, by congr 1; omega⟩
          rw [ih _ (by omega)]
          refine ⟨fun y hy => h1 y (List.mem_cons_of_mem _ hy), ?_⟩
          have : x - 1 + 1 = x := by omega
          rw [this]
          omega

lemma L_disj (p n : ℕ) : ∀ i ∈ Finset.range (p + n), ∀ j ∈ Finset.range (p + n), i ≠ j →
    Disjoint ((L (i + 1) (n - (i + 1 - p))).map ⟨List.cons (i + 1), List.cons_injective⟩)
      ((L (j + 1) (n - (j + 1 - p))).map ⟨List.cons (j + 1), List.cons_injective⟩) := by
  intro i _ j _ hij
  rw [Finset.disjoint_left]
  intro l hl hl'
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hl hl'
  obtain ⟨t, _, rfl⟩ := hl
  obtain ⟨t', _, h⟩ := hl'
  apply hij
  have := (List.cons_eq_cons.1 h).1
  omega

/-- Sums over `L p (n+1)` split by the first column. -/
lemma sum_L_succ (p n : ℕ) (f : List ℕ → ℚ) : ∑ l ∈ L p (n + 1), f l =
    ∑ i ∈ Finset.range (p + n), ∑ t ∈ L (i + 1) (n - (i + 1 - p)), f ((i + 1) :: t) := by
  rw [L_succ, Finset.sum_biUnion (L_disj p n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_map]
  rfl

/-- The number of height lists in `L p n`. -/
noncomputable def W (p n : ℕ) : ℚ := ∑ _l ∈ L p n, (1 : ℚ)

lemma W_zero (p : ℕ) : W p 0 = 1 := by simp [W, L_zero]

lemma W_succ (p n : ℕ) : W p (n + 1) =
    ∑ i ∈ Finset.range (p + n), W (i + 1) (n - (i + 1 - p)) := by
  rw [W, sum_L_succ]
  rfl

noncomputable def E (p : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (W p)
noncomputable def Sg (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), W (p + 1 + j) (n - j)

lemma R1 (p : ℕ) : E p = 1 + X * (∑ i ∈ Finset.range p, E (i + 1) + X * Sg p) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [E, W_zero]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (by omega), zero_add, map_add, map_sum]
    simp only [E, coeff_mk]
    rw [W_succ, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have : i + 1 - p = 0 := by omega
      rw [this, Nat.sub_zero]
    · cases n with
      | zero => simp
      | succ m =>
        rw [coeff_succ_X_mul, Sg, coeff_mk]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have e1 : p + j + 1 - p = j + 1 := by omega
        have e2 : m + 1 - (j + 1) = m - j := by omega
        have e3 : p + j + 1 = p + 1 + j := by omega
        rw [e1, e2, e3]

lemma R2 (p : ℕ) : Sg p = E (p + 1) + X * Sg (p + 1) := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add]
  cases n with
  | zero => simp [Sg, E]
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [Sg, E, coeff_mk]
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have e2 : m + 1 - (j + 1) = m - j := by omega
      have e3 : p + 1 + (j + 1) = p + 1 + 1 + j := by omega
      rw [e2, e3]

lemma R3 (p : ℕ) : E p = E (p + 1) + X * (X - 1) * Sg p := by
  have h1 := R1 p
  have h2 := R1 (p + 1)
  rw [Finset.sum_range_succ] at h2
  have h3 := R2 p
  linear_combination h1 - h2 + X * h3

noncomputable def Δ (p : ℕ) : ℚ⟦X⟧ := E p * Sg (p + 1) - Sg p * E (p + 1)

lemma Δ_succ (p : ℕ) : Δ p = X * Δ (p + 1) := by
  have h1 := R3 p
  have h2 := R2 p
  have h3 := R3 (p + 1)
  have h4 := R2 (p + 1)
  unfold Δ
  linear_combination Sg (p + 1) * h1 + (-E (p + 1) + X * (X - 1) * Sg (p + 1)) * h2
    + (-X * Sg (p + 1) - E (p + 1)) * h3 + E (p + 1) * h4

/-- A sequence of series with `F p = X * F (p+1)` for all `p` vanishes. -/
lemma zero_of_shift (F : ℕ → ℚ⟦X⟧) (hF : ∀ p, F p = X * F (p + 1)) (p : ℕ) : F p = 0 := by
  have key : ∀ k q, F q = X ^ k * F (q + k) := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih => intro q; rw [ih q, hF (q + k), pow_succ, ← add_assoc]; ring
  refine PowerSeries.ext fun n => ?_
  rw [key (n + 1) p, coeff_X_pow_mul']
  simp

lemma Δ_eq (p : ℕ) : Δ p = 0 := zero_of_shift Δ Δ_succ p

lemma E_ne (p : ℕ) : E p ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp [E, W_zero] at this

lemma E_zero : E 0 = 1 + X ^ 2 * Sg 0 := by
  have := R1 0
  simp at this
  linear_combination this

lemma E_one : E 1 = 1 + X * Sg 0 := by
  have h1 := R1 1
  have h2 := R2 0
  simp only [Finset.sum_range_one, zero_add] at h1 h2
  linear_combination h1 - X * h2

/-- The quadratic equation of `s = Sg 0`. -/
lemma quad : X ^ 3 * Sg 0 ^ 2 - (1 - 2 * X - X ^ 2) * Sg 0 + 1 = 0 := by
  have h := Δ_eq 0
  have h2 := R2 0
  have h0 := E_zero
  have h1 := E_one
  simp only [zero_add] at h2
  unfold Δ at h
  have k : E 0 * (Sg 0 - E 1) - X * Sg 0 * E 1 = 0 := by
    linear_combination E 0 * h2 + X * h
  linear_combination -k + (Sg 0 - E 1) * h0 - (1 + X ^ 2 * Sg 0 + X * Sg 0) * h1

lemma ratio (p : ℕ) : Sg p * E 0 = Sg 0 * E p := by
  induction p with
  | zero => ring
  | succ p ih =>
    have h := Δ_eq p
    unfold Δ at h
    refine mul_left_cancel₀ (E_ne p) ?_
    linear_combination E 0 * h + E (p + 1) * ih

lemma shift (p : ℕ) : E 0 * E (p + 1) = E 1 * E p := by
  have h := R3 p
  have hr := ratio p
  linear_combination (-(E 0)) * h - X * (X - 1) * hr + E p * E_zero - E p * E_one

lemma one_sub_X_ne : (1 - X : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma sg_closed (p : ℕ) : (1 - X) * Sg p = E 0 * E (p + 1) := by
  refine mul_left_cancel₀ (E_ne 0) ?_
  have hr := ratio p
  have hs := shift p
  have hq := quad
  linear_combination (1 - X) * hr - E 0 * hs - E p * hq - E p * (1 + X * Sg 0) * E_zero
    - E p * E 0 * E_one

/-! ## The square root (as in the proof of oeis-a273351 by @ivillar) -/

theorem hR1 : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])

theorem S_sq : S ^ 2 = R := by
  have h : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    have h12 : (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [h12, PowerSeries.binomialSeries_nat, pow_one]
  unfold S
  rw [← coe_substAlgHom hR1, ← map_pow, h, map_add, map_one, substAlgHom_X]
  ring

theorem S_const : constantCoeff S = 1 := by
  have h0 : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by simp
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have h1 := constantCoeff_subst_eq_zero (a := (R - 1 : ℚ⟦X⟧)) hc _ h0
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (R - 1) = S - 1 := by
    unfold S
    rw [← coe_substAlgHom hR1, map_sub, map_one]
  rw [h2] at h1
  have h3 : constantCoeff (S - 1) = 0 := h1
  rw [map_sub, map_one, sub_eq_zero] at h3
  exact h3

/-- The root: `2 X^3 s = 1 - 2X - X^2 - S` for `s = Sg 0`. -/
theorem root : 2 * X ^ 3 * Sg 0 = 1 - 2 * X - X ^ 2 - S := by
  have hq := quad
  have hu : (1 - 2 * X - X ^ 2 - 2 * X ^ 3 * Sg 0) ^ 2 = S ^ 2 := by
    rw [S_sq, R]
    linear_combination (4 * X ^ 3) * hq
  have h0 : (1 - 2 * X - X ^ 2 - 2 * X ^ 3 * Sg 0 - S) * (1 - 2 * X - X ^ 2 - 2 * X ^ 3 * Sg 0 + S) = 0 := by
    linear_combination hu
  rcases mul_eq_zero.1 h0 with h | h
  · linear_combination -h
  · exfalso
    have := congrArg constantCoeff h
    simp [S_const] at this

/-! ## The first columns -/

/-- Sum over `j` of `(j + 1) x^j E (p + 1 + j)`. -/
noncomputable def T (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), ((j : ℚ) + 1) * W (p + 1 + j) (n - j)

lemma R4 (p : ℕ) : T p = Sg p + X * T (p + 1) := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add]
  cases n with
  | zero => simp [Sg, T]
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [Sg, T, coeff_mk]
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => W (p + 1 + j) (m + 1 - j))]
    rw [add_right_comm _ (W (p + 1 + 0) (m + 1 - 0)) _, ← Finset.sum_add_distrib]
    simp only [Nat.cast_zero, zero_add, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have e2 : m + 1 - (j + 1) = m - j := by omega
    have e3 : p + 1 + (j + 1) = p + 1 + 1 + j := by omega
    rw [e2, e3]
    push_cast
    ring

lemma sg_shift (p : ℕ) : E 1 * Sg p = E 0 * Sg (p + 1) := by
  refine mul_left_cancel₀ one_sub_X_ne ?_
  have h1 := sg_closed p
  have h2 := sg_closed (p + 1)
  have h3 := shift (p + 1)
  linear_combination E 1 * h1 - E 0 * h2 - E 0 * h3

lemma Z_succ (p : ℕ) : (1 - X) * T p - E 0 * Sg p = X * ((1 - X) * T (p + 1) - E 0 * Sg (p + 1)) := by
  have h1 := R4 p
  have h2 := sg_shift p
  have h3 := E_zero
  have h4 := E_one
  linear_combination (1 - X) * h1 - X * h2 + (-(Sg p)) * h3 + X * Sg p * h4

lemma T_closed (p : ℕ) : (1 - X) * T p = E 0 * Sg p := by
  have hz : (1 - X) * T p - E 0 * Sg p = 0 :=
    zero_of_shift (fun p => (1 - X) * T p - E 0 * Sg p) Z_succ p
  linear_combination hz

lemma two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  norm_num at this

lemma T_series : (2 - 2 * X) * (X ^ 4 * T 0) =
    1 - 3 * X + X ^ 3 + X ^ 4 + (-1 + X + X ^ 2) * S := by
  have h1 := T_closed 0
  have h2 := E_zero
  have h3 := root
  have h4 := S_sq
  rw [R] at h4
  refine mul_left_cancel₀ two_ne ?_
  linear_combination 4 * X ^ 4 * h1 + 4 * X ^ 4 * Sg 0 * h2
    + (2 * X + 2 * X ^ 3 * Sg 0 + (1 - 2 * X - X ^ 2 - S)) * h3 + h4

/-! ## The count -/

theorem a_eq (n : ℕ) : (a n : ℚ) = ∑ l ∈ L 0 n, (firstColumn l : ℚ) := by
  have hset : {l : List ℕ | IsBargraph l ∧ semiperimeter l = n}
      = ↑((L 0 n).filter (fun l => l ≠ [])) := by
    ext l
    simp only [Finset.coe_filter, mem_L, IsBargraph, semiperimeter, upSteps]
    show _ ∧ _ ↔ _ ∧ _
    tauto
  rw [a, hset, finsum_mem_coe_finset, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = []
  · subst hl; simp [firstColumn]
  · simp [hl]

theorem a_succ_succ (m : ℕ) : (a (m + 2) : ℚ) = coeff m (T 0) := by
  rw [a_eq, sum_L_succ, T, coeff_mk]
  refine Finset.sum_congr (by simp) fun i hi => ?_
  have e : m + 1 - (i + 1 - 0) = m - i := by omega
  have e' : 0 + 1 + i = i + 1 := by omega
  rw [e, e', W]
  simp only [firstColumn, List.headI_cons, Finset.sum_const, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem a_zero : (a 0 : ℚ) = 0 := by
  rw [a_eq, L_zero]; simp [firstColumn]

theorem a_one : (a 1 : ℚ) = 0 := by
  rw [a_eq, sum_L_succ]; simp

theorem G_eq : G = X ^ 4 * T 0 := by
  have h2 : constantCoeff (2 - 2 * X : ℚ⟦X⟧) ≠ 0 := by
    rw [map_sub, map_mul, constantCoeff_X, map_ofNat]; norm_num
  rw [G, eq_comm, PowerSeries.eq_mul_inv_iff_mul_eq h2, mul_comm]
  exact T_series

theorem a_G (n : ℕ) : (a n : ℚ) = coeff (n + 2) G := by
  rw [G_eq]
  rcases n with _ | _ | m
  · rw [a_zero, coeff_X_pow_mul']; simp
  · rw [a_one, coeff_X_pow_mul']; simp
  · rw [a_succ_succ, coeff_X_pow_mul', if_pos (by omega)]
    congr 1

/-! ## The recurrence (the argument of the former proof, PR 33877 and its shortening) -/

theorem rec_of (b : ℕ → ℚ) (hb : ∀ n, b n = coeff (n + 2) G) : ∀ n : ℕ, 8 ≤ n →
      ((n : ℚ) + 2) * b n + (-5 * (n : ℚ) - 3) * b (n - 1)
        + (5 * (n : ℚ) - 2) * b (n - 2)
        + (2 * (n : ℚ) - 9) * b (n - 3) + (-(n : ℚ) + 3) * b (n - 4)
        + (-(n : ℚ) + 4) * b (n - 5) + (-(n : ℚ) + 7) * b (n - 6) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS : S ^ 2 = 1 - 4 * X + 2 * X ^ 2 + X ^ 4 := by rw [S_sq, R]
  simp only [hb]
  have hG : G * (2 - 2 * X) = 1 - 3 * X + X ^ 3 + X ^ 4 + (-1 + X + X ^ 2) * S := by
    rw [G_eq, mul_comm]; exact T_series
  generalize G = G' at hG ⊢
  have o {T V : ℚ⟦X⟧} (q : T = V * S) :
      2 * S ^ 2 * V * d⁄dX ℚ T = (2 * S ^ 2 * d⁄dX ℚ V + V * d⁄dX ℚ (S ^ 2)) * T := by
    rw [q]; simp; ring
  have hL := o (sub_eq_iff_eq_add'.mpr hG)
  simp [hS, ← map_ofNat C] at hL
  simp only [map_ofNat] at hL
  have key : (4*X - 20*X^2 + 20*X^3 + 8*X^4 - 4*X^5 - 4*X^6 - 4*X^7) * d⁄dX ℚ G'
      + (8*X - 8*X^2 - 28*X^3 + 4*X^4 + 4*X^5 + 12*X^6) * G' = 16*X^4 - 12*X^5 + 12*X^6 :=
    mul_left_cancel₀ (fun h => by simpa [← map_ofNat C] using congrArg constantCoeff h :
      (1 - X : ℚ⟦X⟧) ≠ 0) (by linear_combination -X * hL)
  have h := congrArg (coeff (m + 10)) key
  simp [← map_ofNat C, add_mul, sub_mul, mul_assoc, coeff_C_mul, coeff_derivative,
    coeff_X_pow_mul', add_assoc] at h ⊢
  linear_combination h / 4

end OMA.P_oeis_a273343_c2

open OMA.P_oeis_a273343_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273343_c2.main :=
  ⟨a_G, rec_of (fun i => (OMA.S_oeis_a273343_c2.a i : ℚ)) a_G⟩
