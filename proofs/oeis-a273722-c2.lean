import OMAStatements.S_oeis_a273722_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A273722 (valleys of width 1 in bargraphs).

Plan. For height lists drawn after a column of height p let E p be the g.f. (x marks width plus
up steps) and Sg p = Sum_(j >= 0) x^j E (p+1+j). Removing the first column gives
E p = 1 + x (E 1 + ... + E p + x Sg p) and Sg p = E (p+1) + x Sg (p+1); the 2 x 2 step has
determinant x, so the determinants of neighbours vanish, E 0 E (p+1) = E 1 E p and
E 1 Sg p = E 0 Sg (p+1). For the valleys let V p (VT p) be the g.f. of the valley counts of lists
after a column of height p not entered (entered) by a descent, and SV p = Sum_j x^j V (p+j). The
first column gives VT p = V p + x^2 Sg p, V (k+1) = x (VT 1 + ... + VT k + SV (k+1)),
V 0 = x^2 SV 1 and SV p = V p + x SV (p+1); hence Y k = SV (k+1) satisfies
Y k = (1 + x^2) Y (k+1) - x Y (k+2) - x^3 Sg (k+1) and (1 - x) Y 0 = x Y 1, and Sg k satisfies
the same recurrence without the last term. An explicit candidate D1 D2 Y k = Pv (k, Sg k)
satisfies both; the difference eps has vanishing Wronskian with Sg (it is divisible by every power
of x), so eps k / Sg k is constant, and the initial condition makes it 0. With the root
2x^3 Sg 0 = 1 - 2x - x^2 - Q this gives the g.f. The recurrence then follows by the lemmas of the
former proof by @Genbox (PR 33369); the square-root lemmas are those of the proof of oeis-a273351
by @ivillar.
-/

namespace OMA.P_oeis_a273722_c2

open PowerSeries OMA.S_oeis_a273722_c2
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

lemma sg_shift (p : ℕ) : E 1 * Sg p = E 0 * Sg (p + 1) := by
  refine mul_left_cancel₀ one_sub_X_ne ?_
  have h1 := sg_closed p
  have h2 := sg_closed (p + 1)
  have h3 := shift (p + 1)
  linear_combination E 1 * h1 - E 0 * h2 - E 0 * h3


/-! ## The valleys of width 1 -/

/-- The valley sums over `L p n`, with flag `b`. -/
noncomputable def vv (p : ℕ) (b : Bool) (n : ℕ) : ℚ := ∑ t ∈ L p n, (valleys p b t : ℚ)

noncomputable def V (p : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (vv p false)
noncomputable def VT (p : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (vv p true)
noncomputable def SV (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), vv (p + j) false (n - j)

lemma vv_zero (p : ℕ) (b : Bool) : vv p b 0 = 0 := by simp [vv, L_zero, valleys]

lemma vv_succ (p : ℕ) (b : Bool) (n : ℕ) : vv p b (n + 1) =
    ∑ i ∈ Finset.range (p + n), (if b = true ∧ p < i + 1 then W (i + 1) (n - (i + 1 - p)) else 0)
      + ∑ i ∈ Finset.range (p + n), vv (i + 1) (decide (i + 1 < p)) (n - (i + 1 - p)) := by
  rw [vv, sum_L_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vv, W]
  simp only [valleys, Nat.cast_add, Finset.sum_add_distrib]
  congr 1
  split_ifs <;> simp

lemma VT_eq (p : ℕ) : VT p = V p + X * (X * Sg p) := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add]
  cases n with
  | zero => simp [VT, V, vv_zero]
  | succ n =>
    simp only [VT, V, coeff_mk]
    rw [vv_succ, vv_succ, coeff_succ_X_mul]
    simp only [Bool.false_eq_true, false_and, if_false, Finset.sum_const_zero, zero_add, true_and]
    rw [add_comm]
    congr 1
    rw [Finset.sum_range_add]
    rw [Finset.sum_eq_zero (fun i hi => by rw [Finset.mem_range] at hi; rw [if_neg (by omega)]),
      zero_add]
    cases n with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul, Sg, coeff_mk]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_pos (by omega)]
      have e1 : p + j + 1 - p = j + 1 := by omega
      have e2 : m + 1 - (j + 1) = m - j := by omega
      have e3 : p + j + 1 = p + 1 + j := by omega
      rw [e1, e2, e3]

lemma V_succ (k : ℕ) : V (k + 1) = X * (∑ i ∈ Finset.range k, VT (i + 1) + SV (k + 1)) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [V, vv_zero]
  | succ n =>
    rw [coeff_succ_X_mul, map_add, map_sum]
    simp only [V, VT, SV, coeff_mk]
    rw [vv_succ]
    simp only [Bool.false_eq_true, false_and, if_false, Finset.sum_const_zero, zero_add]
    rw [show k + 1 + n = k + (n + 1) by omega, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have e1 : i + 1 - (k + 1) = 0 := by omega
      have e2 : decide (i + 1 < k + 1) = true := by simp; omega
      rw [e1, e2, Nat.sub_zero]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have e1 : k + j + 1 - (k + 1) = j := by omega
      have e2 : decide (k + j + 1 < k + 1) = false := by simp
      have e3 : k + j + 1 = k + 1 + j := by omega
      rw [e1, e2, e3]

lemma V_zero : V 0 = X * (X * SV 1) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [V, vv_zero]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [V, coeff_mk]
    rw [vv_succ]
    simp only [Bool.false_eq_true, false_and, if_false, Finset.sum_const_zero, zero_add,
      Nat.not_lt_zero, decide_false, Nat.sub_zero]
    cases n with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul, SV, coeff_mk]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have e1 : m + 1 - (j + 1) = m - j := by omega
      rw [e1, add_comm 1 j]

lemma SV_rec (p : ℕ) : SV p = V p + X * SV (p + 1) := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add]
  cases n with
  | zero => simp [SV, V]
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [SV, V, coeff_mk]
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have e2 : m + 1 - (j + 1) = m - j := by omega
    have e3 : p + (j + 1) = p + 1 + j := by omega
    rw [e2, e3]

lemma Y_rec (k : ℕ) : SV (k + 1) = (1 + X ^ 2) * SV (k + 2) - X * SV (k + 3) - X ^ 3 * Sg (k + 1) := by
  have h1 := V_succ k
  have h2 := V_succ (k + 1)
  rw [Finset.sum_range_succ] at h2
  have h3 := VT_eq (k + 1)
  have h4 := SV_rec (k + 1)
  have h5 := SV_rec (k + 2)
  linear_combination h1 - h2 - X * h3 + (1 + X) * h4 - h5

lemma Y_init : (1 - X) * SV 1 = X * SV 2 := by
  have h1 := V_succ 0
  have h4 := SV_rec 1
  simp only [Finset.range_zero, Finset.sum_empty, zero_add] at h1
  linear_combination h4 + h1

lemma Sg_rec (k : ℕ) : Sg k = (1 + X ^ 2) * Sg (k + 1) - X * Sg (k + 2) := by
  have h1 := R2 k
  have h2 := R2 (k + 1)
  have h3 := R3 (k + 1)
  linear_combination h1 - h2 + h3

lemma Sg_ne (k : ℕ) : Sg k ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp [Sg, W_zero] at this

/-- The closed form: `D1 D2 SV (k+1) = Pv (k) (Sg k)`. -/
noncomputable def D1 (s : ℚ⟦X⟧) : ℚ⟦X⟧ := (1 + X ^ 2 * s) * (1 + X ^ 2) - 2 * X * (1 + X * s)
noncomputable def D2 (s : ℚ⟦X⟧) : ℚ⟦X⟧ := (1 + X ^ 2 * s) * (1 - X) - X * (1 + X * s)
noncomputable def Pv (s κ σ : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  X ^ 3 * (1 + X ^ 2 * s) * ((2 * X * (1 + X * s) - (1 - X) * (1 + X ^ 2 * s)) + (κ + 1) * D2 s) * σ

lemma I1 (κ : ℚ⟦X⟧) (k : ℕ) : Pv (Sg 0) κ (Sg k) - (1 + X ^ 2) * Pv (Sg 0) (κ + 1) (Sg (k + 1))
    + X * Pv (Sg 0) (κ + 2) (Sg (k + 2)) + D1 (Sg 0) * D2 (Sg 0) * X ^ 3 * Sg (k + 1) = 0 := by
  refine mul_left_cancel₀ (pow_ne_zero 2 (E_ne 0)) ?_
  have hs0 := sg_shift k
  have hs1 := sg_shift (k + 1)
  have hq := quad
  rw [E_zero, E_one] at hs0 hs1
  rw [E_zero, mul_zero]
  set s := Sg 0
  set g0 := Sg k
  set g1 := Sg (k + 1)
  set g2 := Sg (k + 2)
  unfold Pv D1 D2
  linear_combination (-(κ*s^3*X^12 + 4*κ*s^2*X^10 - 2*κ*s^2*X^9 + κ*s^2*X^8 + 5*κ*s*X^8 - 5*κ*s*X^7 + 4*κ*s*X^6 - κ*s*X^5 + 2*κ*X^6 - 3*κ*X^5 + 3*κ*X^4 - κ*X^3 - s^3*X^11 - s^2*X^10 - 2*s^2*X^9 + s^2*X^8 - s^2*X^7 - 2*s*X^8 - s*X^5 - X^6 + X^5 - X^4)) * hs0 - (-κ*s^3*X^11 - 4*κ*s^2*X^9 + κ*s^2*X^8 - 5*κ*s*X^7 + 2*κ*s*X^6 - 2*κ*X^5 + κ*X^4 - 2*s^3*X^11 + s^3*X^10 - 7*s^2*X^9 + 4*s^2*X^8 - 8*s*X^7 + 5*s*X^6 - 3*X^5 + 2*X^4) * hs1 + (g0*κ*s^2*X^10 - g0*κ*s^2*X^9 + 3*g0*κ*s*X^8 - 4*g0*κ*s*X^7 + g0*κ*s*X^6 + 2*g0*κ*X^6 - 3*g0*κ*X^5 + g0*κ*X^4 - g0*s^2*X^9 + g0*s^2*X^8 - g0*s*X^8 + g0*s*X^6 - g0*X^6 + g0*X^5) * hq

lemma I2 : (1 - X) * Pv (Sg 0) 0 (Sg 0) - X * Pv (Sg 0) 1 (Sg 1) = 0 := by
  refine mul_left_cancel₀ (pow_ne_zero 2 (E_ne 0)) ?_
  have hs0 := sg_shift 0
  rw [E_zero, E_one] at hs0
  rw [E_zero, mul_zero]
  set s := Sg 0
  set g1 := Sg 1
  unfold Pv D2
  linear_combination (-(s^3*X^11 - s^3*X^10 + 3*s^2*X^9 - 3*s^2*X^8 + 3*s*X^7 - 3*s*X^6 + X^5 - X^4)) * hs0

noncomputable def ε (k : ℕ) : ℚ⟦X⟧ := D1 (Sg 0) * D2 (Sg 0) * SV (k + 1) - Pv (Sg 0) (C (k : ℚ)) (Sg k)

lemma ε_rec (k : ℕ) : ε k = (1 + X ^ 2) * ε (k + 1) - X * ε (k + 2) := by
  have hY := Y_rec k
  have hI := I1 (C (k : ℚ)) k
  unfold ε
  have e1 : C (((k + 1 : ℕ) : ℚ)) = C (k : ℚ) + 1 := by push_cast; rw [map_add, map_one]
  have e2 : C (((k + 2 : ℕ) : ℚ)) = C (k : ℚ) + 2 := by
    push_cast; rw [map_add, map_ofNat]
  rw [e1, e2]
  linear_combination D1 (Sg 0) * D2 (Sg 0) * hY - hI

lemma wr (k : ℕ) : ε k * Sg (k + 1) - ε (k + 1) * Sg k
    = X * (ε (k + 1) * Sg (k + 1 + 1) - ε (k + 1 + 1) * Sg (k + 1)) := by
  have h1 := ε_rec k
  have h2 := Sg_rec k
  linear_combination Sg (k + 1) * h1 - ε (k + 1) * h2

lemma ε_ratio (k : ℕ) : ε k * Sg 0 = ε 0 * Sg k := by
  induction k with
  | zero => ring
  | succ k ih =>
    have h := zero_of_shift (fun k => ε k * Sg (k + 1) - ε (k + 1) * Sg k) wr k
    refine mul_left_cancel₀ (Sg_ne k) ?_
    linear_combination (-(Sg 0)) * h + Sg (k + 1) * ih

lemma ε_zero : ε 0 = 0 := by
  have hinit : (1 - X) * ε 0 = X * ε 1 := by
    have hY := Y_init
    have hI := I2
    unfold ε
    simp only [Nat.cast_zero, map_zero, Nat.cast_one, map_one, zero_add]
    linear_combination D1 (Sg 0) * D2 (Sg 0) * hY - hI
  have hr := ε_ratio 1
  have hne : (1 - X) * Sg 0 - X * Sg 1 ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    simp [Sg, W_zero] at this
  have h0 : ε 0 * ((1 - X) * Sg 0 - X * Sg 1) = 0 := by
    linear_combination Sg 0 * hinit + X * hr
  rcases mul_eq_zero.1 h0 with h | h
  · exact h
  · exact absurd h hne

/-! ## The count -/

theorem a_eq (n : ℕ) : (a n : ℚ) = coeff n (V 0) := by
  have hset : {l : List ℕ | IsBargraph l ∧ semiperimeter l = n}
      = ↑((L 0 n).filter (fun l => l ≠ [])) := by
    ext l
    simp only [Finset.coe_filter, mem_L, IsBargraph, semiperimeter, upSteps]
    show _ ∧ _ ↔ _ ∧ _
    tauto
  rw [a, hset, finsum_mem_coe_finset, Finset.sum_filter, V, coeff_mk, vv]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = []
  · subst hl; simp [valleys]
  · simp [hl]

lemma ne_of_cc {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : f ≠ 0 := fun h0 => h (by rw [h0, map_zero])

theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (2 * X * S)
    = 1 - 5 * X + 6 * X ^ 2 - X ^ 3 + X ^ 4 - (1 - 3 * X + X ^ 2) * S := by
  have hmk : PowerSeries.mk (fun n => (a n : ℚ)) = V 0 := PowerSeries.ext fun n => by rw [coeff_mk, a_eq]
  rw [hmk, V_zero]
  have hne : D1 (Sg 0) * D2 (Sg 0) ≠ 0 := by
    unfold D1 D2
    exact mul_ne_zero (ne_of_cc (by simp)) (ne_of_cc (by simp))
  refine mul_left_cancel₀ hne ?_
  have hm : D1 (Sg 0) * D2 (Sg 0) * SV 1 = Pv (Sg 0) 0 (Sg 0) := by
    have h := ε_zero
    unfold ε at h
    simp only [Nat.cast_zero, map_zero] at h
    linear_combination h
  have hr := root
  have hq := quad
  set s := Sg 0
  unfold Pv D1 D2 at hm
  unfold D1 D2
  linear_combination 2 * X ^ 3 * S * hm
    + (2 * X ^ 3 * (X ^ 3 * (1 + X ^ 2 * s) * ((2 * X * (1 + X * s) - (1 - X) * (1 + X ^ 2 * s))
      + (0 + 1) * ((1 + X ^ 2 * s) * (1 - X) - X * (1 + X * s))) * s)
      + ((1 + X ^ 2 * s) * (1 + X ^ 2) - 2 * X * (1 + X * s))
        * ((1 + X ^ 2 * s) * (1 - X) - X * (1 + X * s)) * (1 - 3 * X + X ^ 2)) * hr
    + (-4*s^2*X^10 - 6*s*X^8 - 2*s*X^7 + 6*s*X^6 - 2*s*X^5 + 4*X^7 - 14*X^6 + 18*X^5 - 10*X^4 + 2*X^3) * hq

/-! ## The recurrence (the lemmas of the former proof by @Genbox, PR 33369) -/

lemma ode2 (T : ℚ⟦X⟧) (hT : T ^ 2 = 1 - 4 * X + 2 * X ^ 2 + X ^ 4) (h0 : coeff 0 T = 1) :
    (1 - 4 * X + 2 * X ^ 2 + X ^ 4) * d⁄dX ℚ T⁻¹ + (-2 + 2 * X + 2 * X ^ 3) * T⁻¹ = 0 := by
  have hTU : T * T⁻¹ = 1 := PowerSeries.mul_inv_cancel T (by
    rw [← coeff_zero_eq_constantCoeff_apply, h0]; norm_num)
  have hd : (2 : ℚ⟦X⟧) * (T * d⁄dX ℚ T) = 2 * (-2 + 2 * X + 2 * X ^ 3) := by
    have c4 : d⁄dX ℚ (4 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat (C (R := ℚ)) 4]; simp
    have c2 : d⁄dX ℚ (2 : ℚ⟦X⟧) = 0 := by rw [← map_ofNat (C (R := ℚ)) 2]; simp
    have := congrArg (d⁄dX ℚ) hT
    simp [Derivation.leibniz_pow, c4, c2] at this
    linear_combination this
  have h2 : T * d⁄dX ℚ T = -2 + 2 * X + 2 * X ^ 3 := mul_left_cancel₀ (by intro h; have := congrArg (constantCoeff (R := ℚ)) h; rw [map_ofNat] at this; norm_num at this : (2 : ℚ⟦X⟧) ≠ 0) hd
  rw [derivative_inv', ← hT, ← h2]
  linear_combination (-(T * d⁄dX ℚ T * T⁻¹)) * hTU


lemma ode3 (T : ℚ⟦X⟧) (hT : T ^ 2 = 1 - 4 * X + 2 * X ^ 2 + X ^ 4) (h0 : coeff 0 T = 1) :
    d⁄dX ℚ T⁻¹ - C (4 : ℚ) * (X * d⁄dX ℚ T⁻¹) + C (2 : ℚ) * (X * (X * d⁄dX ℚ T⁻¹)) + X * (X * (X * (X * d⁄dX ℚ T⁻¹)))
      + (C (-2 : ℚ) * T⁻¹ + C (2 : ℚ) * (X * T⁻¹) + C (2 : ℚ) * (X * (X * (X * T⁻¹)))) = 0 := by
  have := ode2 T hT h0
  have c4 : (C (4 : ℚ) : ℚ⟦X⟧) = 4 := map_ofNat C 4
  have c2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat C 2
  have c2' : (C (-2 : ℚ) : ℚ⟦X⟧) = -2 := by rw [map_neg, c2]
  rw [c4, c2, c2']
  linear_combination this

lemma Rw (T : ℚ⟦X⟧) (hT : T ^ 2 = 1 - 4 * X + 2 * X ^ 2 + X ^ 4) (h0 : coeff 0 T = 1) (j : ℕ) :
    ((j : ℚ) + 3) * coeff (j + 4) (X * T⁻¹) - (4 * (j : ℚ) + 10) * coeff (j + 3) (X * T⁻¹)
      + 2 * ((j : ℚ) + 2) * coeff (j + 2) (X * T⁻¹) + ((j : ℚ) + 1) * coeff j (X * T⁻¹) = 0 := by
  have h := ode3 T hT h0
  generalize T⁻¹ = U at h ⊢
  rcases j with _ | _ | j
  · have := congrArg (coeff 2) h
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, coeff_derivative, map_zero] at this ⊢
    norm_num at this ⊢
    linarith
  · have := congrArg (coeff 3) h
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, coeff_derivative, map_zero] at this ⊢
    norm_num at this ⊢
    linarith
  · have := congrArg (coeff (j + 4)) h
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, coeff_derivative, map_zero] at this ⊢
    push_cast at this ⊢
    linarith

lemma Gw (T G : ℚ⟦X⟧) (hT : T ^ 2 = 1 - 4 * X + 2 * X ^ 2 + X ^ 4) (h0 : coeff 0 T = 1)
    (hG : G * (2 * X * T) = 1 - 5 * X + 6 * X ^ 2 - X ^ 3 + X ^ 4 - (1 - 3 * X + X ^ 2) * T) (j : ℕ) :
    2 * coeff (j + 2) G = coeff (j + 4) (X * T⁻¹) - 5 * coeff (j + 3) (X * T⁻¹)
      + 6 * coeff (j + 2) (X * T⁻¹) - coeff (j + 1) (X * T⁻¹) + coeff j (X * T⁻¹) := by
  have hTU : T * T⁻¹ = 1 := PowerSeries.mul_inv_cancel T (by
    rw [← coeff_zero_eq_constantCoeff_apply, h0]; norm_num)
  have e : 2 * (X * G) = (1 - 5 * X + 6 * X ^ 2 - X ^ 3 + X ^ 4) * T⁻¹ - (1 - 3 * X + X ^ 2) := by
    linear_combination T⁻¹ * hG - (2 * X * G + (1 - 3 * X + X ^ 2)) * hTU
  have e2 : C (2 : ℚ) * (X * G) = T⁻¹ - C (5 : ℚ) * (X * T⁻¹) + C (6 : ℚ) * (X * (X * T⁻¹)) - X * (X * (X * T⁻¹))
      + X * (X * (X * (X * T⁻¹))) - (1 - C (3 : ℚ) * X + X * X) := by
    have c : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat C 2
    have c5 : (C (5 : ℚ) : ℚ⟦X⟧) = 5 := map_ofNat C 5
    have c6 : (C (6 : ℚ) : ℚ⟦X⟧) = 6 := map_ofNat C 6
    have c3 : (C (3 : ℚ) : ℚ⟦X⟧) = 3 := map_ofNat C 3
    rw [c, c5, c6, c3]
    linear_combination e
  generalize T⁻¹ = U at e2 ⊢
  rcases j with _ | j
  · have := congrArg (coeff 3) e2
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, map_zero, coeff_one, coeff_X] at this ⊢
    norm_num at this ⊢
    linarith
  · have := congrArg (coeff (j + 4)) e2
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, map_zero, coeff_one, coeff_X] at this ⊢
    have h1 : j + 4 ≠ 1 := by omega
    have h2 : j + 3 ≠ 1 := by omega
    simp [h1, h2] at this
    rw [show j + 1 + 2 = j + 3 from rfl]
    linarith

theorem rec_of : ∀ T G : ℚ⟦X⟧, T ^ 2 = 1 - 4 * X + 2 * X ^ 2 + X ^ 4 →
    coeff 0 T = 1 →
    G * (2 * X * T) = 1 - 5 * X + 6 * X ^ 2 - X ^ 3 + X ^ 4 - (1 - 3 * X + X ^ 2) * T →
    ∀ n : ℕ, 6 ≤ n →
      (378 + 123 * (n : ℚ) - 199 * (n : ℚ) ^ 2 + 52 * (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 4) * coeff n G + (1134 - 1926 * (n : ℚ) + 1020 * (n : ℚ) ^ 2 - 216 * (n : ℚ) ^ 3 + 16 * (n : ℚ) ^ 4) * coeff (n - 1) G +
        (-1094 + 1302 * (n : ℚ) - 578 * (n : ℚ) ^ 2 + 112 * (n : ℚ) ^ 3 - 8 * (n : ℚ) ^ 4) * coeff (n - 2) G + (80 - 52 * (n : ℚ) + 8 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (-700 + 795 * (n : ℚ) - 331 * (n : ℚ) ^ 2 + 60 * (n : ℚ) ^ 3 - 4 * (n : ℚ) ^ 4) * coeff (n - 4) G = 0 := by
  intro T G hT h0 hG n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have G0 := Gw T G hT h0 hG (k + 4)
  have G1 := Gw T G hT h0 hG (k + 3)
  have G2 := Gw T G hT h0 hG (k + 2)
  have G3 := Gw T G hT h0 hG (k + 1)
  have G4 := Gw T G hT h0 hG k
  have R0 := Rw T hT h0 (k + 4)
  have R1 := Rw T hT h0 (k + 3)
  have R2 := Rw T hT h0 (k + 2)
  have R3 := Rw T hT h0 (k + 1)
  have R4 := Rw T hT h0 k
  simp only [Nat.add_assoc, Nat.reduceAdd] at G0 G1 G2 G3 G4 R0 R1 R2 R3 R4
  rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega, show k + 6 - 3 = k + 3 by omega,
    show k + 6 - 4 = k + 2 by omega]
  push_cast at G0 G1 G2 G3 G4 R0 R1 R2 R3 R4 ⊢
  linear_combination (-2*(k:ℚ)^4 - 22*(k:ℚ)^3 - 127*(k:ℚ)^2/2 - 105*(k:ℚ)/2 : ℚ) * G0 + (8*(k:ℚ)^4 + 84*(k:ℚ)^3 + 294*(k:ℚ)^2 + 405*(k:ℚ) + 189 : ℚ) * G1 + (-4*(k:ℚ)^4 - 40*(k:ℚ)^3 - 145*(k:ℚ)^2 - 225*(k:ℚ) - 133 : ℚ) * G2 + (4*(k:ℚ)^2 + 22*(k:ℚ) + 28 : ℚ) * G3 + (-2*(k:ℚ)^4 - 18*(k:ℚ)^3 - 115*(k:ℚ)^2/2 - 153*(k:ℚ)/2 - 35 : ℚ) * G4 + (-2*(k:ℚ)^3 - 8*(k:ℚ)^2 - 15*(k:ℚ)/2 : ℚ) * R0 + (10*(k:ℚ)^3 + 50*(k:ℚ)^2 + 147*(k:ℚ)/2 + 63/2 : ℚ) * R1 + (-12*(k:ℚ)^3 - 72*(k:ℚ)^2 - 131*(k:ℚ) - 77 : ℚ) * R2 + (2*(k:ℚ)^3 + 14*(k:ℚ)^2 + 67*(k:ℚ)/2 + 63/2 : ℚ) * R3 + (-2*(k:ℚ)^3 - 16*(k:ℚ)^2 - 83*(k:ℚ)/2 - 35 : ℚ) * R4

end OMA.P_oeis_a273722_c2

open OMA.P_oeis_a273722_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273722_c2.main := by
  refine ⟨gf, fun n hn => ?_⟩
  have h0 : PowerSeries.coeff 0 OMA.S_oeis_a273722_c2.S = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact S_const
  have h := rec_of OMA.S_oeis_a273722_c2.S _ (by rw [S_sq]; rfl) h0 gf n hn
  simpa only [PowerSeries.coeff_mk] using h
