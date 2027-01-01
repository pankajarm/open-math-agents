import OMAStatements.S_oeis_a276068_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A276068 (first descents of bargraphs).

Plan. For height lists drawn after a column of height p let E p be the g.f. (x marks width plus
up steps) and Sg p = Sum_(j >= 0) x^j E (p+1+j). Removing the first column gives
E p = 1 + x (E 1 + ... + E p + x Sg p) and Sg p = E (p+1) + x Sg (p+1); the 2 x 2 step has
determinant x, so the determinants of neighbours vanish, Sg p / E p is constant and
E 0 E (p+1) = E 1 E p. For the first descents let D p be the g.f. of the first-descent sums of
lists after a column of height p and SD p = Sum_j x^j D (p+j). The first column gives
D (k+1) = (k+1) + x (F k + SD (k+1)) with F k = Sum_(h = 1..k) (k+1-h) E h, D 0 = x^2 SD 1, and
SD p = D p + x SD (p+1). The sums F k have a closed form (times (E 0 - E 1)^2), and
M SD (k+1) = Phi (k+1, E (k+1)) for an explicit polynomial Phi and M: the difference Z k
satisfies (1 - x) Z k = x Z (k+1), so it vanishes. At k = 0 this gives (1 - 2x) SD 1 = (1 - x) s,
s = Sg 0, and with the root 2x^3 s = 1 - 2x - x^2 - Q the g.f. The recurrence then follows as in
the former proof (@SSmurf, PR 41964, shortened by @jacksundaynature, PR 131821); the square-root
lemmas are those of the proof of oeis-a273351 by @ivillar.
-/

namespace OMA.P_oeis_a276068_c2

open PowerSeries OMA.S_oeis_a276068_c2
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

/-! ## The first descents -/

/-- The first-descent sum over `L p n`. -/
noncomputable def dd (p n : ℕ) : ℚ := ∑ t ∈ L p n, (firstDescent p t : ℚ)

noncomputable def D (p : ℕ) : ℚ⟦X⟧ := PowerSeries.mk (dd p)
noncomputable def SD (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), dd (p + j) (n - j)

/-- The lower columns: Sum over heights h = 1..k of (k + 1 - h) E h. -/
noncomputable def F (k : ℕ) : ℚ⟦X⟧ := ∑ i ∈ Finset.range k, C ((k : ℚ) - i) * E (i + 1)
noncomputable def Gs (k : ℕ) : ℚ⟦X⟧ := ∑ i ∈ Finset.range k, E (i + 1)

lemma dd_zero (p : ℕ) : dd p 0 = p := by simp [dd, L_zero, firstDescent]

lemma dd_succ_succ (k n : ℕ) : dd (k + 1) (n + 1) =
    ∑ i ∈ Finset.range k, ((k : ℚ) - i) * W (i + 1) n
      + ∑ j ∈ Finset.range (n + 1), dd (k + 1 + j) (n - j) := by
  rw [dd, sum_L_succ, show k + 1 + n = k + (n + 1) by omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e1 : i + 1 - (k + 1) = 0 := by omega
    rw [e1, Nat.sub_zero, W, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hlt : ¬ (k + 1 ≤ i + 1) := by omega
    simp only [firstDescent, if_neg hlt, mul_one]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have e1 : k + j + 1 - (k + 1) = j := by omega
    have e2 : k + j + 1 = k + 1 + j := by omega
    rw [e1, e2, dd]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hle : k + 1 ≤ k + 1 + j := by omega
    simp only [firstDescent, if_pos hle]

lemma dd_zero_succ (n : ℕ) : dd 0 (n + 1) = ∑ i ∈ Finset.range n, dd (i + 1) (n - (i + 1)) := by
  rw [dd, sum_L_succ, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.sub_zero, dd]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [firstDescent, if_pos (Nat.zero_le _)]

lemma D_succ (k : ℕ) : D (k + 1) = C ((k : ℚ) + 1) + X * (F k + SD (k + 1)) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [D, dd_zero]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_C, if_neg (by omega), zero_add, map_add]
    simp only [D, SD, F, coeff_mk, map_sum, coeff_C_mul, E]
    rw [dd_succ_succ]

lemma D_zero : D 0 = X * (X * SD 1) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero => simp [D, dd_zero]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [D, coeff_mk]
    rw [dd_zero_succ]
    cases n with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul, SD, coeff_mk]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have e1 : m + 1 - (j + 1) = m - j := by omega
      rw [e1, add_comm 1 j]

lemma SD_rec (p : ℕ) : SD p = D p + X * SD (p + 1) := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add]
  cases n with
  | zero => simp [SD, D]
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [SD, D, coeff_mk]
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have e2 : m + 1 - (j + 1) = m - j := by omega
    have e3 : p + (j + 1) = p + 1 + j := by omega
    rw [e2, e3]

lemma Gs_succ (k : ℕ) : Gs (k + 1) = Gs k + E (k + 1) := by
  rw [Gs, Gs, Finset.sum_range_succ]

lemma F_succ (k : ℕ) : F (k + 1) = F k + Gs (k + 1) := by
  rw [F, F, Gs, Finset.sum_range_succ, Finset.sum_range_succ]
  have h1 : ((((k + 1 : ℕ) : ℚ) - (k : ℚ))) = 1 := by push_cast; ring
  rw [h1, map_one, one_mul, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (((k + 1 : ℕ) : ℚ) - (i : ℚ)) = ((k : ℚ) - i) + 1 by push_cast; ring, map_add, map_one]
  ring

lemma Gs_closed (k : ℕ) : (X ^ 2 * Sg 0 - X * Sg 0) * Gs k = (1 + X ^ 2 * Sg 0) * ((1 + X * Sg 0) - E (k + 1)) := by
  induction k with
  | zero => simp [Gs, E_one]
  | succ k ih =>
    rw [Gs_succ]
    have hs := shift (k + 1)
    rw [E_zero, E_one] at hs
    linear_combination ih + hs

lemma F_closed (k : ℕ) : (X ^ 2 * Sg 0 - X * Sg 0) ^ 2 * F k =
    (1 + X ^ 2 * Sg 0) * (X ^ 2 * Sg 0 - X * Sg 0) * (C (k : ℚ) + 1) * (1 + X * Sg 0)
      - (1 + X ^ 2 * Sg 0) ^ 2 * ((1 + X * Sg 0) - E (k + 2)) := by
  induction k with
  | zero =>
    have hs := shift 1
    rw [E_zero, E_one] at hs
    simp only [F, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, map_zero, zero_add]
    linear_combination (-(1 + X ^ 2 * Sg 0)) * hs
  | succ k ih =>
    rw [F_succ]
    have hg := Gs_closed (k + 1)
    have hs := shift (k + 2)
    rw [E_zero, E_one] at hs
    push_cast
    rw [map_add, map_one]
    linear_combination ih + (X ^ 2 * Sg 0 - X * Sg 0) * hg - (1 + X ^ 2 * Sg 0) * hs

/-- The closed form of `M * SD p`, as a polynomial in `s = Sg 0`, `c = p` and `e = E p`. -/
noncomputable def Phi (s c e : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  4*e*s^3*X^7 - 4*e*s^3*X^6 + e*s^3*X^5 + 4*e*s^2*X^6 + 4*e*s^2*X^5 - 7*e*s^2*X^4 + 2*e*s^2*X^3 + 8*e*s*X^4 - 4*e*s*X^3 - 2*e*s*X^2 + e*s*X + 4*e*X^2 - 4*e*X + e + 2*c*s^4*X^9 - 3*c*s^4*X^8 + c*s^4*X^7 + 2*c*s^3*X^8 + 5*c*s^3*X^7 - 15*c*s^3*X^6 + 10*c*s^3*X^5 - 2*c*s^3*X^4 + 6*c*s^2*X^6 - 3*c*s^2*X^5 - 14*c*s^2*X^4 + 17*c*s^2*X^3 - 7*c*s^2*X^2 + c*s^2*X + 4*c*s*X^4 - 8*c*s*X^3 + 5*c*s*X^2 - c*s*X - 3*s^4*X^9 + 2*s^4*X^8 - 3*s^3*X^8 - 10*s^3*X^7 + 12*s^3*X^6 - 3*s^3*X^5 - 11*s^2*X^6 - 4*s^2*X^5 + 15*s^2*X^4 - 7*s^2*X^3 + s^2*X^2 - 12*s*X^4 + 8*s*X^3 + s*X^2 - s*X - 4*X^2 + 4*X - 1

noncomputable def Mm (s : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  X * s ^ 2 * (1 - X) ^ 2 * (1 - 2 * X) ^ 2 * (1 - 2 * X - X ^ 3 * s)

lemma bracket (k : ℕ) :
    Mm (Sg 0) * (C ((k : ℚ) + 1) + X * F k) + X * Phi (Sg 0) (C ((k : ℚ) + 1) + 1) (E (k + 2))
      - (1 - X) * Phi (Sg 0) (C ((k : ℚ) + 1)) (E (k + 1)) = 0 := by
  refine mul_left_cancel₀ (E_ne 0) ?_
  have hF := F_closed k
  have hs := shift (k + 1)
  rw [E_zero, E_one] at hs
  rw [E_zero, map_add, map_one, mul_zero]
  set s := Sg 0
  set κ := C (k : ℚ)
  set e1 := E (k + 1)
  set e2 := E (k + 2)
  unfold Phi Mm
  linear_combination (1 + X ^ 2 * s) * (-4*s*X^5 + 4*s*X^4 - s*X^3 - 8*X^3 + 12*X^2 - 6*X + 1) * hF + (-4*s^3*X^9 + 8*s^3*X^8 - 5*s^3*X^7 + s^3*X^6 - 12*s^2*X^7 + 24*s^2*X^6 - 15*s^2*X^5 + 3*s^2*X^4 - 12*s*X^5 + 24*s*X^4 - 15*s*X^3 + 3*s*X^2 - 4*X^3 + 8*X^2 - 5*X + 1) * hs

lemma eps_succ (k : ℕ) : (1 - X) * (Mm (Sg 0) * SD (k + 1) - Phi (Sg 0) (C ((k : ℚ) + 1)) (E (k + 1)))
    = X * (Mm (Sg 0) * SD (k + 1 + 1) - Phi (Sg 0) (C (((k + 1 : ℕ) : ℚ) + 1)) (E (k + 1 + 1))) := by
  have h1 := D_succ k
  have h2 := SD_rec (k + 1)
  have hb := bracket k
  have e : C (((k + 1 : ℕ) : ℚ) + 1) = C ((k : ℚ) + 1) + 1 := by push_cast; rw [map_add, map_one]
  rw [e]
  linear_combination Mm (Sg 0) * h2 + Mm (Sg 0) * h1 + hb

/-- A sequence of series with `F p = X * (F p + F (p+1))` for all `p` vanishes. -/
lemma zero_of_shift' (Z : ℕ → ℚ⟦X⟧) (hZ : ∀ p, (1 - X) * Z p = X * Z (p + 1)) (p : ℕ) : Z p = 0 := by
  have key : ∀ n p, coeff n (Z p) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p
      have h := congrArg (coeff n) (hZ p)
      cases n with
      | zero => simpa using h
      | succ m =>
        rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, ih m (by omega),
          ih m (by omega), sub_zero] at h
        exact h
  exact PowerSeries.ext fun n => by rw [key n p]; simp

lemma eps_zero (k : ℕ) : Mm (Sg 0) * SD (k + 1) = Phi (Sg 0) (C ((k : ℚ) + 1)) (E (k + 1)) := by
  have h := zero_of_shift' (fun k => Mm (Sg 0) * SD (k + 1) - Phi (Sg 0) (C ((k : ℚ) + 1)) (E (k + 1)))
    eps_succ k
  linear_combination h

lemma ne_of_cc {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : f ≠ 0 := fun h0 => h (by rw [h0, map_zero])

lemma Sg0_ne : Sg 0 ≠ 0 := ne_of_cc (by simp [Sg, W_zero])

lemma Mm_ne : Mm (Sg 0) ≠ 0 := by
  unfold Mm
  have hs : constantCoeff (Sg 0) = 1 := by simp [Sg, W_zero]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero
    (pow_ne_zero _ Sg0_ne)) (pow_ne_zero _ one_sub_X_ne)) (pow_ne_zero _ (ne_of_cc ?_))) (ne_of_cc ?_)
  · simp
  · simp

lemma SD_one : (1 - 2 * X) * SD 1 = (1 - X) * Sg 0 := by
  refine mul_left_cancel₀ Mm_ne ?_
  have h := eps_zero 0
  have hq := quad
  rw [E_one] at h
  simp only [Nat.cast_zero, zero_add, map_one] at h
  set s := Sg 0
  unfold Phi at h
  unfold Mm at h ⊢
  linear_combination (1 - 2 * X) * h + (-2*s^2*X^7 + 11*s^2*X^6 - 25*s^2*X^5 + 30*s^2*X^4 - 20*s^2*X^3 + 7*s^2*X^2 - s^2*X) * hq * (-1)

/-! ## The count -/

theorem a_eq (n : ℕ) : (a n : ℚ) = coeff n (D 0) := by
  have hset : {l : List ℕ | IsBargraph l ∧ semiperimeter l = n}
      = ↑((L 0 n).filter (fun l => l ≠ [])) := by
    ext l
    simp only [Finset.coe_filter, mem_L, IsBargraph, semiperimeter, upSteps]
    show _ ∧ _ ↔ _ ∧ _
    tauto
  rw [a, hset, finsum_mem_coe_finset, Finset.sum_filter, D, coeff_mk, dd]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = []
  · subst hl; simp [firstDescent]
  · simp [hl]

theorem gf : 2 * X * (1 - 2 * X) * PowerSeries.mk (fun n => (a n : ℚ)) = (1 - X) * (1 - 2 * X - X ^ 2 - S) := by
  have hmk : PowerSeries.mk (fun n => (a n : ℚ)) = D 0 := PowerSeries.ext fun n => by rw [coeff_mk, a_eq]
  rw [hmk, D_zero]
  have h1 := SD_one
  have h2 := root
  linear_combination 2 * X ^ 3 * h1 + (1 - X) * h2

/-! ## The recurrence (the argument of the former proof by @SSmurf, shortened by @jacksundaynature) -/

theorem rec_of : ∀ S G : ℚ⟦X⟧, S ^ 2 = (1 - X) * (1 - 3 * X - X ^ 2 - X ^ 3) →
    2 * X * (1 - 2 * X) * G = (1 - X) * (1 - 2 * X - X ^ 2 - S) →
    ∀ n : ℕ, 7 ≤ n →
      ((n : ℚ) + 1) * coeff n G + (-6 * (n : ℚ) + 1) * coeff (n - 1) G
        + (10 * (n : ℚ) - 13) * coeff (n - 2) G + (-4 * (n : ℚ) + 13) * coeff (n - 3) G
        + ((n : ℚ) - 4) * coeff (n - 4) G + 2 * (-(n : ℚ) + 6) * coeff (n - 5) G = 0 := by
  intro S G h1 h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^2 - 16*X^3 + 16*X^4)*G = 2*X - 10*X^2 + 14*X^3 - 2*X^4 - 4*X^5 + (-2*X + 6*X^2 - 4*X^3)*S := by
    linear_combination (2*X - 4*X^2)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 6*X^2 - 10*X^3 + 4*X^4 - X^5 + 2*X^6) + G * (-1 + 5*X - 7*X^2 - X^3 - 2*X^5) = -3*X^2 + 5*X^3 - 3*X^4 + X^5 :=
    mul_left_cancel₀ (show (X^2*(16 - 80*X + 128*X^2 - 64*X^3) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X + 28*X^2 - 64*X^3 + 56*X^4 - 20*X^5 + 12*X^6 - 8*X^7)*e2 - (-4 + 48*X - 160*X^2 + 184*X^3 - 76*X^4 + 48*X^5 - 40*X^6)*hD + (4*X^2 - 24*X^3 + 52*X^4 - 48*X^5 + 16*X^6)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+7)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith

end OMA.P_oeis_a276068_c2

open OMA.P_oeis_a276068_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a276068_c2.main := by
  refine ⟨gf, fun n hn => ?_⟩
  have h := rec_of OMA.S_oeis_a276068_c2.S _ (by rw [S_sq]; rfl) gf n hn
  simpa only [PowerSeries.coeff_mk] using h
