import OMAStatements.S_oeis_a273905_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A273905 (symmetric bargraphs).

Plan. For height lists drawn after a column of height p let E p be the g.f. (x marks width plus
up steps) and Sg p = Sum_(j >= 0) x^j E (p+1+j). Removing the first column gives
E p = 1 + x (E 1 + ... + E p + x Sg p) and Sg p = E (p+1) + x Sg (p+1); the 2 x 2 step has
determinant x, so the determinants of neighbours vanish and E 0 E (p+1) = E 1 E p.
A symmetric list of odd length is reverse t ++ h :: t, one of even length reverse t ++ h :: h :: t,
with semiperimeter 1 + h + 2 m resp. 2 + h + 2 m, where m is the width plus the up steps of t
after a column of height h (the up steps of the left half are the down steps of the right half).
So the g.f. of the count is (x^2 + x^3) Y 0 with Y p = Sum_j x^j E2 (p+1+j), E2 p = E p (x^2);
Y p = E2 (p+1) + x Y (p+1) gives (E2 0 - x E2 1) Y p = E2 0 E2 (p+1) (the difference is divisible
by every power of x). The quadratic and its root, moved to x^2, give the g.f.; the square root of
the radicand in x^2 is the square root of 1 - 4x + 2x^2 + x^4 at x^2 (both square to the same
series with constant term 1). The recurrence then follows as in the former proof (@ivillar,
shortened by @jacksundaynature); the square-root lemmas are those of the proof of oeis-a273351 by
@ivillar.
-/

namespace OMA.P_oeis_a273905_c2

open PowerSeries OMA.S_oeis_a273905_c2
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

/-! ## Square roots (as in the proof of oeis-a273351 by @ivillar) -/

theorem sqrt_sq (Rr : ℚ⟦X⟧) (h : constantCoeff Rr = 1) :
    ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (Rr - 1)) ^ 2 = Rr := by
  have hR1 : HasSubst (Rr - 1) := HasSubst.of_constantCoeff_zero' (by simp [h])
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add]
    have h12 : (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [h12, PowerSeries.binomialSeries_nat, pow_one]
  rw [← coe_substAlgHom hR1, ← map_pow, h2, map_add, map_one, substAlgHom_X]
  ring

theorem sqrt_const (Rr : ℚ⟦X⟧) (h : constantCoeff Rr = 1) :
    constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (Rr - 1)) = 1 := by
  have hR1 : HasSubst (Rr - 1) := HasSubst.of_constantCoeff_zero' (by simp [h])
  have h0 : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by simp
  have hc : constantCoeff (Rr - 1) = 0 := by simp [h]
  have h1 := constantCoeff_subst_eq_zero (a := (Rr - 1 : ℚ⟦X⟧)) hc _ h0
  have h2 : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst (Rr - 1)
      = (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (Rr - 1) - 1 := by
    rw [← coe_substAlgHom hR1, map_sub, map_one]
  rw [h2] at h1
  have h3 : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (Rr - 1) - 1) = 0 := h1
  rw [map_sub, map_one, sub_eq_zero] at h3
  exact h3

/-- The square root of 1 - 4x + 2x^2 + x^4. -/
noncomputable def S1 : ℚ⟦X⟧ :=
  (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst ((1 - 4 * X + 2 * X ^ 2 + X ^ 4 : ℚ⟦X⟧) - 1)

lemma R1_const : constantCoeff (1 - 4 * X + 2 * X ^ 2 + X ^ 4 : ℚ⟦X⟧) = 1 := by simp

theorem S1_sq : S1 ^ 2 = 1 - 4 * X + 2 * X ^ 2 + X ^ 4 := sqrt_sq _ R1_const

theorem S1_const : constantCoeff S1 = 1 := sqrt_const _ R1_const

/-- The root: `2 X^3 s = 1 - 2X - X^2 - S1` for `s = Sg 0`. -/
theorem root : 2 * X ^ 3 * Sg 0 = 1 - 2 * X - X ^ 2 - S1 := by
  have hq := quad
  have hu : (1 - 2 * X - X ^ 2 - 2 * X ^ 3 * Sg 0) ^ 2 = S1 ^ 2 := by
    rw [S1_sq]
    linear_combination (4 * X ^ 3) * hq
  have h0 : (1 - 2 * X - X ^ 2 - 2 * X ^ 3 * Sg 0 - S1) * (1 - 2 * X - X ^ 2 - 2 * X ^ 3 * Sg 0 + S1) = 0 := by
    linear_combination hu
  rcases mul_eq_zero.1 h0 with h | h
  · linear_combination -h
  · exfalso
    have := congrArg constantCoeff h
    simp [S1_const] at this

lemma R_const : constantCoeff R = 1 := by simp [R]

theorem S_sq' : S ^ 2 = 1 - 4 * X ^ 2 + 2 * X ^ 4 + X ^ 8 := by
  rw [S, sqrt_sq _ R_const, R]; ring

theorem S_const' : constantCoeff S = 1 := sqrt_const _ R_const

/-! ## Palindromes -/

/-- The last height of `p :: l`. -/
def lastFrom : ℕ → List ℕ → ℕ
  | p, [] => p
  | _, h :: t => lastFrom h t

/-- Down steps along `l` after a column of height `p` (not counting the final descent). -/
def downFrom : ℕ → List ℕ → ℕ
  | _, [] => 0
  | p, h :: t => (p - h) + downFrom h t

lemma upFrom_append (l m : List ℕ) : ∀ p, upFrom p (l ++ m) = upFrom p l + upFrom (lastFrom p l) m := by
  induction l with
  | nil => intro p; simp [upFrom, lastFrom]
  | cons h t ih => intro p; simp only [List.cons_append, upFrom, lastFrom, ih]; ring

lemma tele (l : List ℕ) : ∀ p, upFrom p l + p = downFrom p l + lastFrom p l := by
  induction l with
  | nil => intro p; simp [upFrom, downFrom, lastFrom]
  | cons h t ih => intro p; have := ih h; simp only [upFrom, downFrom, lastFrom]; omega

lemma lastFrom_snoc (l : List ℕ) (c : ℕ) : ∀ p, lastFrom p (l ++ [c]) = c := by
  induction l with
  | nil => intro p; simp [lastFrom]
  | cons h t ih => intro p; simp only [List.cons_append, lastFrom]; exact ih h

lemma lastFrom_rev (c : ℕ) (t : List ℕ) : lastFrom 0 (c :: t).reverse = c := by
  rw [List.reverse_cons]; exact lastFrom_snoc _ _ _

lemma up_rev (t : List ℕ) : ∀ c, upFrom 0 (c :: t).reverse = lastFrom c t + downFrom c t := by
  induction t with
  | nil => intro c; simp [upFrom, lastFrom, downFrom]
  | cons d t ih =>
    intro c
    rw [List.reverse_cons, upFrom_append, ih d, lastFrom_rev]
    simp only [upFrom, lastFrom, downFrom]
    omega

lemma up_odd (h : ℕ) (t : List ℕ) : upFrom 0 (t.reverse ++ h :: t) = h + 2 * upFrom h t := by
  cases t with
  | nil => simp [upFrom]
  | cons c t =>
    rw [upFrom_append, up_rev, lastFrom_rev]
    have := tele t c
    simp only [upFrom]
    omega

lemma up_even (h : ℕ) (t : List ℕ) : upFrom 0 (t.reverse ++ h :: h :: t) = h + 2 * upFrom h t := by
  cases t with
  | nil => simp [upFrom]
  | cons c t =>
    rw [upFrom_append, up_rev, lastFrom_rev]
    have := tele t c
    simp only [upFrom]
    omega

/-- The symmetric height lists in `L 0 n`. -/
def Pal (n : ℕ) : Finset (List ℕ) := (L 0 n).filter (fun l => l ≠ [] ∧ l.reverse = l)

/-- Odd symmetric lists: middle column `1 + j` and right part `t`. -/
def TO (n : ℕ) : Finset (Σ _ : ℕ, List ℕ) :=
  (Finset.range (n - 1)).sigma fun j => if 2 ∣ (n - 2 - j) then L (1 + j) ((n - 2 - j) / 2) else ∅

/-- Even symmetric lists: two middle columns `1 + j` and right part `t`. -/
def TE (n : ℕ) : Finset (Σ _ : ℕ, List ℕ) :=
  (Finset.range (n - 2)).sigma fun j => if 2 ∣ (n - 3 - j) then L (1 + j) ((n - 3 - j) / 2) else ∅

lemma mem_T (n j d : ℕ) (t : List ℕ) : t ∈ (if 2 ∣ (n - d - j) then L (1 + j) ((n - d - j) / 2) else ∅)
    ↔ 2 ∣ (n - d - j) ∧ (∀ x ∈ t, 1 ≤ x) ∧ t.length + upFrom (1 + j) t = (n - d - j) / 2 := by
  split_ifs with h
  · rw [mem_L]; tauto
  · simp [h]

lemma take_pal (l : List ℕ) (h : l.reverse = l) (m k : ℕ) (hl : l.length = m + k) :
    l.take m = (l.drop k).reverse := by
  have := List.take_reverse (xs := l) (i := m)
  rw [h] at this
  rw [this, hl]
  congr 2
  omega

lemma card_TO (n : ℕ) : (TO n).card = ((Pal n).filter (fun l => Odd l.length)).card := by
  refine Finset.card_bij (fun x _ => x.2.reverse ++ (1 + x.1) :: x.2) ?_ ?_ ?_
  · rintro ⟨j, t⟩ hx
    simp only [TO, Finset.mem_sigma, Finset.mem_range, mem_T] at hx
    obtain ⟨hj, hd, ht, hs⟩ := hx
    simp only [Pal, Finset.mem_filter, mem_L, up_odd]
    refine ⟨⟨⟨?_, ?_⟩, by simp, by simp⟩, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact ht x hx
      · omega
      · exact ht x hx
    · simp only [List.length_append, List.length_reverse, List.length_cons]
      have := Nat.mul_div_cancel' hd
      omega
    · simp only [List.length_append, List.length_reverse, List.length_cons]
      exact ⟨t.length, by ring⟩
  · rintro ⟨j, t⟩ _ ⟨j', t'⟩ _ h
    simp only at h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_reverse, List.length_cons] at hlen
    obtain ⟨_, h2⟩ := List.append_inj h (by simp; omega)
    obtain ⟨h3, h4⟩ := List.cons_eq_cons.1 h2
    have hj : j = j' := by omega
    subst hj h4
    rfl
  · intro l hl
    simp only [Pal, Finset.mem_filter, mem_L] at hl
    obtain ⟨⟨⟨hpos, hsp⟩, hne, hrev⟩, hodd⟩ := hl
    obtain ⟨m, hm⟩ := hodd
    have hmlt : m < l.length := by omega
    have hsplit : l = (l.drop (m + 1)).reverse ++ l[m] :: l.drop (m + 1) := by
      rw [← take_pal l hrev m (m + 1) (by omega), ← List.drop_eq_getElem_cons hmlt,
        List.take_append_drop]
    have hc : 1 ≤ l[m] := hpos _ (List.getElem_mem hmlt)
    refine ⟨⟨l[m] - 1, l.drop (m + 1)⟩, ?_, ?_⟩
    · have hsp' := hsp
      rw [hsplit, up_odd] at hsp'
      simp only [List.length_append, List.length_reverse, List.length_cons] at hsp'
      simp only [TO, Finset.mem_sigma, Finset.mem_range, mem_T]
      have e : 1 + (l[m] - 1) = l[m] := by omega
      rw [e]
      refine ⟨by omega, ⟨(l.drop (m + 1)).length + upFrom l[m] (l.drop (m + 1)), by omega⟩,
        fun x hx => hpos x (List.mem_of_mem_drop hx), by omega⟩
    · simp only
      have e : 1 + (l[m] - 1) = l[m] := by omega
      rw [e]
      exact hsplit.symm

lemma card_TE (n : ℕ) : (TE n).card = ((Pal n).filter (fun l => ¬ Odd l.length)).card := by
  refine Finset.card_bij (fun x _ => x.2.reverse ++ (1 + x.1) :: (1 + x.1) :: x.2) ?_ ?_ ?_
  · rintro ⟨j, t⟩ hx
    simp only [TE, Finset.mem_sigma, Finset.mem_range, mem_T] at hx
    obtain ⟨hj, hd, ht, hs⟩ := hx
    simp only [Pal, Finset.mem_filter, mem_L, up_even]
    refine ⟨⟨⟨?_, ?_⟩, by simp, by simp⟩, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      · exact ht x hx
      · omega
      · omega
      · exact ht x hx
    · simp only [List.length_append, List.length_reverse, List.length_cons]
      have := Nat.mul_div_cancel' hd
      omega
    · simp only [List.length_append, List.length_reverse, List.length_cons]
      rw [Nat.not_odd_iff_even]
      exact ⟨t.length + 1, by ring⟩
  · rintro ⟨j, t⟩ _ ⟨j', t'⟩ _ h
    simp only at h
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_reverse, List.length_cons] at hlen
    obtain ⟨_, h2⟩ := List.append_inj h (by simp; omega)
    obtain ⟨h3, h4⟩ := List.cons_eq_cons.1 h2
    obtain ⟨_, h5⟩ := List.cons_eq_cons.1 h4
    have hj : j = j' := by omega
    subst hj h5
    rfl
  · intro l hl
    simp only [Pal, Finset.mem_filter, mem_L] at hl
    obtain ⟨⟨⟨hpos, hsp⟩, hne, hrev⟩, hodd⟩ := hl
    rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨m, hm⟩ := hodd
    have hl0 : l.length ≠ 0 := fun h0 => hne (List.length_eq_zero_iff.1 h0)
    have hmlt : m < l.length := by omega
    have hsplit : l = (l.drop (m + 1)).reverse ++ l[m] :: l[m] :: l.drop (m + 1) := by
      have h1 := take_pal l hrev m m (by omega)
      rw [List.drop_eq_getElem_cons hmlt, List.reverse_cons] at h1
      conv_lhs => rw [← List.take_append_drop m l, h1, List.drop_eq_getElem_cons hmlt]
      simp
    have hc : 1 ≤ l[m] := hpos _ (List.getElem_mem hmlt)
    refine ⟨⟨l[m] - 1, l.drop (m + 1)⟩, ?_, ?_⟩
    · have hsp' := hsp
      rw [hsplit, up_even] at hsp'
      simp only [List.length_append, List.length_reverse, List.length_cons] at hsp'
      simp only [TE, Finset.mem_sigma, Finset.mem_range, mem_T]
      have e : 1 + (l[m] - 1) = l[m] := by omega
      rw [e]
      refine ⟨by omega, ⟨(l.drop (m + 1)).length + upFrom l[m] (l.drop (m + 1)), by omega⟩,
        fun x hx => hpos x (List.mem_of_mem_drop hx), by omega⟩
    · simp only
      have e : 1 + (l[m] - 1) = l[m] := by omega
      rw [e]
      exact hsplit.symm

/-! ## The series in x^2 -/

noncomputable def E2 (p : ℕ) : ℚ⟦X⟧ := PowerSeries.expand 2 two_ne_zero (E p)
noncomputable def s2 : ℚ⟦X⟧ := PowerSeries.expand 2 two_ne_zero (Sg 0)

/-- Sum over `j` of `x^j E2 (p + 1 + j)`. -/
noncomputable def Y (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n + 1), coeff (n - j) (E2 (p + 1 + j))

lemma coeff_E2 (p k : ℕ) : coeff k (E2 p) = if 2 ∣ k then W p (k / 2) else 0 := by
  rw [E2, coeff_expand, E, coeff_mk]

lemma Y_rec (p : ℕ) : Y p = E2 (p + 1) + X * Y (p + 1) := by
  refine PowerSeries.ext fun n => ?_
  rw [map_add]
  cases n with
  | zero => simp [Y]
  | succ m =>
    rw [coeff_succ_X_mul]
    simp only [Y, coeff_mk]
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have e2 : m + 1 - (j + 1) = m - j := by omega
    have e3 : p + 1 + (j + 1) = p + 1 + 1 + j := by omega
    rw [e2, e3]

lemma E2_zero : E2 0 = 1 + (X ^ 2) ^ 2 * s2 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) E_zero
  simpa [E2, s2, map_add, map_mul, map_pow, expand_X] using h

lemma E2_one : E2 1 = 1 + X ^ 2 * s2 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) E_one
  simpa [E2, s2, map_add, map_mul, expand_X] using h

lemma shift2 (p : ℕ) : E2 0 * E2 (p + 1) = E2 1 * E2 p := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) (shift p)
  simpa [E2, map_mul] using h

lemma quad2 : (X ^ 2) ^ 3 * s2 ^ 2 - (1 - 2 * X ^ 2 - (X ^ 2) ^ 2) * s2 + 1 = 0 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) quad
  simpa [s2, map_add, map_sub, map_mul, map_pow, expand_X, map_ofNat] using h

lemma S_eq : PowerSeries.expand 2 two_ne_zero S1 = S := by
  have h1 : (PowerSeries.expand 2 two_ne_zero S1) ^ 2 = S ^ 2 := by
    rw [S_sq', ← map_pow, S1_sq]
    simp only [map_add, map_sub, map_mul, map_pow, expand_X, map_one, map_ofNat]
    ring
  have h0 : (PowerSeries.expand 2 two_ne_zero S1 - S) * (PowerSeries.expand 2 two_ne_zero S1 + S) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.1 h0 with h | h
  · linear_combination h
  · exfalso
    have := congrArg constantCoeff h
    rw [map_add, constantCoeff_expand, S1_const, S_const', map_zero] at this
    norm_num at this

lemma root2 : 2 * (X ^ 2) ^ 3 * s2 = 1 - 2 * X ^ 2 - (X ^ 2) ^ 2 - S := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) root
  rw [← S_eq]
  simpa [map_add, map_sub, map_mul, map_pow, expand_X, map_ofNat, s2] using h

lemma Dd_succ (p : ℕ) : (E2 0 - X * E2 1) * Y p - E2 0 * E2 (p + 1)
    = X * ((E2 0 - X * E2 1) * Y (p + 1) - E2 0 * E2 (p + 1 + 1)) := by
  have h1 := Y_rec p
  have h2 := shift2 (p + 1)
  linear_combination (E2 0 - X * E2 1) * h1 + X * h2

lemma Y_closed : (E2 0 - X * E2 1) * Y 0 = E2 0 * E2 1 := by
  have h := zero_of_shift (fun p => (E2 0 - X * E2 1) * Y p - E2 0 * E2 (p + 1)) Dd_succ 0
  linear_combination h

/-! ## The count -/

lemma W_card (p n : ℕ) : W p n = ((L p n).card : ℚ) := by simp [W]

theorem a_pal (n : ℕ) : a n = (Pal n).card := by
  have hset : {l : List ℕ | IsBargraph l ∧ l.reverse = l ∧ semiperimeter l = n} = ↑(Pal n) := by
    ext l
    simp only [Pal, Finset.coe_filter, mem_L, IsBargraph, semiperimeter, upSteps]
    show _ ∧ _ ↔ _ ∧ _
    tauto
  rw [a, hset, finsum_mem_coe_finset, Finset.sum_const, smul_eq_mul, mul_one]

theorem card_TO_coeff (n : ℕ) : ((TO n).card : ℚ) = coeff n (X ^ 2 * Y 0) := by
  rw [TO, Finset.card_sigma]
  push_cast
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : n - 1 = 0 := by omega
    rw [this, coeff_X_pow_mul', if_neg (by omega)]
    simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [coeff_X_pow_mul', if_pos (by omega), Y, coeff_mk, show m + 2 - 1 = m + 1 by omega,
      show m + 2 - 2 = m by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff_E2, show 0 + 1 + j = 1 + j by omega]
    split_ifs <;> simp [W_card]

theorem card_TE_coeff (n : ℕ) : ((TE n).card : ℚ) = coeff n (X ^ 3 * Y 0) := by
  rw [TE, Finset.card_sigma]
  push_cast
  rcases Nat.lt_or_ge n 3 with hn | hn
  · have : n - 2 = 0 := by omega
    rw [this, coeff_X_pow_mul', if_neg (by omega)]
    simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [coeff_X_pow_mul', if_pos (by omega), Y, coeff_mk, show m + 3 - 2 = m + 1 by omega,
      show m + 3 - 3 = m by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [coeff_E2, show 0 + 1 + j = 1 + j by omega]
    split_ifs <;> simp [W_card]

theorem a_coeff (n : ℕ) : (a n : ℚ) = coeff n ((X ^ 2 + X ^ 3) * Y 0) := by
  rw [a_pal, ← Finset.card_filter_add_card_filter_not (p := fun l => Odd l.length), ← card_TO,
    ← card_TE]
  push_cast
  rw [card_TO_coeff, card_TE_coeff, add_mul, map_add]

lemma ne_of_cc {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : f ≠ 0 := fun h0 => h (by rw [h0, map_zero])

theorem gf : 2 * X * (1 - X - X ^ 2 - X ^ 3) * PowerSeries.mk (fun n => (a n : ℚ))
    = (1 + X) * (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 - 1 + S) := by
  have hmk : PowerSeries.mk (fun n => (a n : ℚ)) = (X ^ 2 + X ^ 3) * Y 0 :=
    PowerSeries.ext fun n => by rw [coeff_mk, a_coeff]
  rw [hmk]
  have hK : E2 0 - X * E2 1 ≠ 0 := by
    rw [E2_zero, E2_one]; exact ne_of_cc (by simp)
  refine mul_left_cancel₀ hK ?_
  have hY := Y_closed
  have hr := root2
  have hq := quad2
  rw [E2_zero, E2_one] at hY ⊢
  set s := s2
  linear_combination 2 * X * (1 - X - X ^ 2 - X ^ 3) * (X ^ 2 + X ^ 3) * hY + (-s*X^5 + s*X^3 + X^2 - 1) * hr + (-2*X^7 - 4*X^6 - 2*X^5) * hq

/-! ## The recurrence (the former proof by @ivillar, shortened by @jacksundaynature) -/

theorem rec_of : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ^ 2 + 2 * X ^ 4 + X ^ 8 →
    coeff 0 S = 1 →
    2 * X * (1 - X - X ^ 2 - X ^ 3) * G = (1 + X) * (X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 - 1 + S) →
    ∀ n : ℕ, 9 ≤ n →
      (1 + (n : ℚ)) * coeff n G + (-2) * coeff (n - 1) G +
        (6 - 4 * (n : ℚ)) * coeff (n - 2) G + (-12 + 2 * (n : ℚ)) * coeff (n - 4) G +
        (6) * coeff (n - 5) G + (-2) * coeff (n - 6) G +
        (-9 + (n : ℚ)) * coeff (n - 8) G = 0 := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^2 - 8*X^3 - 4*X^4 + 12*X^6 + 8*X^7 + 4*X^8)*G = -2*X + 8*X^3 + 8*X^4 - 4*X^5 - 16*X^6 - 16*X^7 - 8*X^8 - 2*X^9 + (2*X - 4*X^3 - 4*X^4 - 2*X^5)*S := by
    linear_combination (2*X - 2*X^2 - 2*X^3 - 2*X^4)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 4*X^3 - 2*X^5 - X^9) + G * (-1 + 2*X + 2*X^2 + 4*X^4 - 6*X^5 + 2*X^6 + X^8) = -3*X^2 - 6*X^3 - X^4 + 4*X^5 + X^6 - 2*X^7 - X^8 :=
    mul_left_cancel₀ (show (X^2*(-16 + 32*X + 48*X^2 - 32*X^3 - 128*X^4 - 96*X^5 + 64*X^6 + 160*X^7 + 144*X^8 + 64*X^9 + 16*X^10) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (4*X - 24*X^3 - 8*X^4 + 36*X^5 + 32*X^6 - 16*X^8 - 4*X^9 - 8*X^11 - 8*X^12 - 4*X^13)*e2 - (4 - 56*X^2 - 32*X^3 + 132*X^4 + 160*X^5 + 16*X^6 - 96*X^7 - 36*X^8 - 56*X^10 - 64*X^11 - 36*X^12)*hD + (4*X^2 - 16*X^4 - 16*X^5 + 8*X^6 + 32*X^7 + 32*X^8 + 16*X^9 + 4*X^10)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+9)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith

end OMA.P_oeis_a273905_c2

open OMA.P_oeis_a273905_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a273905_c2.main := by
  refine ⟨gf, fun n hn => ?_⟩
  have h0 : PowerSeries.coeff 0 OMA.S_oeis_a273905_c2.S = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact S_const'
  have h := rec_of OMA.S_oeis_a273905_c2.S _ S_sq' h0 gf n hn
  simpa only [PowerSeries.coeff_mk] using h
