import OMAStatements.S_oeis_a202807_c2
import Mathlib

/-
Route. A generic count of words whose consecutive letters are related (ChainCount). An array
row 0, x, y is encoded as the former edition's row index 3x + (y - x); the arrays are exactly
the decoded row sequences that start at the zero row and step by the former edition's follows
relation, so their number is the row sum of the transfer-matrix power from the zero row. The
former edition's proof of the g.f. and recurrence (copied, credited) then transfers.
-/

namespace ChainCount

variable {S : Type} [Fintype S] [DecidableEq S] (R : S → S → Prop) [DecidableRel R]

/-- consecutive entries are related -/
def Chain {n : ℕ} (w : Fin n → S) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → R (w i) (w j)

instance {n : ℕ} (w : Fin n → S) : Decidable (Chain R w) := by
  unfold Chain; infer_instance

theorem chain_cons {n : ℕ} (x : S) (v : Fin (n + 1) → S) :
    Chain R (Fin.cons x v : Fin (n + 2) → S) ↔ R x (v 0) ∧ Chain R v := by
  constructor
  · intro h
    refine ⟨?_, fun i j hij => ?_⟩
    · have := h 0 1 rfl
      simpa using this
    · have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨h0, h⟩ i j hij
    cases i using Fin.cases with
    | zero =>
      have hj : j = 1 := Fin.ext (by simp at hij; simp [hij])
      subst hj
      simpa using h0
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        simp only [Fin.cons_succ]
        exact h i j (by simp at hij; omega)

/-- number of chains of length `n + 1` starting at `s` -/
def f (n : ℕ) (s : S) : ℤ :=
  ∑ v : Fin (n + 1) → S, if v 0 = s ∧ Chain R v then 1 else 0

theorem f_zero (s : S) : f R 0 s = 1 := by
  unfold f
  have hc : ∀ v : Fin 1 → S, Chain R v := fun v i j hij => by omega
  simp only [hc, and_true]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ (fun x => if x = s then (1 : ℤ) else 0)
    (fun v => by simp [Equiv.funUnique])]
  simp

theorem f_succ (n : ℕ) (s : S) :
    f R (n + 1) s = ∑ t, (if R s t then 1 else 0) * f R n t := by
  unfold f
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => S) (fun p => if (Fin.cons p.1 p.2 : Fin (n+2) → S) 0 = s
      ∧ Chain R (Fin.cons p.1 p.2 : Fin (n+2) → S) then (1:ℤ) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.cons_zero, chain_cons]
  have hL : (∑ x, ∑ v : Fin (n+1) → S, if x = s ∧ R x (v 0) ∧ Chain R v then (1:ℤ) else 0)
      = ∑ v : Fin (n+1) → S, if R s (v 0) ∧ Chain R v then 1 else 0 := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hL]
  have hR : ∀ t, (if R s t then (1:ℤ) else 0) * (∑ v : Fin (n+1) → S, if v 0 = t ∧ Chain R v then 1 else 0)
      = ∑ v : Fin (n+1) → S, (if R s t then 1 else 0) * (if v 0 = t ∧ Chain R v then 1 else 0) :=
    fun t => Finset.mul_sum _ _ _
  simp only [hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (v 0)]
  · by_cases h1 : R s (v 0) <;> by_cases h2 : Chain R v <;> simp [h1, h2]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- all chains of length `n + 1` -/
theorem total (n : ℕ) :
    (∑ v : Fin (n + 1) → S, if Chain R v then (1 : ℤ) else 0) = ∑ s, f R n s := by
  unfold f
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (v 0)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem card_eq_sum {n : ℕ} :
    (Nat.card {v : Fin n → S // Chain R v} : ℤ) = ∑ v : Fin n → S, if Chain R v then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  push_cast
  rw [Finset.card_filter]
  push_cast
  rfl

theorem card_start (n : ℕ) (s : S) :
    (Nat.card {v : Fin (n + 1) → S // v 0 = s ∧ Chain R v} : ℤ) = f R n s := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_filter]
  push_cast
  rfl

end ChainCount

/-! The former edition's definitions (statement oeis-a202807) and its merged proof
(proofs/oeis-a202807.lean: @andreafulcheri's rewrite, [batch] PR 201681, adapted from the earlier
upstream proof e77d49c888dd by @eliayousf, PR 25086),
copied word for word apart from the namespaces, the dropped visibility keywords, one `mk`
written `PowerSeries.mk` (ambiguous under the full Mathlib import) and the name
of its final theorem. -/
namespace A202807P

open Finset Matrix PowerSeries
open scoped PowerSeries

abbrev Row := Fin 9

def firstHeight (row : Row) : ℕ := row.val / 3

def secondHeight (row : Row) : ℕ := row.val / 3 + row.val % 3

def follows (old new : Row) : Prop :=
  firstHeight old ≤ firstHeight new ∧ firstHeight new ≤ firstHeight old + 2 ∧
  secondHeight old ≤ secondHeight new ∧ secondHeight new ≤ secondHeight old + 2

instance (old new : Row) : Decidable (follows old new) := by
  unfold follows
  infer_instance

def transition : Matrix Row Row ℤ := fun old new => if follows old new then 1 else 0

def a : ℕ → ℤ
  | 0 => 0
  | n + 1 => ∑ row : Row, (transition ^ n) 0 row

end A202807P

namespace A202807Q

open A202807P Finset Matrix PowerSeries

def st : Matrix Row Row ℤ := fun old new => if follows old new ∧ old ≠ new then 1 else 0
def sc (k : ℕ) : ℤ := ∑ r : Row, (st ^ k) 0 r

def pt : ℕ → Row → ℤ
  | 0, _ => 1
  | n + 1, r => ∑ s : Row, if follows r s ∧ r ≠ s then pt n s else 0

lemma pe (n : ℕ) (r : Row) : pt n r = ∑ s : Row, (st ^ n) r s := by
  induction n generalizing r with
  | zero => simp [pt, one_apply]
  | succ n ih =>
    simp only [pt, ih, pow_succ', mul_apply]; rw [sum_comm]
    exact sum_congr rfl fun s _ => by by_cases h : follows r s ∧ r ≠ s <;> simp [st, h]

lemma wt_bnd (row : Row) : firstHeight row + secondHeight row ≤ 6 := by fin_cases row <;> decide

lemma ps : ∀ (k : ℕ) (i j : Row), firstHeight j + secondHeight j < firstHeight i + secondHeight i + k → (st ^ k) i j = 0
  | 0, i, j, h => by simp [show i ≠ j from by rintro rfl; omega]
  | k + 1, i, j, h => by
    rw [pow_succ', mul_apply]
    exact sum_eq_zero fun s _ => if hs : st i s = 0 then by simp [hs]
      else by
        have hf : follows i s ∧ i ≠ s := by_contra fun hc => hs (by simp [st, hc])
        rcases hf with ⟨⟨h1, _, h2, _⟩, hne⟩
        have hw : firstHeight i + secondHeight i < firstHeight s + secondHeight s := by
          by_contra hc; apply hne; apply Fin.ext; simp only [firstHeight, secondHeight] at *; omega
        rw [ps k s j (by omega), mul_zero]

end A202807Q

namespace A202807P

open Finset Matrix PowerSeries
open scoped PowerSeries

open A202807Q in
theorem former :
    (((1-X)^7 : ℤ⟦X⟧) * mk a = X*(1-X+11*X^2-12*X^3+6*X^4-X^5)) ∧
    (∀ n : ℕ, 7 < n →
      a n = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+21*a (n-5)-7*a (n-6)+a (n-7)) := by
  have exp (n : ℕ) : a (n + 1) = ∑ j ∈ range 7, (n.choose j : ℤ) * sc j := by
    have te : transition = st + 1 := by
      ext i j; by_cases h : i = j; · subst j; simp [transition, st, follows]
      · simp [transition, st, h]
    have hc := (Commute.one_right st).add_pow' n
    rw [Nat.sum_antidiagonal_eq_sum_range_succ fun i j => n.choose i • (st ^ i * (1 : Matrix Row Row ℤ) ^ j)] at hc
    simp only [one_pow, mul_one] at hc
    change ∑ r : Row, (transition ^ n) 0 r = _
    rw [te, hc]; simp only [Matrix.sum_apply, Matrix.smul_apply]; simp only [nsmul_eq_mul]
    rw [sum_comm]; simp_rw [← mul_sum]
    change ∑ j ∈ range (n + 1), (n.choose j : ℤ) * sc j = _
    by_cases hn : n + 1 ≤ 7
    · exact sum_subset (range_mono hn) fun j _ hj => by
        rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega), Nat.cast_zero, zero_mul]
    · exact (sum_subset (range_mono (by omega)) fun j _ hj => by
        rw [show sc j = 0 from sum_eq_zero fun r _ => ps j 0 r (by have := wt_bnd r; simp only [mem_range] at hj; omega), mul_zero]).symm
  let bas (j : ℕ) : ℤ⟦X⟧ := X ^ (j + 1) * (invOneSubPow ℤ (j + 1)).val
  have se : mk a = ∑ j ∈ range 7, C (sc j) * bas j := by
    ext n; rw [map_sum, coeff_mk]; simp only [coeff_C_mul]
    cases n with
    | zero => simp [a, bas, coeff_X_pow_mul']
    | succ n =>
      have bc j : coeff (n + 1) (bas j) = (n.choose j : ℤ) := by
        dsimp only [bas]; rw [coeff_X_pow_mul', invOneSubPow_val_succ_eq_mk_add_choose]
        split_ifs with h; · rw [coeff_mk, show j + (n + 1 - (j + 1)) = n by omega]
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      simpa only [bc, mul_comm] using exp n
  have sc_eq k : sc k = pt k 0 := (pe k 0).symm
  have gf : ((1 - X) ^ 7 : ℤ⟦X⟧) * mk a = X * (1 - X + 11 * X ^ 2 - 12 * X ^ 3 + 6 * X ^ 4 - X ^ 5) := by
    rw [se, mul_sum, show (∑ j ∈ range 7, ((1 - X) ^ 7 : ℤ⟦X⟧) * (C (sc j) * bas j)) =
        ∑ j ∈ range 7, C (sc j) * (X ^ (j + 1) * (1 - X) ^ (6 - j)) from sum_congr rfl fun j hj => by
      have hj' := mem_range.1 hj
      rw [mul_left_comm]; congr 1
      calc ((1 - X) ^ 7 : ℤ⟦X⟧) * bas j = X ^ (j + 1) * (((1 - X) ^ ((6 - j) + (j + 1)) : ℤ⟦X⟧) * (invOneSubPow ℤ (j + 1)).val) := by
            rw [show 6 - j + (j + 1) = 7 by omega]; dsimp [bas]; ring
        _ = _ := by rw [one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow]]
    simp only [sum_range_succ, sum_range_zero, sc_eq]
    rw [show pt 0 0 = 1 by decide, show pt 1 0 = 5 by decide, show pt 2 0 = 21 by decide,
      show pt 3 0 = 42 by decide, show pt 4 0 = 41 by decide, show pt 5 0 = 20 by decide, show pt 6 0 = 4 by decide]
    simp only [map_ofNat, map_one]; ring
  refine ⟨gf, fun n hn => ?_⟩

  rw [show ((1 - X) ^ 7 : ℤ⟦X⟧) * PowerSeries.mk a = PowerSeries.mk a - C 7 * (X ^ 1 * PowerSeries.mk a) + C 21 * (X ^ 2 * PowerSeries.mk a) - C 35 * (X ^ 3 * PowerSeries.mk a) +
      C 35 * (X ^ 4 * PowerSeries.mk a) - C 21 * (X ^ 5 * PowerSeries.mk a) + C 7 * (X ^ 6 * PowerSeries.mk a) - X ^ 7 * PowerSeries.mk a by simp only [map_ofNat]; ring,
    show (X * (1 - X + 11 * X ^ 2 - 12 * X ^ 3 + 6 * X ^ 4 - X ^ 5) : ℤ⟦X⟧) =
      X ^ 1 - X ^ 2 + C 11 * X ^ 3 - C 12 * X ^ 4 + C 6 * X ^ 5 - X ^ 6 by simp only [map_ofNat]; ring] at gf
  have he := congrArg (coeff n) gf
  simp (disch := omega) only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow] at he
  omega

end A202807P

/-! The number of arrays equals the former edition's transfer-matrix formula. -/
namespace A202807L

open ChainCount A202807P

theorem sum_pow (n : ℕ) (r : Row) : ∑ s, (transition ^ n) r s = f follows n r := by
  induction n generalizing r with
  | zero =>
    rw [f_zero, pow_zero]
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', f_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ih]
    by_cases h : follows r t <;> simp [transition, h]

/-- The array of a sequence of encoded rows: row `i` is `0, firstHeight, secondHeight`. -/
def dec {n : ℕ} (w : Fin n → Row) : Fin n → Fin 3 → ℕ :=
  fun i j => ![0, firstHeight (w i), secondHeight (w i)] j

theorem dec_good {m : ℕ} (w : Fin (m + 1) → Row) (h0 : w 0 = 0) (hc : Chain follows w) :
    OMA.S_oeis_a202807_c2.Good (dec w) := by
  refine ⟨fun i j => ⟨fun hi => ?_, fun hj => ?_⟩, fun i j j' hj => ?_, fun i i' j hi => ?_⟩
  · have : i = 0 := Fin.ext hi
    subst this
    simp only [dec, h0]
    fin_cases j <;> simp [firstHeight, secondHeight]
  · have : j = 0 := Fin.ext hj
    subst this
    simp [dec]
  · have hw := (w i).isLt
    fin_cases j <;> fin_cases j' <;> simp at hj <;>
      simp [dec, firstHeight, secondHeight] <;> omega
  · have hf := hc i i' hi
    unfold follows at hf
    fin_cases j <;> simp [dec] <;> omega

theorem dec_inj {n : ℕ} (w w' : Fin n → Row) (h : dec w = dec w') : w = w' := by
  funext i
  have h1 := congrFun (congrFun h i) 1
  have h2 := congrFun (congrFun h i) 2
  simp [dec, firstHeight, secondHeight] at h1 h2
  apply Fin.ext
  omega

theorem dec_surj {m : ℕ} (M : Fin (m + 1) → Fin 3 → ℕ) (hM : OMA.S_oeis_a202807_c2.Good M) :
    ∃ w : Fin (m + 1) → Row, w 0 = 0 ∧ Chain follows w ∧ dec w = M := by
  obtain ⟨h1, h2, h3⟩ := hM
  have b1 : ∀ i, M i 1 ≤ 2 := fun i => by
    have := h2 i 0 1 rfl
    have := (h1 i 0).2 rfl
    omega
  have b2 : ∀ i, M i 1 ≤ M i 2 ∧ M i 2 ≤ M i 1 + 2 := fun i => h2 i 1 2 rfl
  let w : Fin (m + 1) → Row := fun i => ⟨3 * M i 1 + (M i 2 - M i 1), by
    have := b1 i
    have := b2 i
    omega⟩
  have fh : ∀ i, firstHeight (w i) = M i 1 := fun i => by
    have := b1 i
    have := b2 i
    simp only [firstHeight, w]
    omega
  have sh : ∀ i, secondHeight (w i) = M i 2 := fun i => by
    have := b1 i
    have := b2 i
    simp only [secondHeight, w]
    omega
  refine ⟨w, ?_, ?_, ?_⟩
  · apply Fin.ext
    have e1 := (h1 0 1).1 rfl
    have e2 := (h1 0 2).1 rfl
    simp only [w, e1, e2]
    rfl
  · intro i i' hi
    unfold follows
    rw [fh, fh, sh, sh]
    have := h3 i i' 1 hi
    have := h3 i i' 2 hi
    omega
  · funext i j
    fin_cases j
    · simp [dec, (h1 i 0).2 rfl]
    · simp [dec, fh]
    · simp [dec, sh]

theorem a_succ (m : ℕ) : (OMA.S_oeis_a202807_c2.a (m + 1) : ℤ) = A202807P.a (m + 1) := by
  have e : Nat.card {M : Fin (m + 1) → Fin 3 → ℕ // OMA.S_oeis_a202807_c2.Good M} =
      Nat.card {w : Fin (m + 1) → Row // w 0 = 0 ∧ Chain follows w} := by
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun w => ⟨dec w.1, dec_good w.1 w.2.1 w.2.2⟩) ⟨?_, ?_⟩
    · intro x y hxy
      exact Subtype.ext (dec_inj _ _ (congrArg Subtype.val hxy))
    · intro M
      obtain ⟨w, h0, hc, hw⟩ := dec_surj M.1 M.2
      exact ⟨⟨w, h0, hc⟩, Subtype.ext hw⟩
  unfold OMA.S_oeis_a202807_c2.a
  rw [e, card_start, A202807P.a, sum_pow]

theorem series_eq : (fun n => if n = 0 then 0 else (OMA.S_oeis_a202807_c2.a n : ℤ)) = A202807P.a := by
  funext n
  cases n with
  | zero => rfl
  | succ m => simp [a_succ]

end A202807L

theorem OMA.solution : type_of% @OMA.S_oeis_a202807_c2.main := by
  obtain ⟨g1, g2⟩ := A202807P.former
  refine ⟨?_, fun n hn => ?_⟩
  · rw [A202807L.series_eq]
    exact g1
  · have h := g2 n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
    simp only [show 7 + k + 1 = (6 + k) + 1 + 1 by omega, show 6 + k + 1 + 1 - 1 = (6 + k) + 1 by omega,
      show 6 + k + 1 + 1 - 2 = (5 + k) + 1 by omega, show 6 + k + 1 + 1 - 3 = (4 + k) + 1 by omega,
      show 6 + k + 1 + 1 - 4 = (3 + k) + 1 by omega, show 6 + k + 1 + 1 - 5 = (2 + k) + 1 by omega,
      show 6 + k + 1 + 1 - 6 = (1 + k) + 1 by omega, show 6 + k + 1 + 1 - 7 = k + 1 by omega,
      A202807L.a_succ] at h ⊢
    exact h
