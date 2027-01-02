import OMAStatements.S_oeis_a230269_c2
import Mathlib

/-!
# A230269, with the count of the n X 2 arrays the entry defines

The first three conjuncts of `main` are the parent statement oeis-a230269 (Hardin's recurrence and
Barker's generating function and radical formula) word for word. They are proved here from the
start, never assumed, by the proof merged on upstream main as proofs/oeis-a230269.lean, copied
below unchanged as the section `TernaryArrays`; the author named in that file could not be read
here, since the GitHub search and commit endpoints are refused for this worker, so the copy is
marked as the merged parent proof and nothing else.

What is new in this edition is the fourth conjunct, the name field of the OEIS entry A230269
quoted in the statement file, which says that the sequence counts the n X 2 arrays over 0..2 in
which every element is next to an element of value one more modulo three, with the upper left
element zero. The parent statement defines the sequence by the row recursion `completions` and
never mentions an array. Sections `Rows230` to `Final230` below close that gap.

The route. `prevOf` and `nextOf` give the rows above and below an index of an array of rows, and
`OK above v` says that every row of `v` is legal for its two neighbours, the row above the first
one being `above`. Section `Rows230` shows how `OK` behaves under adding a row on top
(`ok_cons`). Section `Count230` shows that `completions k above r` counts the arrays of k + 1 rows
that start with the row r and are legal below `above` (`count`), by splitting those arrays
according to their second row. Section `Cells230` shows that an array of colors satisfies the
condition of the name field exactly when its rows satisfy `OK` with no row above (`ok_iff`), and
section `Final230` counts the arrays with upper left element zero by splitting them according to
the other element of the first row (`card_arrays`).
-/

open OMA.S_oeis_a230269_c2 PowerSeries

-- The merged parent proof of the first three conjuncts, copied unchanged.
namespace TernaryArrays

-- Simultaneously rotating colors preserves all legal extensions. A boundary
-- is described by its color difference and the two cells already satisfied.
private def boundary (above : Option Row) (r : Row) : ℕ :=
  4*(r.2-r.1).val + 2*(satisfied r.1 r.2 (above.map Prod.fst) none).toNat
    + (satisfied r.2 r.1 (above.map Prod.snd) none).toNat

private def table : ℕ → List ℕ
  | 0 => [0,0,0,1,0,0,0,1,0,0,0,1]
  | 1 => [0,1,1,3,0,0,0,2,0,0,0,2]
  | 2 => [0,2,2,7,0,0,1,6,0,1,0,6]
  | 3 => [0,7,7,23,1,2,4,20,1,4,2,20]
  | 4 => [0,24,24,79,4,8,15,70,4,15,8,70]
  | _ => []

private def tab (k : ℕ) (above : Option Row) (r : Row) : ℕ :=
  (table k).getD (boundary above r) 0

set_option maxRecDepth 8192 in
private lemma atZero : ∀ (p : Option Row) (r : Row), completions 0 p r = tab 0 p r := by
  decide +kernel

-- Check one application of the original row rule at all ninety boundaries.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private lemma tableStep : ∀ (i : Fin 4) (p : Option Row) (r : Row),
    ((nextRows p r).map (tab i (some r))).sum = tab (i.val+1) p r := by
  decide +kernel

private lemma short (k : ℕ) (hk : k ≤ 4) (p : Option Row) (r : Row) :
    completions k p r = tab k p r := by
  induction k generalizing p r with
  | zero => exact atZero p r
  | succ k ih =>
    simp only [completions, show completions k (some r) = tab k (some r) from
      funext (ih (by omega) (some r))]
    exact tableStep ⟨k, by omega⟩ p r

set_option maxRecDepth 8192 in
private lemma tableBalance : ∀ (p : Option Row) (r : Row),
    tab 4 p r + tab 2 p r + 2*tab 1 p r = 4*tab 3 p r := by decide +kernel

private lemma sum_relation {α : Type} (rs : List α) (a b c d : α → ℕ)
    (h : ∀ s, a s + b s + 2*c s = 4*d s) :
    (rs.map a).sum + (rs.map b).sum + 2*(rs.map c).sum = 4*(rs.map d).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h r
    omega

private lemma rowRec (k : ℕ) (p : Option Row) (r : Row) :
    completions (k+4) p r + completions (k+2) p r + 2*completions (k+1) p r =
      4*completions (k+3) p r := by
  induction k generalizing p r with
  | zero =>
    change completions 4 p r + completions 2 p r + 2*completions 1 p r = 4*completions 3 p r
    rw [short 4 (by decide), short 2 (by decide), short 1 (by decide), short 3 (by decide)]
    exact tableBalance p r
  | succ k ih =>
    change ((nextRows p r).map (completions (k+4) (some r))).sum +
      ((nextRows p r).map (completions (k+2) (some r))).sum +
      2*((nextRows p r).map (completions (k+1) (some r))).sum =
      4*((nextRows p r).map (completions (k+3) (some r))).sum
    exact sum_relation _ _ _ _ _ (ih (some r))

set_option maxRecDepth 8192 in
private lemma initial : a 0=0 ∧ a 1=0 ∧ a 2=0 ∧ a 3=2 ∧ a 4=8 := by decide +kernel

private lemma rec (k : ℕ) : a (k+4)+a (k+2)+2*a (k+1)=4*a (k+3) := by
  cases k with
  | zero => obtain ⟨_,h1,h2,h3,h4⟩ := initial; change a 4+a 2+2*a 1=4*a 3; omega
  | succ k =>
    exact sum_relation colors _ _ _ _ (fun d => rowRec k none (0,d))

private lemma series :
    (1-X)*(1-3*X-2*X^2)*(PowerSeries.mk (fun n => (a n : ℚ))) = 2*X^3 := by
  let F := PowerSeries.mk (fun n => (a n : ℚ))
  have h : F - C (4:ℚ)*(F*X) + (F*X)*X + C (2:ℚ)*(((F*X)*X)*X) = C (2:ℚ)*X^3 := by
    ext k
    by_cases hk : k ≤ 3
    · obtain ⟨z,o,t,th,_⟩ := initial
      interval_cases k <;> norm_num [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow,
        coeff_zero_eq_constantCoeff,z,o,t,th]
    · obtain ⟨j, rfl⟩ : ∃ j, k=j+4 := ⟨k-4,by omega⟩
      have hr : (a (j+4):ℚ)+(a (j+2):ℚ)+2*(a (j+1):ℚ)=4*(a (j+3):ℚ) := by
        exact_mod_cast rec j
      simp [F, coeff_C_mul, coeff_succ_mul_X, coeff_X_pow]
      linarith
  change (1-X)*(1-3*X-2*X^2)*F = _
  simp only [map_ofNat] at h
  linear_combination h

private lemma recTwo (k : ℕ) : a (k+3) = 3*a (k+2)+2*a (k+1)+2 := by
  induction k with
  | zero => obtain ⟨_,h1,h2,h3,_⟩ := initial; change a 3=3*a 2+2*a 1+2; omega
  | succ k =>
    have h := rec k
    change a (k+4)=3*a (k+3)+2*a (k+2)+2
    omega

private lemma powerRec (z : ℝ) (hz : z^2=3*z+2) (n : ℕ) :
    z^(n+2) = 3*z^(n+1)+2*z^n := by
  simp only [pow_succ]
  linear_combination z^n*hz

private lemma closedRec (n : ℕ) :
    closedValue (n+2)=3*closedValue (n+1)+2*closedValue n+2 := by
  let s := Real.sqrt 17
  have hs : s^2=17 := Real.sq_sqrt (by norm_num)
  have h₁ : ((3+s)/2)^2=3*((3+s)/2)+2 := by nlinarith
  have h₂ : ((3-s)/2)^2=3*((3-s)/2)+2 := by nlinarith
  unfold closedValue
  linear_combination ((5-s)/(4*s))*powerRec _ h₁ n - ((5+s)/(4*s))*powerRec _ h₂ n

private lemma closed (k : ℕ) : (a (k+1) : ℝ)=closedValue (k+1) := by
  have hs : (Real.sqrt 17)^2=17 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 17 ≠ 0 := by positivity
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [initial.2.1]
    unfold closedValue
    norm_num
    field_simp
    ring
  | one =>
    rw [initial.2.2.1]
    unfold closedValue
    norm_num
    field_simp
    nlinarith [congrArg (fun x : ℝ => x*Real.sqrt 17) hs]
  | more n h₀ h₁ =>
    have h : (a (n+3):ℝ)=3*(a (n+2):ℝ)+2*(a (n+1):ℝ)+2 := by exact_mod_cast recTwo n
    linarith [closedRec (n+1)]

end TernaryArrays

namespace Rows230

/-- The row above index `i`, the given one at the top. -/
def prevOf {k : ℕ} (above : Option Row) (v : Fin k → Row) (i : Fin k) : Option Row :=
  if h : 0 < i.val then some (v ⟨i.val - 1, by omega⟩) else above

/-- The row below index `i`, none at the bottom. -/
def nextOf {k : ℕ} (v : Fin k → Row) (i : Fin k) : Option Row :=
  if h : i.val + 1 < k then some (v ⟨i.val + 1, h⟩) else none

def OK {k : ℕ} (above : Option Row) (v : Fin k → Row) : Prop :=
  ∀ i : Fin k, legal (prevOf above v i) (v i) (nextOf v i) = true

lemma prev_zero {k : ℕ} (above : Option Row) (v : Fin (k + 1) → Row) :
    prevOf above v 0 = above := by
  simp [prevOf]

lemma next_zero {k : ℕ} (v : Fin (k + 2) → Row) :
    nextOf v 0 = some (v 1) := by
  simp [nextOf]

lemma cons_at {k : ℕ} (r : Row) (w : Fin (k + 1) → Row) (m : ℕ) (h1 : m + 1 < k + 2)
    (h2 : m < k + 1) : (Fin.cons r w : Fin (k + 2) → Row) ⟨m + 1, h1⟩ = w ⟨m, h2⟩ := by
  have e : (⟨m + 1, h1⟩ : Fin (k + 2)) = (⟨m, h2⟩ : Fin (k + 1)).succ := Fin.ext rfl
  rw [e, Fin.cons_succ]

lemma prev_succ {k : ℕ} (above : Option Row) (r : Row) (w : Fin (k + 1) → Row) (j : Fin (k + 1)) :
    prevOf above (Fin.cons r w) j.succ = prevOf (some r) w j := by
  rcases Nat.eq_zero_or_pos j.val with h | h
  · have : j = 0 := Fin.ext h
    subst this
    simp [prevOf]
  · simp only [prevOf, Fin.val_succ, dif_pos (by omega : 0 < j.val + 1), dif_pos h]
    have e : (⟨j.val + 1 - 1, by omega⟩ : Fin (k + 2)) = ⟨(j.val - 1) + 1, by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [e, cons_at r w (j.val - 1) (by omega) (by omega)]

lemma next_succ {k : ℕ} (r : Row) (w : Fin (k + 1) → Row) (j : Fin (k + 1)) :
    nextOf (Fin.cons r w) j.succ = nextOf w j := by
  by_cases h : j.val + 1 < k + 1
  · simp only [nextOf, Fin.val_succ, dif_pos (by omega : j.val + 1 + 1 < k + 2), dif_pos h]
    rw [cons_at r w (j.val + 1) (by omega) (by omega)]
  · simp only [nextOf, Fin.val_succ, dif_neg (by omega : ¬ j.val + 1 + 1 < k + 2), dif_neg h]

lemma ok_cons {k : ℕ} (above : Option Row) (r : Row) (w : Fin (k + 1) → Row) :
    OK above (Fin.cons r w) ↔ legal above r (some (w 0)) = true ∧ OK (some r) w := by
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · have h0 := h 0
      rw [prev_zero, next_zero, Fin.cons_zero] at h0
      have e1 : (Fin.cons r w : Fin (k + 2) → Row) 1 = w 0 := cons_at r w 0 (by omega) (by omega)
      rwa [e1] at h0
    · have hj := h j.succ
      rwa [prev_succ, next_succ, Fin.cons_succ] at hj
  · rintro ⟨h0, hrest⟩ i
    induction i using Fin.cases with
    | zero =>
      rw [prev_zero, next_zero, Fin.cons_zero]
      have e1 : (Fin.cons r w : Fin (k + 2) → Row) 1 = w 0 := cons_at r w 0 (by omega) (by omega)
      rwa [e1]
    | succ j =>
      rw [prev_succ, next_succ, Fin.cons_succ]
      exact hrest j

end Rows230

namespace Count230
open Rows230

lemma tail_zero {k : ℕ} (v : Fin (k + 2) → Row) : Fin.tail v 0 = v 1 := by
  have : ((0 : Fin (k + 1)).succ) = (1 : Fin (k + 2)) := by apply Fin.ext; simp
  simp only [Fin.tail, this]

lemma ok_tail {k : ℕ} (above : Option Row) (r : Row) (v : Fin (k + 2) → Row) (h0 : v 0 = r)
    (hv : OK above v) : legal above r (some (v 1)) = true ∧ OK (some r) (Fin.tail v) := by
  have hc : Fin.cons r (Fin.tail v) = v := by
    rw [← h0]; exact Fin.cons_self_tail v
  have h := (ok_cons above r (Fin.tail v)).mp (by rw [hc]; exact hv)
  rw [tail_zero] at h
  exact h

lemma card_fib (k : ℕ) (above : Option Row) (r s : Row) :
    Nat.card {v : Fin (k + 2) → Row // (v 0 = r ∧ OK above v) ∧ v 1 = s}
      = if legal above r (some s) = true then
          Nat.card {w : Fin (k + 1) → Row // w 0 = s ∧ OK (some r) w} else 0 := by
  by_cases h : legal above r (some s) = true
  · rw [if_pos h]
    refine Nat.card_congr ?_
    refine ⟨fun v => ⟨Fin.tail v.1, ?_, ?_⟩,
      fun w => ⟨Fin.cons r w.1, ⟨by simp, ?_⟩, ?_⟩, ?_, ?_⟩
    · rw [tail_zero]; exact (v.2).2
    · exact ((ok_tail above r v.1 (v.2).1.1 (v.2).1.2)).2
    · refine (ok_cons above r w.1).mpr ⟨?_, (w.2).2⟩
      rw [(w.2).1]; exact h
    · have e : (Fin.cons r w.1 : Fin (k + 2) → Row) 1 = w.1 0 := by
        have e0 : ((0 : Fin (k + 1)).succ) = (1 : Fin (k + 2)) := by apply Fin.ext; simp
        rw [← e0, Fin.cons_succ]
      rw [e, (w.2).1]
    · intro v
      apply Subtype.ext
      have hs := Fin.cons_self_tail v.1
      rw [(v.2).1.1] at hs
      exact hs
    · intro w
      apply Subtype.ext
      simp
  · rw [if_neg h]
    have : IsEmpty {v : Fin (k + 2) → Row // (v 0 = r ∧ OK above v) ∧ v 1 = s} := by
      constructor
      rintro ⟨v, ⟨h0, hv⟩, h1⟩
      exact h (h1 ▸ (ok_tail above r v h0 hv).1)
    exact Nat.card_of_isEmpty

lemma rows_mem : ∀ s : Row, s ∈ rows := by decide

lemma rows_nodup : rows.Nodup := by decide

lemma list_sum (p : Row → Bool) (g : Row → ℕ) :
    ((rows.filter p).map g).sum = ∑ s ∈ Finset.univ.filter (fun s => p s = true), g s := by
  classical
  rw [← List.sum_toFinset g (rows_nodup.filter p)]
  congr 1
  ext s
  simp [List.mem_filter, rows_mem s]

lemma count : ∀ (k : ℕ) (above : Option Row) (r : Row),
    completions k above r = Nat.card {v : Fin (k + 1) → Row // v 0 = r ∧ OK above v} := by
  intro k
  induction k with
  | zero =>
    intro above r
    have hOK : ∀ v : Fin 1 → Row, v 0 = r → (OK above v ↔ legal above r none = true) := by
      intro v hv
      constructor
      · intro h
        have h0 := h 0
        rw [prev_zero, hv] at h0
        simpa [nextOf] using h0
      · intro h i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        rw [prev_zero, hv]
        simpa [nextOf] using h
    by_cases h : legal above r none = true
    · rw [completions, if_pos h]
      symm
      rw [Nat.card_eq_one_iff_unique]
      constructor
      · constructor
        rintro ⟨v, hv0, -⟩ ⟨w, hw0, -⟩
        apply Subtype.ext
        funext i
        have hi : i = 0 := Fin.ext (by omega)
        subst hi
        show v 0 = w 0
        rw [hv0, hw0]
      · exact ⟨⟨fun _ => r, rfl, (hOK _ rfl).mpr h⟩⟩
    · rw [completions, if_neg h]
      symm
      have : IsEmpty {v : Fin 1 → Row // v 0 = r ∧ OK above v} := by
        constructor
        rintro ⟨v, hv0, hv⟩
        exact h ((hOK v hv0).mp hv)
      exact Nat.card_of_isEmpty
  | succ k ih =>
    intro above r
    classical
    rw [completions]
    have e1 : Nat.card {v : Fin (k + 2) → Row // v 0 = r ∧ OK above v}
        = ∑ s : Row, Nat.card {v : Fin (k + 2) → Row // (v 0 = r ∧ OK above v) ∧ v 1 = s} := by
      rw [← Nat.card_sigma]
      refine Nat.card_congr (((Equiv.sigmaFiberEquiv
        (fun v : {v : Fin (k + 2) → Row // v 0 = r ∧ OK above v} => v.1 1)).symm).trans ?_)
      exact Equiv.sigmaCongrRight fun s =>
        Equiv.subtypeSubtypeEquivSubtypeInter
          (fun v : Fin (k + 2) → Row => v 0 = r ∧ OK above v) (fun v => v 1 = s)
    rw [e1]
    simp only [card_fib]
    rw [nextRows, list_sum (fun s => legal above r (some s)) (completions k (some r))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro s _
    by_cases h : legal above r (some s) = true
    · rw [if_pos h, if_pos h, ih (some r) s]
    · rw [if_neg h, if_neg h]

end Count230

namespace Cells230
open Rows230 Count230

variable {n : ℕ}

/-- The rows of an array, as pairs. -/
def rowsOf (x : Fin n → Fin 2 → Color) : Fin n → Row := fun i => (x i 0, x i 1)

lemma prev_fst (x : Fin n → Fin 2 → Color) (i : Fin n) :
    (prevOf none (rowsOf x) i).map Prod.fst
      = if h : 0 < i.val then some (x ⟨i.val - 1, by omega⟩ 0) else none := by
  by_cases h : 0 < i.val <;> simp [prevOf, rowsOf, h]

lemma prev_snd (x : Fin n → Fin 2 → Color) (i : Fin n) :
    (prevOf none (rowsOf x) i).map Prod.snd
      = if h : 0 < i.val then some (x ⟨i.val - 1, by omega⟩ 1) else none := by
  by_cases h : 0 < i.val <;> simp [prevOf, rowsOf, h]

lemma next_fst (x : Fin n → Fin 2 → Color) (i : Fin n) :
    (nextOf (rowsOf x) i).map Prod.fst
      = if h : i.val + 1 < n then some (x ⟨i.val + 1, h⟩ 0) else none := by
  by_cases h : i.val + 1 < n <;> simp [nextOf, rowsOf, h]

lemma next_snd (x : Fin n → Fin 2 → Color) (i : Fin n) :
    (nextOf (rowsOf x) i).map Prod.snd
      = if h : i.val + 1 < n then some (x ⟨i.val + 1, h⟩ 1) else none := by
  by_cases h : i.val + 1 < n <;> simp [nextOf, rowsOf, h]

lemma exists_adj (x : Fin n → Fin 2 → Color) (i : Fin n) (j : Fin 2) (c : Color) :
    (∃ i' : Fin n, ((i' : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (i' : ℕ)) ∧ x i' j = c) ↔
      ((∃ h : 0 < i.val, x ⟨i.val - 1, by omega⟩ j = c) ∨
        (∃ h : i.val + 1 < n, x ⟨i.val + 1, h⟩ j = c)) := by
  constructor
  · rintro ⟨i', hi', hx⟩
    rcases hi' with h | h
    · refine Or.inl ⟨by omega, ?_⟩
      have : (⟨i.val - 1, by omega⟩ : Fin n) = i' := Fin.ext (by simp; omega)
      rw [this]; exact hx
    · refine Or.inr ⟨by omega, ?_⟩
      have : (⟨i.val + 1, by omega⟩ : Fin n) = i' := Fin.ext (by simp; omega)
      rw [this]; exact hx
  · rintro (⟨h, hx⟩ | ⟨h, hx⟩)
    · exact ⟨⟨i.val - 1, by omega⟩, Or.inl (by simp; omega), hx⟩
    · exact ⟨⟨i.val + 1, h⟩, Or.inr (by simp), hx⟩

lemma dite_some (p : Prop) [Decidable p] (f : p → Color) (c : Color) :
    (if h : p then some (f h) else none) = some c ↔ ∃ h : p, f h = c := by
  by_cases h : p <;> simp [h]

lemma ok_iff (x : Fin n → Fin 2 → Color) :
    OK none (rowsOf x) ↔
      ∀ (i : Fin n) (j : Fin 2),
        (∃ j' : Fin 2, j' ≠ j ∧ x i j' = x i j + 1) ∨
        (∃ i' : Fin n, ((i' : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (i' : ℕ)) ∧ x i' j = x i j + 1) := by
  have other : ∀ (y : Fin 2 → Color) (j : Fin 2) (c : Color),
      (∃ j' : Fin 2, j' ≠ j ∧ y j' = c) ↔ y (1 - j) = c := by
    intro y j c
    fin_cases j
    · constructor
      · rintro ⟨j', hj', hy⟩
        have : j' = 1 := by fin_cases j' <;> simp_all
        subst this; exact hy
      · intro hy; exact ⟨1, by decide, hy⟩
    · constructor
      · rintro ⟨j', hj', hy⟩
        have : j' = 0 := by fin_cases j' <;> simp_all
        subst this; exact hy
      · intro hy; exact ⟨0, by decide, hy⟩
  constructor
  · intro h i j
    have hi := h i
    rw [legal, Bool.and_eq_true, satisfied, satisfied] at hi
    obtain ⟨h1, h2⟩ := hi
    simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2
    have hj : j = 0 ∨ j = 1 := by
      fin_cases j
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl
    · rw [other (x i) 0 (x i 0 + 1), exists_adj x i 0 (x i 0 + 1)]
      rcases h1 with (e | e) | e
      · exact Or.inl (by simpa [rowsOf] using e)
      · exact Or.inr (Or.inl ((dite_some _ _ _).mp (by rw [← prev_fst x i]; exact e)))
      · exact Or.inr (Or.inr ((dite_some _ _ _).mp (by rw [← next_fst x i]; exact e)))
    · rw [other (x i) 1 (x i 1 + 1), exists_adj x i 1 (x i 1 + 1)]
      rcases h2 with (e | e) | e
      · exact Or.inl (by simpa [rowsOf] using e)
      · exact Or.inr (Or.inl ((dite_some _ _ _).mp (by rw [← prev_snd x i]; exact e)))
      · exact Or.inr (Or.inr ((dite_some _ _ _).mp (by rw [← next_snd x i]; exact e)))
  · intro h i
    rw [legal, Bool.and_eq_true, satisfied, satisfied]
    constructor
    · have hi := h i 0
      rw [other (x i) 0 (x i 0 + 1), exists_adj x i 0 (x i 0 + 1)] at hi
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hi with e | e | e
      · exact Or.inl (Or.inl (by simpa [rowsOf] using e))
      · exact Or.inl (Or.inr (by rw [prev_fst x i]; exact (dite_some _ _ _).mpr e))
      · exact Or.inr (by rw [next_fst x i]; exact (dite_some _ _ _).mpr e)
    · have hi := h i 1
      rw [other (x i) 1 (x i 1 + 1), exists_adj x i 1 (x i 1 + 1)] at hi
      simp only [Bool.or_eq_true, beq_iff_eq]
      rcases hi with e | e | e
      · exact Or.inl (Or.inl (by simpa [rowsOf] using e))
      · exact Or.inl (Or.inr (by rw [prev_snd x i]; exact (dite_some _ _ _).mpr e))
      · exact Or.inr (by rw [next_snd x i]; exact (dite_some _ _ _).mpr e)

end Cells230

namespace Final230
open Rows230 Count230 Cells230

lemma valid_iff {k : ℕ} (x : Fin (k + 1) → Fin 2 → Color) :
    Valid x ↔ (rowsOf x 0).1 = 0 ∧ OK none (rowsOf x) := by
  rw [Valid, ok_iff x]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 (by omega), h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun h => ?_⟩
    have : (⟨0, h⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
    rw [this]
    exact h1

/-- A row of two colors, as a function on the two columns. -/
def colEquiv : (Fin 2 → Color) ≃ Row where
  toFun y := (y 0, y 1)
  invFun p := ![p.1, p.2]
  left_inv y := by funext j; fin_cases j <;> rfl
  right_inv p := rfl

def arrEquiv (n : ℕ) : (Fin n → Fin 2 → Color) ≃ (Fin n → Row) :=
  Equiv.piCongrRight fun _ => colEquiv

lemma colors_mem : ∀ d : Color, d ∈ colors := by decide

lemma colors_nodup : colors.Nodup := by decide

lemma colors_sum (g : Color → ℕ) : (colors.map g).sum = ∑ d : Color, g d := by
  classical
  have hu : colors.toFinset = (Finset.univ : Finset Color) := by
    ext d
    simp [colors_mem d]
  rw [← List.sum_toFinset g colors_nodup, hu]

theorem card_arrays (k : ℕ) :
    {x : Fin (k + 1) → Fin 2 → Color | Valid x}.ncard = a (k + 1) := by
  classical
  have e0 : {x : Fin (k + 1) → Fin 2 → Color | Valid x}.ncard
      = Nat.card {x : Fin (k + 1) → Fin 2 → Color // Valid x} :=
    (Nat.card_coe_set_eq _).symm
  rw [e0]
  have e1 : Nat.card {x : Fin (k + 1) → Fin 2 → Color // Valid x}
      = Nat.card {v : Fin (k + 1) → Row // (v 0).1 = 0 ∧ OK none v} :=
    Nat.card_congr ((arrEquiv (k + 1)).subtypeEquiv (fun x => valid_iff x))
  have e2 : Nat.card {v : Fin (k + 1) → Row // (v 0).1 = 0 ∧ OK none v}
      = ∑ d : Color, Nat.card {v : Fin (k + 1) → Row // ((v 0).1 = 0 ∧ OK none v) ∧ (v 0).2 = d} := by
    rw [← Nat.card_sigma]
    refine Nat.card_congr (((Equiv.sigmaFiberEquiv
      (fun v : {v : Fin (k + 1) → Row // (v 0).1 = 0 ∧ OK none v} => (v.1 0).2)).symm).trans ?_)
    exact Equiv.sigmaCongrRight fun d =>
      Equiv.subtypeSubtypeEquivSubtypeInter
        (fun v : Fin (k + 1) → Row => (v 0).1 = 0 ∧ OK none v) (fun v => (v 0).2 = d)
  have e3 : ∀ d : Color,
      Nat.card {v : Fin (k + 1) → Row // ((v 0).1 = 0 ∧ OK none v) ∧ (v 0).2 = d}
        = Nat.card {v : Fin (k + 1) → Row // v 0 = (0, d) ∧ OK none v} := by
    intro d
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Prod.ext h1 h3, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by rw [h1], h2⟩, by rw [h1]⟩
  rw [e1, e2, Finset.sum_congr rfl (fun d _ => e3 d), a, colors_sum]
  exact Finset.sum_congr rfl (fun d _ => (count k none (0, d)).symm)

end Final230


theorem OMA.solution : type_of% @OMA.S_oeis_a230269_c2.main :=
  ⟨TernaryArrays.rec, TernaryArrays.series, TernaryArrays.closed, fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact Final230.card_arrays k⟩
