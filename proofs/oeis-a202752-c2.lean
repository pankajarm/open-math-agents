import OMAStatements.S_oeis_a202752_c2
import Mathlib

/-
Route. `ht r` is the row of heights 0, firstHeight r, secondHeight r, thirdHeight r of a code
`r : Row`; every admissible row of an array is `ht r` for exactly one code (`ht_inj`, `ht_surj`),
and `follows r s` says that row `ht s` may stand below row `ht r` (`follows_iff`). So the arrays
of `m + 1` rows are the images of the code lists that start at the zero code and in which each
code follows the one before (`arrays_eq`). Splitting off the first code (Fin.cons), the number of
such lists from a code `r` is the entry at `r` of the transfer matrix power applied to the all-ones
vector (`P_eq`), which gives `a (m + 1)`. The g.f. and recurrence are the former edition's proof
(proofs/oeis-a202752.lean as on upstream main: first proof by @roshanasingh4, PR 25616, edited by
@romechenko, PR 42453, and @joce, PR 123615), copied with credit and the namespace renamed.
-/

namespace OMA.P_oeis_a202752_c2

open OMA.S_oeis_a202752_c2
open Matrix PowerSeries
open scoped PowerSeries

/-- The row of heights coded by `r`. -/
def ht (r : Row) : Fin 4 → ℕ := ![0, firstHeight r, secondHeight r, thirdHeight r]

lemma ht_inj : Function.Injective ht := by
  intro r s h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [ht, Matrix.cons_val_one, Matrix.head_cons] at h1
  revert r s
  decide

lemma ht_row (r : Row) : ht r 0 = 0 ∧
    ∀ j : Fin 3, ht r j.succ = ht r j.castSucc ∨ ht r j.succ = ht r j.castSucc + 1 := by
  revert r
  decide

lemma ht_zero : ht 0 = fun _ => 0 := by
  funext j
  fin_cases j <;> decide

lemma follows_iff (r s : Row) :
    follows r s ↔ ∀ j : Fin 4, ht s j = ht r j ∨ ht s j = ht r j + 1 := by
  revert r s
  decide

lemma ht_surj (x : Fin 4 → ℕ) (h0 : x 0 = 0)
    (h : ∀ j : Fin 3, x j.succ = x j.castSucc ∨ x j.succ = x j.castSucc + 1) :
    ∃ r : Row, ht r = x := by
  have e1 := h 0
  have e2 := h 1
  have e3 := h 2
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_one_eq_two,
    Fin.castSucc_one] at e1 e2 e3
  have e3' : x 3 = x 2 ∨ x 3 = x 2 + 1 := e3
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext j; fin_cases j <;> rfl
  rw [hx]
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3' with e3 | e3 <;>
    simp only [e3, e2, e1, h0]
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩

/-- Each code follows the one before. -/
abbrev chain {n : ℕ} (c : Fin (n + 1) → Row) : Prop :=
  ∀ i : Fin n, follows (c i.castSucc) (c i.succ)

/-- The code lists of length `m + 1` from the zero code. -/
def S (m : ℕ) : Finset (Fin (m + 1) → Row) :=
  Finset.univ.filter (fun c => c 0 = 0 ∧ chain c)

/-- Decode a code list into an array. -/
def dec {m : ℕ} (c : Fin (m + 1) → Row) : Fin (m + 1) → Fin 4 → ℕ := fun i => ht (c i)

lemma dec_inj (m : ℕ) : Function.Injective (@dec m) := by
  intro c d h
  funext i
  exact ht_inj (congrFun h i)

lemma arrays_eq (m : ℕ) : incArrays (m + 1) = dec '' (S m : Set (Fin (m + 1) → Row)) := by
  ext M
  constructor
  · rintro ⟨hrow, hcol⟩
    choose c hc using fun i => ht_surj (M i) (hrow i).1 (hrow i).2
    refine ⟨c, ?_, funext hc⟩
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨ht_inj ?_, fun i => ?_⟩
    · rw [hc, ht_zero]
      funext j
      exact (hcol j).1 0 rfl
    · rw [follows_iff, hc, hc]
      intro j
      exact (hcol j).2 i.castSucc i.succ (by simp)
  · rintro ⟨c, hc, rfl⟩
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc
    obtain ⟨h0, hch⟩ := hc
    refine ⟨fun i => ht_row (c i), fun j => ⟨fun i hi => ?_, fun i i' hii' => ?_⟩⟩
    · have : i = 0 := Fin.ext hi
      subst this
      simp only [dec, h0, ht_zero]
    · have hi : (i : ℕ) < m := by omega
      have e1 : i = (⟨i, hi⟩ : Fin m).castSucc := rfl
      have e2 : i' = (⟨i, hi⟩ : Fin m).succ := Fin.ext (by simp [hii'])
      rw [e1, e2]
      exact (follows_iff _ _).1 (hch ⟨i, hi⟩) j

lemma chain_cons {n : ℕ} (r : Row) (g : Fin (n + 1) → Row) :
    chain (Fin.cons r g : Fin (n + 2) → Row) ↔ follows r (g 0) ∧ chain g := by
  simp only [chain]
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_succ]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨by simpa using h0, fun i => h i⟩
  · rintro ⟨h0, h⟩
    exact ⟨by simpa using h0, fun i => h i⟩

lemma sum_cons {β : Type*} [Fintype β] (n : ℕ) (f : (Fin (n + 1) → β) → ℕ) :
    ∑ x, f x = ∑ r : β, ∑ y : Fin n → β, f (Fin.cons r y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ (fun _ => rfl)).symm

/-- Code lists of length `n + 1` starting with `r`. -/
def P (n : ℕ) (r : Row) : ℕ :=
  ∑ g : Fin n → Row, if chain (Fin.cons r g : Fin (n + 1) → Row) then 1 else 0

lemma P_eq (n : ℕ) (r : Row) : (P n r : ℤ) = ((transition ^ n) *ᵥ (fun _ => 1)) r := by
  induction n generalizing r with
  | zero =>
    simp [P]
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    simp only [mulVec, dotProduct] at ih ⊢
    rw [P, sum_cons]
    push_cast
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← ih s, P, transition]
    by_cases h : follows r s
    · simp only [h, if_true, one_mul]
      push_cast
      refine Finset.sum_congr rfl (fun g _ => ?_)
      simp only [chain_cons, Fin.cons_zero, h, true_and]
    · simp only [h, if_false, zero_mul]
      refine Finset.sum_eq_zero (fun g _ => ?_)
      simp [chain_cons, h]

lemma count_eq (m : ℕ) : ((incArrays (m + 1)).ncard : ℤ) = a (m + 1) := by
  rw [arrays_eq, Set.ncard_image_of_injective _ (dec_inj m), Set.ncard_coe_finset]
  have h1 : (S m).card = P m 0 := by
    rw [S, Finset.card_filter, sum_cons, Finset.sum_eq_single (0 : Row)]
    · simp only [Fin.cons_zero, true_and]
      rfl
    · intro r _ hr
      refine Finset.sum_eq_zero (fun g _ => ?_)
      simp [hr]
    · simp
  rw [h1, P_eq]
  simp [a, mulVec, dotProduct]

private def v (n : ℕ) : Row → ℤ := (transition ^ n) *ᵥ (fun _ => 1)

private theorem step (n : ℕ) : v (n+1) = transition *ᵥ v n := by
  simp only [v, pow_succ', mulVec_mulVec]

private theorem value (n : ℕ) : a (n+1) = v n 0 := by
  simp [a, v, Matrix.mulVec, dotProduct]

private def initial : Fin 8 → Row → ℤ :=
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![4, 5, 5, 4, 3, 3, 2, 1],
    ![17, 20, 17, 10, 8, 6, 3, 1],
    ![62, 61, 44, 20, 17, 10, 4, 1],
    ![184, 152, 95, 35, 31, 15, 5, 1],
    ![462, 328, 181, 56, 51, 21, 6, 1],
    ![1022, 637, 315, 84, 78, 28, 7, 1],
    ![2052, 1142, 512, 120, 113, 36, 8, 1]]

private theorem initial_step :
    ∀ k : Fin 7, ∀ i : Row,
      initial k.succ i = (transition *ᵥ initial k.castSucc) i := by
  decide +kernel

private theorem initial_eq (k : Fin 8) : v k.val = initial k := by
  induction k using Fin.induction with
  | zero =>
    funext i
    simp only [v, Fin.val_zero, pow_zero, one_mulVec]
    fin_cases i <;> rfl
  | succ k ih =>
    rw [Fin.val_succ, step]
    change transition *ᵥ v k.castSucc.val = initial k.succ
    conv_lhs => rw [ih]
    exact funext fun i => (initial_step k i).symm

private theorem initialNat (n : ℕ) (hn : n < 8) : v n = initial ⟨n, hn⟩ :=
  initial_eq ⟨n, hn⟩

private theorem differences (n : ℕ) :
    v (n+7) = (7:ℕ) • v (n+6) - (21:ℕ) • v (n+5) + (35:ℕ) • v (n+4)
      - (35:ℕ) • v (n+3) + (21:ℕ) • v (n+2) - (7:ℕ) • v (n+1) + v n := by
  induction n with
  | zero =>
    simp (disch := decide) only [Nat.zero_add, initialNat]
    exact funext ((by decide +kernel) : ∀ i : Row, _ )
  | succ n ih =>
    apply Eq.trans (step (n+7))
    conv_lhs => rw [ih]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, ← step]

private theorem recurrence (n : ℕ) (hn : 7 < n) :
    a n = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+21*a (n-5)-7*a (n-6)+a (n-7) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+8 := ⟨n-8,by omega⟩
  simpa [value, nsmul_eq_mul] using congrFun (differences m) 0

private theorem generating :
    (((1-X)^7 : ℤ⟦X⟧) * mk a = X*(1-3*X+10*X^2-8*X^3+2*X^4)) := by
  let S := mk a
  change _ * S = _
  have lhs : (1-X)^7 * S = S - (7:ℕ) • (S*X^1) + (21:ℕ) • (S*X^2) -
      (35:ℕ) • (S*X^3) + (35:ℕ) • (S*X^4) - (21:ℕ) • (S*X^5) +
      (7:ℕ) • (S*X^6) - S*X^7 := by simp only [nsmul_eq_mul]; ring
  have rhs : (X*(1-3*X+10*X^2-8*X^3+2*X^4) : ℤ⟦X⟧) =
      X^1 - (3:ℕ) • X^2 + (10:ℕ) • X^3 - (8:ℕ) • X^4 + (2:ℕ) • X^5 := by
    simp only [nsmul_eq_mul]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,S,coeff_mk]
  by_cases hn : 7 < n
  · have h := recurrence n hn
    simp (disch := omega) only [if_pos, if_neg, nsmul_eq_mul]
    omega
  · interval_cases n <;> simp (disch := decide) only [show a 0 = 0 from rfl, value, initialNat] <;>
      decide +kernel

end OMA.P_oeis_a202752_c2

open OMA.S_oeis_a202752_c2 OMA.P_oeis_a202752_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a202752_c2.main := by
  -- the count (new); the g.f. and recurrence as in the former edition's proof
  refine ⟨fun n hn => ?_, generating, recurrence⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact count_eq m
