import OMAStatements.S_oeis_a224671_c2
import Mathlib

/-
Route. A generic count of words whose consecutive letters are related (ChainCount): the number
of such words of length n + 1 starting at s obeys the transfer recursion. For rows of the
matrix, the relation is the former edition's compatibility test, equivalent to the idempotence
of the three 2 X 2 subblocks between the two rows, so the number of matrices is the former
edition's completion count; its proof of the three formulas (copied, credited) transfers.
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

end ChainCount

/-! The former edition's definitions (statement by @xor2k) and its merged proof
(proofs/oeis-a224671.lean), copied word for word apart from the namespace, the dropped
two prefixes on its lemmas (a visibility keyword and a recursion-depth option, neither needed) and
the name of its final theorem. -/
namespace A224671P

/-- A row of the matrix: four entries in `0..2`. -/
abbrev Row := Fin 4 → Fin 3

/-- The entries of the matrix equation `A^2 = A` for `A = [[a, b], [c, d]]` over the integers. -/
def idempotent (a b c d : ℕ) : Bool :=
  decide (a*a+b*c=a ∧ a*b+b*d=b ∧ c*a+d*c=c ∧ c*b+d*d=d)

/-- Row `s` may follow row `r`: every `2 X 2` subblock formed by columns `j, j+1` of the two rows
is idempotent. -/
def compatible (r s : Row) : Bool :=
  decide (∀ j : Fin 3, idempotent (r j.castSucc) (r j.succ) (s j.castSucc) (s j.succ) = true)

/-- Number of ways to append `n` further rows below the row `r`. -/
def completions : ℕ → Row → ℕ
  | 0, _ => 1
  | n+1, r => ∑ s : Row, if compatible r s then completions n s else 0

/-- `A224671(n)`: the number of `(n+1) X 4` matrices with entries `0..2` and all `2 X 2`
subblocks idempotent. -/
def term (n : ℕ) : ℕ := ∑ r, completions n r

/-- The ordinary generating series `∑_{n ≥ 1} a(n) x^n` (offset 1, so the constant term is 0). -/
noncomputable def series : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then 0 else term n)

end A224671P

open PowerSeries

namespace IdempotentRows4

open A224671P

theorem completion_base : ∀ r : Row,
    completions 7 r + 5 * completions 5 r + completions 2 r =
      4 * completions 6 r + completions 4 r + 2 * completions 3 r := by
  decide +kernel

theorem completion_rec (k : ℕ) (r : Row) :
    completions (k+7) r + 5 * completions (k+5) r + completions (k+2) r =
      4 * completions (k+6) r + completions (k+4) r + 2 * completions (k+3) r := by
  induction k generalizing r with
  | zero => exact completion_base r
  | succ k ih =>
    have advance (n : ℕ) : completions (n+1) r =
        ∑ s : Row, if compatible r s then completions n s else 0 := rfl
    rw [show k+1+7=k+7+1 by omega, show k+1+5=k+5+1 by omega, show k+1+2=k+2+1 by omega,
      show k+1+6=k+6+1 by omega, show k+1+4=k+4+1 by omega, show k+1+3=k+3+1 by omega,
      advance (k+7), advance (k+5), advance (k+2), advance (k+6), advance (k+4), advance (k+3)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp [ih]

theorem term_rec (k : ℕ) :
    term (k+7) + 5 * term (k+5) + term (k+2) = 4 * term (k+6) + term (k+4) + 2 * term (k+3) := by
  unfold term
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => completion_rec k r

theorem term_vals :
    term 1 = 41 ∧ term 2 = 76 ∧ term 3 = 108 ∧ term 4 = 170 ∧ term 5 = 257 ∧ term 6 = 398 := by
  decide +kernel

/-- The Fibonacci-type part of the closed form. -/
def G : ℕ → ℤ
  | 0 => 29
  | 1 => 24
  | n+2 => G (n+1) + G n

noncomputable def F (n : ℕ) : ℝ :=
  ((1 - Real.sqrt 5)^n * (-19 + 29 * Real.sqrt 5) +
    (1 + Real.sqrt 5)^n * (19 + 29 * Real.sqrt 5)) / (2^(n+1) * Real.sqrt 5)

theorem F_eq_G (n : ℕ) : F n = G n := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero | one =>
    simp only [F, G]
    field_simp
    push_cast
    ring
  | more n ih₀ ih₁ =>
    have e : F (n+2) = F (n+1) + F n := by
      simp only [F]
      have hm : (1 - Real.sqrt 5)^2 = 2 * (1 - Real.sqrt 5) + 4 := by linear_combination hs
      have hp : (1 + Real.sqrt 5)^2 = 2 * (1 + Real.sqrt 5) + 4 := by linear_combination hs
      rw [pow_add (1 - Real.sqrt 5) n 2, pow_add (1 + Real.sqrt 5) n 2, hm, hp]
      field_simp
      ring
    rw [e, ih₀, ih₁]
    simp only [G]
    push_cast
    ring

theorem term_closed (n : ℕ) (hn : 1 < n) :
    (term n : ℝ) = 5 + 4 * (1 + n) + (1 + n) * (2 + n) / 2 + G n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h6 : n ≤ 6
    · obtain ⟨t1, t2, t3, t4, t5, t6⟩ := term_vals
      interval_cases n <;> simp [t2, t3, t4, t5, t6, G] <;> norm_num
    · have r := term_rec (n-7)
      rw [show n-7+7=n by omega, show n-7+5=n-2 by omega, show n-7+2=n-5 by omega,
        show n-7+6=n-1 by omega, show n-7+4=n-3 by omega, show n-7+3=n-4 by omega] at r
      have r' : (term n : ℝ) + 5 * term (n-2) + term (n-5) =
          4 * term (n-1) + term (n-3) + 2 * term (n-4) := by exact_mod_cast r
      rw [ih (n-1) (by omega) (by omega), ih (n-2) (by omega) (by omega),
        ih (n-3) (by omega) (by omega), ih (n-4) (by omega) (by omega),
        ih (n-5) (by omega) (by omega)] at r'
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n-5, by omega⟩
      rw [show m+5-1 = m+4 by omega, show m+5-2 = m+3 by omega, show m+5-3 = m+2 by omega,
        show m+5-4 = m+1 by omega, show m+5-5 = m by omega] at r'
      have g (k : ℕ) : (G (k+2) : ℝ) = G (k+1) + G k := by simp [G]
      push_cast at r' ⊢
      linear_combination r' - g (m+3) + 3 * g (m+2) - 3 * g (m+1) + g m

theorem generating :
    ((1 - X)^3 * (1 - X - X^2)) * series =
      X * (41 - 88*X + 9*X^2 + 77*X^3 - 41*X^4 + X^5) := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := term_vals
  have L : ((1 - X)^3 * (1 - X - X^2)) * series =
      series - 4 * (X^1 * series) + 5 * (X^2 * series) - X^3 * series - 2 * (X^4 * series) +
        X^5 * series := by ring
  have R : (X : PowerSeries ℚ) * (41 - 88*X + 9*X^2 + 77*X^3 - 41*X^4 + X^5) =
      C (41:ℚ) * X^1 - C (88:ℚ) * X^2 + C (9:ℚ) * X^3 + C (77:ℚ) * X^4 - C (41:ℚ) * X^5 +
        C (1:ℚ) * X^6 := by
    simp only [map_ofNat, map_one]
    ring
  rw [L, R]
  ext n
  simp only [map_add, map_sub, coeff_X_pow_mul', series, coeff_mk,
    show ∀ f : PowerSeries ℚ, (4 : PowerSeries ℚ) * f = C (4:ℚ) * f from fun f => by
      rw [map_ofNat],
    show ∀ f : PowerSeries ℚ, (5 : PowerSeries ℚ) * f = C (5:ℚ) * f from fun f => by
      rw [map_ofNat],
    show ∀ f : PowerSeries ℚ, (2 : PowerSeries ℚ) * f = C (2:ℚ) * f from fun f => by
      rw [map_ofNat], coeff_C_mul]
  by_cases h : n ≤ 6
  · interval_cases n <;> simp [t1, t2, t3, t4, t5, t6, coeff_X] <;> norm_num
  · rw [if_neg (by omega : n ≠ 0), if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n),
      if_pos (by omega : 3 ≤ n), if_pos (by omega : 4 ≤ n), if_pos (by omega : 5 ≤ n),
      if_neg (by omega : n-1 ≠ 0), if_neg (by omega : n-2 ≠ 0), if_neg (by omega : n-3 ≠ 0),
      if_neg (by omega : n-4 ≠ 0), if_neg (by omega : n-5 ≠ 0)]
    simp only [coeff_X_pow, if_neg (by omega : n ≠ 1), if_neg (by omega : n ≠ 2),
      if_neg (by omega : n ≠ 3), if_neg (by omega : n ≠ 4), if_neg (by omega : n ≠ 5),
      if_neg (by omega : n ≠ 6), mul_zero, add_zero, sub_zero]
    have r := term_rec (n-7)
    rw [show n-7+7=n by omega, show n-7+5=n-2 by omega, show n-7+2=n-5 by omega,
      show n-7+6=n-1 by omega, show n-7+4=n-3 by omega, show n-7+3=n-4 by omega] at r
    have r' : (term n : ℚ) + 5 * term (n-2) + term (n-5) =
        4 * term (n-1) + term (n-3) + 2 * term (n-4) := by exact_mod_cast r
    linarith

theorem recurrence (n : ℕ) (hn : 6 < n) :
    (term n : ℤ) = 4 * term (n-1) - 5 * term (n-2) + term (n-3) + 2 * term (n-4) - term (n-5) := by
  have r := term_rec (n-7)
  rw [show n-7+7=n by omega, show n-7+5=n-2 by omega, show n-7+2=n-5 by omega,
    show n-7+6=n-1 by omega, show n-7+4=n-3 by omega, show n-7+3=n-4 by omega] at r
  have r' : (term n : ℤ) + 5 * term (n-2) + term (n-5) =
      4 * term (n-1) + term (n-3) + 2 * term (n-4) := by exact_mod_cast r
  linarith

end IdempotentRows4

open PowerSeries in
theorem A224671P.former :
    ((1 - X)^3 * (1 - X - X^2)) * series =
      X * (41 - 88*X + 9*X^2 + 77*X^3 - 41*X^4 + X^5) ∧
    (∀ n : ℕ, 1 < n → (term n : ℝ) =
      5 + ((1 - Real.sqrt 5)^n * (-19 + 29 * Real.sqrt 5) +
          (1 + Real.sqrt 5)^n * (19 + 29 * Real.sqrt 5)) / (2^(n+1) * Real.sqrt 5) +
        4 * (1 + n) + (1 + n) * (2 + n) / 2) ∧
    (∀ n : ℕ, 6 < n → (term n : ℤ) =
      4 * term (n-1) - 5 * term (n-2) + term (n-3) + 2 * term (n-4) - term (n-5)) := by
  refine ⟨IdempotentRows4.generating, ?_, IdempotentRows4.recurrence⟩
  intro n hn
  rw [IdempotentRows4.term_closed n hn]
  have h := IdempotentRows4.F_eq_G n
  simp only [IdempotentRows4.F] at h
  rw [← h]
  ring


/-! The number of matrices equals the former edition's completion count. -/
namespace A224671L

open ChainCount

/-- Row `s` may follow row `r`. -/
def Comp (r s : A224671P.Row) : Prop := A224671P.compatible r s = true

instance : DecidableRel Comp := fun r s => by unfold Comp; infer_instance

theorem idem_iff (x y z w : ℤ) :
    IsIdempotentElem !![x, y; z, w] ↔
      x*x+y*z=x ∧ x*y+y*w=y ∧ z*x+w*z=z ∧ z*y+w*w=w := by
  unfold IsIdempotentElem
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem idem_fin (x y z w : Fin 3) :
    IsIdempotentElem !![(x.val : ℤ), (y.val : ℤ); (z.val : ℤ), (w.val : ℤ)] ↔
      A224671P.idempotent x.val y.val z.val w.val = true := by
  rw [idem_iff]
  simp only [A224671P.idempotent, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

theorem rows_iff (r s : A224671P.Row) :
    (∀ j j' : Fin 4, j'.val = j.val + 1 →
      IsIdempotentElem !![((r j).val : ℤ), ((r j').val : ℤ); ((s j).val : ℤ), ((s j').val : ℤ)])
      ↔ Comp r s := by
  simp only [Comp, A224671P.compatible, decide_eq_true_eq]
  constructor
  · intro h j
    exact (idem_fin _ _ _ _).1 (h j.castSucc j.succ (by simp))
  · intro h j j' hj
    have hj3 : j.val < 3 := by omega
    have e1 : (⟨j.val, hj3⟩ : Fin 3).castSucc = j := Fin.ext rfl
    have e2 : (⟨j.val, hj3⟩ : Fin 3).succ = j' := Fin.ext (by simp [hj])
    have := h ⟨j.val, hj3⟩
    rw [e1, e2] at this
    exact (idem_fin _ _ _ _).2 this

theorem completions_eq (n : ℕ) (r : A224671P.Row) :
    (A224671P.completions n r : ℤ) = f Comp n r := by
  induction n generalizing r with
  | zero => simp [A224671P.completions, f_zero]
  | succ n ih =>
    rw [f_succ]
    simp only [A224671P.completions]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : A224671P.compatible r s = true
    · simp [h, Comp, ih]
    · simp [h, Comp]

theorem a_eq (n : ℕ) : OMA.S_oeis_a224671_c2.a n = A224671P.term n := by
  have e : {M : Fin (n + 1) → Fin 4 → Fin 3 // ∀ i i' : Fin (n + 1), i'.val = i.val + 1 →
      ∀ j j' : Fin 4, j'.val = j.val + 1 →
        IsIdempotentElem !![((M i j).val : ℤ), ((M i j').val : ℤ); ((M i' j).val : ℤ),
          ((M i' j').val : ℤ)]} = {M : Fin (n + 1) → A224671P.Row // Chain Comp M} := by
    congr 1
    funext M
    apply propext
    exact forall_congr' fun i => forall_congr' fun i' => imp_congr_right fun _ => rows_iff _ _
  have h := card_eq_sum Comp (n := n + 1)
  have h2 : (OMA.S_oeis_a224671_c2.a n : ℤ) = A224671P.term n := by
    unfold OMA.S_oeis_a224671_c2.a
    rw [e, h, total]
    simp only [A224671P.term]
    push_cast
    exact Finset.sum_congr rfl fun r _ => (completions_eq n r).symm
  exact_mod_cast h2

end A224671L

theorem OMA.solution : type_of% @OMA.S_oeis_a224671_c2.main := by
  have h : OMA.S_oeis_a224671_c2.a = A224671P.term := funext A224671L.a_eq
  have hs : OMA.S_oeis_a224671_c2.series = A224671P.series := by
    unfold OMA.S_oeis_a224671_c2.series A224671P.series
    rw [h]
  rw [hs, h]
  exact A224671P.former
