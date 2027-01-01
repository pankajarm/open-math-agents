import OMAStatements.S_oeis_a181270_c2
import Mathlib

namespace A181270C2Proof

open OMA.S_oeis_a181270_c2 Matrix

abbrev V (n : ℕ) := Fin n → ZMod 2

private theorem rowLt_cons {n : ℕ} (u v : ZMod 2) (x y : V n) :
    RowLt (vecCons u x : V (n+1)) (vecCons v y) ↔ (u = 0 ∧ v = 1) ∨ (u = v ∧ RowLt x y) := by
  constructor
  · rintro ⟨i, hi, h0, h1⟩
    cases i using Fin.cases with
    | zero => left; exact ⟨by simpa using h0, by simpa using h1⟩
    | succ i =>
      right
      refine ⟨by simpa using hi 0 (Fin.succ_pos i), i, fun j hj => ?_, by simpa using h0,
        by simpa using h1⟩
      simpa using hi j.succ (Fin.succ_lt_succ_iff.mpr hj)
  · rintro (⟨hu, hv⟩ | ⟨huv, i, hi, h0, h1⟩)
    · exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), by simpa using hu, by simpa using hv⟩
    · refine ⟨i.succ, fun j hj => ?_, by simpa using h0, by simpa using h1⟩
      cases j using Fin.cases with
      | zero => simpa using huv
      | succ j => simpa using hi j (Fin.succ_lt_succ_iff.mp hj)

private theorem rowLt_zero (x y : V 0) : ¬ RowLt x y := by
  rintro ⟨i, -⟩
  exact i.elim0

private theorem rowLt_two (a b c : ZMod 2) :
    RowLt ![a, b] ![b, c] ↔ (a = 0 ∧ b = 1) ∨ (a = b ∧ b = 0 ∧ c = 1) := by
  have h := rowLt_cons (n := 1) a b ![b] ![c]
  have h1 := rowLt_cons (n := 0) b c ![] ![]
  have h2 : ¬ RowLt (![] : V 0) ![] := rowLt_zero _ _
  rw [h, h1]
  tauto

/-- `Cond a b c`: the Gram rows `(a, b)` and `(b, c)` are in strictly increasing order. -/
private def Cond (a b c : ZMod 2) : Prop := (a = 0 ∧ b = 1) ∨ (a = b ∧ b = 0 ∧ c = 1)

private instance (a b c : ZMod 2) : Decidable (Cond a b c) := by unfold Cond; infer_instance

private instance {m : ℕ} (x y : Fin m → ZMod 2) : Decidable (RowLt x y) := by
  unfold RowLt; infer_instance

private theorem sum_cons {n : ℕ} (f : V (n+1) → ℤ) :
    ∑ x : V (n+1), f x = ∑ x : V n, (f (vecCons 0 x) + f (vecCons 1 x)) := by
  rw [← (Fin.consEquiv (fun _ => ZMod 2)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_add_distrib]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  rw [Finset.sum_pair (by decide)]
  rfl

/-- Count of pairs of rows after the row order is settled, with Gram state `(a, b, c)`. -/
private def A (n : ℕ) (a b c : ZMod 2) : ℤ :=
  ∑ x : V n, ∑ y : V n,
    if Cond (a + x ⬝ᵥ x) (b + x ⬝ᵥ y) (c + y ⬝ᵥ y) then 1 else 0

/-- Count of pairs of rows, in strictly increasing order, whose equal prefix had Gram bit `p`. -/
private def B (n : ℕ) (p : ZMod 2) : ℤ :=
  ∑ x : V n, ∑ y : V n,
    if RowLt x y ∧ Cond (p + x ⬝ᵥ x) (p + x ⬝ᵥ y) (p + y ⬝ᵥ y) then 1 else 0

private def z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem z_not (b : Bool) : z (!b) = z b + 1 := by cases b <;> decide

private theorem A_zero (a b c : ZMod 2) : A 0 a b c = if Cond a b c then 1 else 0 := by
  simp [A]

private theorem A_succ (n : ℕ) (a b c : ZMod 2) :
    A (n+1) a b c = A n a b c + A n a b (c+1) + A n (a+1) b c + A n (a+1) (b+1) (c+1) := by
  unfold A
  simp only [sum_cons, Finset.sum_add_distrib, Matrix.cons_dotProduct_cons, mul_zero,
    mul_one, zero_add, ← add_assoc]
  abel

private theorem A_eq (n : ℕ) : ∀ a b c : Bool, afterFirst n a b c = A n (z a) (z b) (z c) := by
  induction n with
  | zero =>
    intro a b c
    rw [A_zero]
    cases a <;> cases b <;> cases c <;> decide
  | succ n ih =>
    intro a b c
    rw [A_succ, afterFirst, ih, ih, ih, ih, z_not, z_not, z_not]

private theorem B_zero (p : ZMod 2) : B 0 p = 0 := by
  simp [B, rowLt_zero]

private theorem B_succ (n : ℕ) (p : ZMod 2) :
    B (n+1) p = B n p + A n p p (p+1) + B n (p+1) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  unfold A B
  simp only [sum_cons, Finset.sum_add_distrib, Matrix.cons_dotProduct_cons, rowLt_cons, mul_zero,
    mul_one, zero_add, ← add_assoc, h01, h10, and_false, false_and, false_or, or_false, and_true,
    true_and, if_false, Finset.sum_const_zero, add_zero]

private theorem B_eq (n : ℕ) : ∀ p : Bool, beforeFirst n p = B n (z p) := by
  induction n with
  | zero => intro p; rw [B_zero]; rfl
  | succ n ih =>
    intro p
    rw [B_succ, beforeFirst, ih, ih, A_eq, z_not]

private theorem sum_matrix {n : ℕ} (f : Matrix (Fin 2) (Fin n) (ZMod 2) → ℤ) :
    ∑ M, f M = ∑ x : V n, ∑ y : V n, f (Matrix.of ![x, y]) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piFinTwoEquiv fun _ => V n) _ _ (fun M => ?_)
  congr 1
  ext i j
  fin_cases i <;> rfl

private theorem gram_rows {n : ℕ} (x y : V n) :
    (Matrix.of ![x, y] * (Matrix.of ![x, y]).transpose) 0 = ![x ⬝ᵥ x, x ⬝ᵥ y] ∧
    (Matrix.of ![x, y] * (Matrix.of ![x, y]).transpose) 1 = ![x ⬝ᵥ y, y ⬝ᵥ y] := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [Matrix.mul_apply, dotProduct, mul_comm]

private theorem count_eq (n : ℕ) :
    (matrixCount n : ℤ) = OMA.S_oeis_a181270_c2.sequence n := by
  rw [show OMA.S_oeis_a181270_c2.sequence n = beforeFirst n false from rfl, B_eq]
  unfold matrixCount B
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [sum_matrix]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  obtain ⟨h0, h1⟩ := gram_rows x y
  refine if_congr ?_ rfl rfl
  rw [h0, h1, rowLt_two]
  simp only [z, Bool.false_eq_true, if_false, zero_add, Cond]
  rfl

/-! The parent's conjunct: the merged upstream proof `proofs/oeis-a181270.lean` of the
statement by @KoaOkano, copied with its namespace renamed. -/
private theorem parent_main :
    (∀ n : ℕ, lag 0 n - 4*lag 1 n - 4*lag 2 n + 16*lag 3 n = numerator n) ∧
    (∀ k : ℕ, OMA.S_oeis_a181270_c2.sequence (k+5) = 4*OMA.S_oeis_a181270_c2.sequence (k+4) +
      4*OMA.S_oeis_a181270_c2.sequence (k+3) - 16*OMA.S_oeis_a181270_c2.sequence (k+2)) := by
  have G : ∀ k a b c, afterFirst (k+4) a b c = 4 * afterFirst (k+3) a b c +
      4 * afterFirst (k+2) a b c - 16 * afterFirst (k+1) a b c := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      intro a b c
      have := ih a b c
      have := ih a b !c
      have := ih (!a) b c
      have := ih (!a) (!b) !c
      simp only [afterFirst, Bool.not_not] at *
      linarith
  have H : ∀ k p, beforeFirst (k+5) p = 4 * beforeFirst (k+4) p + 4 * beforeFirst (k+3) p -
      16 * beforeFirst (k+2) p := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      intro p
      have := ih p
      have := ih !p
      have := G (k+1) p p !p
      simp only [beforeFirst, Bool.not_not] at *
      linarith
  refine ⟨fun n => ?_, fun k => H k false⟩
  rcases n with _|_|_|_|_|n
  iterate 5 decide
  simp [lag, numerator, OMA.S_oeis_a181270_c2.sequence, H]
  ring

end A181270C2Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a181270_c2.main :=
  ⟨A181270C2Proof.parent_main, fun n _ => A181270C2Proof.count_eq n⟩
