import OMAStatements.S_oeis_a224669_c2
import Mathlib

/-! Proof of oeis-a224669-c2. Part (i) is the proof on upstream main (first proof by @Genbox, PR #7866; later
proofs by @oneski, PR #212737, and @scsa007316, PR #224667), copied with its namespace renamed. Part (ii): an
integer 2 X 2 block is idempotent exactly when its rows are compatible; a matrix is the same as its list of rows,
and the chains of rows starting at a fixed row are counted by their second row, which is the recursion
`completions`. -/

open Real
open Finset

open PowerSeries

namespace A224669C2

open OMA.S_oeis_a224669_c2

lemma term_rec (k : ℕ) : term (k+4)+term (k+1) = 2*term (k+3) := by
  have h (r : Row) : completions (k+4) r + completions (k+1) r = 2 * completions (k+3) r := by
    induction k generalizing r with
    | zero => revert r; decide
    | succ k ih =>
      rw [completions.eq_2 (n := k+4), completions.eq_2 (n := k+1), completions.eq_2 (n := k+3),
        ← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun s _ => by split_ifs <;> simp [ih]
  simp only [term, ← sum_add_distrib, mul_sum, h]

lemma terms : term 1 = 12 ∧ term 2 = 25 ∧ term 3 = 41 := by decide

noncomputable def closed (n : ℕ) : ℝ :=
  -4 + (((1-sqrt 5)/2)^n*(-19+13*sqrt 5) +
        ((1+sqrt 5)/2)^n*(19+13*sqrt 5))/(2*sqrt 5)

lemma term_closed (n : ℕ) (hn : 1 ≤ n) : (term n : ℝ) = closed n := by
  have hs : sqrt 5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h₃ : sqrt 5 ^ 3 = 5 * sqrt 5 := by rw [pow_succ, hs]
  have h₄ : sqrt 5 ^ 4 = 25 := by linear_combination (sqrt 5 ^ 2 + 5) * hs
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn3 : n ≤ 3
    · interval_cases n <;> norm_num [closed, terms] <;> field_simp <;> nlinarith [hs, h₃, h₄]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have r : (term (k+4) : ℝ) + term (k+1) = 2 * term (k+3) := by exact_mod_cast term_rec k
    rw [show (term (k+4) : ℝ) = 2 * closed (k+3) - closed (k+1) by
      linarith [ih (k+1) (by omega) (by omega), ih (k+3) (by omega) (by omega)]]
    have root (x : ℝ) (h : x^2 - x - 1 = 0) : x^(k+4) + x^(k+1) = 2*x^(k+3) := by
      linear_combination x^(k+1)*(x-1)*h
    unfold closed
    linear_combination -((-19+13*sqrt 5)/(2*sqrt 5))*root _ (by linear_combination (1/4:ℝ)*hs : ((1-sqrt 5)/2)^2 - (1-sqrt 5)/2 - 1 = 0) -
      ((19+13*sqrt 5)/(2*sqrt 5))*root _ (by linear_combination (1/4:ℝ)*hs : ((1+sqrt 5)/2)^2 - (1+sqrt 5)/2 - 1 = 0)

lemma generating : ((1-X)*(1-X-X^2))*series = X*(12+X-9*X^2) := by
  obtain ⟨h1, h2, h3⟩ := terms
  ext n
  rw [show ((1-X)*(1-X-X^2) : ℚ⟦X⟧) = 1 - C 2 * X^1 + X^3 by simp only [map_ofNat]; ring,
    show (X*(12+X-9*X^2) : ℚ⟦X⟧) = C 12 * X^1 + X^2 - C 9 * X^3 by simp only [map_ofNat]; ring]
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, series, coeff_X_pow]
  rcases n with _|_|_|_|n
  iterate 4 norm_num [h1, h2, h3]
  simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_cancel, add_zero, sub_zero, mul_zero, show n+1+1+1+1-3 = n+1 from rfl]
  linear_combination (by exact_mod_cast term_rec n : (term (n+4) : ℚ) + term (n+1) = 2 * term (n+3))


/-- Chains of rows of length n+1 starting at r. -/
def Chain (n : ℕ) (r : Row) (f : Fin (n+1) → Row) : Prop :=
  f 0 = r ∧ ∀ i : Fin n, compatible (f i.castSucc) (f i.succ) = true

instance (n : ℕ) (r : Row) : DecidablePred (Chain n r) := fun f => by
  unfold Chain; infer_instance

def consEquiv (n : ℕ) (r : Row) :
    {f : Fin (n+2) → Row // Chain (n+1) r f} ≃
      Σ s : {s : Row // compatible r s = true}, {g : Fin (n+1) → Row // Chain n s.1 g} where
  toFun f := ⟨⟨f.1 1, by simpa [f.2.1] using f.2.2 0⟩,
    ⟨Fin.tail f.1, rfl, fun i => by simpa [Fin.tail] using f.2.2 i.succ⟩⟩
  invFun p := ⟨Fin.cons r p.2.1, rfl, fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [p.2.2.1] using p.1.2
    · simpa using p.2.2.2 j⟩
  left_inv f := by
    obtain ⟨f, h0, h⟩ := f
    ext1
    simp only
    rw [← h0]
    exact Fin.cons_self_tail f
  right_inv p := by
    obtain ⟨⟨s, hs⟩, ⟨g, hg0, hg⟩⟩ := p
    exact Sigma.subtype_ext (Subtype.ext (by simp [hg0])) (by simp [Fin.tail])

theorem card_chain (n : ℕ) (r : Row) :
    Fintype.card {f : Fin (n+1) → Row // Chain n r f} = completions n r := by
  induction n generalizing r with
  | zero =>
    rw [completions, Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ => r, rfl, fun i => i.elim0⟩, fun f => ?_⟩
    ext1; funext i; fin_cases i; exact f.2.1
  | succ n ih =>
    rw [Fintype.card_congr (consEquiv n r), Fintype.card_sigma, completions]
    simp only [ih]
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun s => by simp) (fun s => completions n s)).symm

theorem key (a b c d : Fin 3) :
    (!![(a.val : ℤ), (b.val : ℤ); (c.val : ℤ), (d.val : ℤ)] *
      !![(a.val : ℤ), (b.val : ℤ); (c.val : ℤ), (d.val : ℤ)] =
      !![(a.val : ℤ), (b.val : ℤ); (c.val : ℤ), (d.val : ℤ)]) ↔ compatible (a, b) (c, d) = true := by
  revert a b c d; decide

def rowsEquiv (n : ℕ) :
    {M : Fin (n+1) → Fin 2 → Fin 3 // ∀ i : Fin n, block M i * block M i = block M i} ≃
      Σ r : Row, {f : Fin (n+1) → Row // Chain n r f} where
  toFun M := ⟨(M.1 0 0, M.1 0 1), fun i => (M.1 i 0, M.1 i 1), rfl, fun i => (key _ _ _ _).1 (M.2 i)⟩
  invFun p := ⟨fun i j => if j = 0 then (p.2.1 i).1 else (p.2.1 i).2, fun i => by
    have := (key _ _ _ _).2 (p.2.2.2 i)
    simpa [block] using this⟩
  left_inv M := by
    ext1; funext i j; fin_cases j <;> rfl
  right_inv p := by
    obtain ⟨r, f, h0, h⟩ := p
    subst h0
    rfl

theorem card_matrices (n : ℕ) :
    Fintype.card {M : Fin (n+1) → Fin 2 → Fin 3 //
      ∀ i : Fin n, block M i * block M i = block M i} = term n := by
  rw [Fintype.card_congr (rowsEquiv n), Fintype.card_sigma, term]
  simp only [card_chain]

end A224669C2

open A224669C2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a224669_c2.main := by
  refine ⟨⟨fun n hn => ?_, term_rec, generating⟩, card_matrices⟩
  rw [term_closed n hn, closed, div_pow, div_pow, pow_succ]
  field_simp
