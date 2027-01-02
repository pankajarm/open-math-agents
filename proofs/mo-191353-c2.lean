import OMAStatements.S_mo_191353_c2
import Mathlib

namespace OMA.W1_191353

open OMA.S_mo_191353_c2

lemma sign_prod {n : ℕ} (w : Fin n → Bool) :
    (∏ i : Fin n, (if w i = true then (-1 : ℝ) else 1)) =
      (-1) ^ (Finset.univ.filter (fun i => w i = true)).card := by
  rw [Finset.prod_ite]; simp

lemma indicator_eq {n : ℕ} (x : Bool) (w : Fin n → Bool) :
    (if lastBit n x w = x then (1 : ℝ) else 0) =
      (1 + ∏ i : Fin n, (if w i = true then (-1 : ℝ) else 1)) / 2 := by
  rw [sign_prod]
  rcases Nat.even_or_odd (Finset.univ.filter (fun i => w i = true)).card with h | h
  · have h' : ¬ Odd (Finset.univ.filter (fun i => w i = true)).card := Nat.not_odd_iff_even.mpr h
    simp [lastBit, h', h.neg_one_pow]
  · simp [lastBit, h, h.neg_one_pow]

lemma general (p : ℕ → ℝ) (n : ℕ) :
    probSame p n = (1 + ∏ i : Fin n, (1 - 2 * p (i + 1))) / 2 := by
  have h1 : ∀ x : Bool, ∀ w : Fin n → Bool,
      (if lastBit n x w = x then pathProb p n x w else 0) =
        (1 / 2) * ((∏ i : Fin n, flipWeight p i (w i)) +
          ∏ i : Fin n, (flipWeight p i (w i) * (if w i = true then (-1 : ℝ) else 1))) / 2 := by
    intro x w
    have := indicator_eq x w
    rw [Finset.prod_mul_distrib]
    have e : (if lastBit n x w = x then pathProb p n x w else 0) =
        pathProb p n x w * (if lastBit n x w = x then (1 : ℝ) else 0) := by
      split_ifs <;> simp
    rw [e, this, pathProb]; ring
  have hA : ∑ w : Fin n → Bool, ∏ i : Fin n, flipWeight p i (w i) = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => flipWeight p i b)]
    apply Finset.prod_eq_one
    intro i _
    simp [flipWeight]
  have hB : ∑ w : Fin n → Bool, ∏ i : Fin n,
      (flipWeight p i (w i) * (if w i = true then (-1 : ℝ) else 1)) =
        ∏ i : Fin n, (1 - 2 * p (i + 1)) := by
    rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
      flipWeight p i b * (if b = true then (-1 : ℝ) else 1))]
    apply Finset.prod_congr rfl
    intro i _
    simp [flipWeight]; ring
  unfold probSame
  simp_rw [h1]
  rw [Fintype.sum_bool]
  simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hA, hB]
  ring

lemma alternate (p : ℕ → ℝ) (n : ℕ) :
    probAlternate p n = ∏ i : Fin n, p (i + 1) := by
  have h1 : ∀ x : Bool, ∑ w : Fin n → Bool,
      (if (∀ i, w i = true) then pathProb p n x w else 0) = (1 / 2) * ∏ i : Fin n, p (i + 1) := by
    intro x
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have : Finset.univ.filter (fun w : Fin n → Bool => ∀ i, w i = true) = {fun _ => true} := by
      ext w; simp [funext_iff]
    rw [this, Finset.sum_singleton, pathProb]
    simp [flipWeight]
  unfold probAlternate
  rw [Fintype.sum_bool, h1, h1]; ring

theorem main_aux :
    (∀ (p : ℕ → ℝ) (n : ℕ), probSame p n = (1 + ∏ i : Fin n, (1 - 2 * p (i + 1))) / 2 ∧
      probAlternate p n = ∏ i : Fin n, p (i + 1)) ∧
    ∀ n : ℕ, probSame askerWeight n = (1 + (-1) ^ n / (n.factorial : ℝ)) / 2 ∧
      probAlternate askerWeight n = (n + 1 : ℝ) / 2 ^ n := by
  refine ⟨fun p n => ⟨general p n, alternate p n⟩, fun n => ⟨?_, ?_⟩⟩
  · rw [general]
    congr 2
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
      rw [ih, Nat.factorial_succ, askerWeight]
      have : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  · rw [alternate]
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
      rw [ih, askerWeight]
      have : ((m : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

end OMA.W1_191353

theorem OMA.solution : type_of% @OMA.S_mo_191353_c2.main := OMA.W1_191353.main_aux
