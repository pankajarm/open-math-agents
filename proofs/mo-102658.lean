import OMAStatements.S_mo_102658
import Mathlib
-- Credit: @pankajarm

theorem OMA.helper_102658_forest (D : ℕ) (hD : 1 ≤ D) {m δ k : ℕ}
    (h : OMA.S_mo_102658.Forest D m δ k) : k ≤ δ * D ^ m := by
  induction h with
  | empty m => simp
  | leaf m δ hδ =>
    have : 1 ≤ D ^ m := Nat.one_le_pow _ _ hD
    nlinarith
  | split _ _ ih1 ih2 =>
    rw [add_mul]; omega
  | @cut m a b k hb _ ih =>
    calc k ≤ b * D ^ m := ih
      _ ≤ (a * D) * D ^ m := Nat.mul_le_mul_right _ hb
      _ = a * D ^ (m + 1) := by rw [pow_succ]; ring

theorem OMA.helper_102658_total (f : ℕ → ℕ) (B : ℕ) :
    ∀ n, (∀ i, i < n → f i ≤ B) → OMA.S_mo_102658.total f n ≤ n * B := by
  intro n
  induction n with
  | zero => intro _; simp [OMA.S_mo_102658.total]
  | succ n ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    simp only [OMA.S_mo_102658.total]
    rw [add_mul, one_mul]; omega

theorem OMA.solution : type_of% @OMA.S_mo_102658.main := by
  intro N q R n c f hn hc hf
  have hb : ∀ i, i < n → f i ≤ (R + 1) ^ (q * (N - q)) := by
    intro i hi
    have := OMA.helper_102658_forest (R + 1) (by omega) (hf i hi)
    simpa using this
  have ht := OMA.helper_102658_total f _ n hb
  calc c ≤ n * (R + 1) ^ (q * (N - q)) := le_trans hc ht
    _ ≤ 2 ^ N * (R + 1) ^ (q * (N - q)) := Nat.mul_le_mul_right _ hn
