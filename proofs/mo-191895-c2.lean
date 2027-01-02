import OMAStatements.S_mo_191895_c2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_191895_c2
noncomputable section

private theorem iterZero (K : ℝ) (n : ℕ) (f : V) : (shift K)^[n+2] f = 0 := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  simp [shift]

private theorem avgSucc (K : ℝ) (f : V) (n : ℕ) :
    avg K f (n+1) = ((n:ℝ) + 2)⁻¹ • ((|f.1| + K * |f.2|, |f.2|) : V) := by
  have h : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 2), (shift K)^[j] (|f.1|, |f.2|) =
      ((|f.1| + K * |f.2|, |f.2|) : V) := by
    intro m
    induction m with
    | zero => simp [Finset.sum_range_succ, shift, Prod.mk_add_mk]
    | succ m ih => rw [show m + 1 + 2 = m + 2 + 1 by rfl, Finset.sum_range_succ, ih, iterZero, add_zero]
  unfold avg
  rw [show n + 1 + 1 = n + 2 by rfl, h, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]

private theorem lub (K : ℝ) (f : V) : IsLUB (Set.range (avg K f)) (maximal K f) := by
  have h0 : avg K f 0 = (|f.1|, |f.2|) := by simp [avg]
  have h1 := avgSucc K f 0
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => rw [h0]; exact ⟨le_max_left _ _, le_rfl⟩
    | succ n =>
      rw [avgSucc]
      have h : 0 < (n : ℝ) + 2 := by positivity
      have hm : 0 ≤ max |f.1| ((|f.1| + K * |f.2|) / 2) :=
        (abs_nonneg _).trans (le_max_left _ _)
      constructor
      · change ((n:ℝ)+2)⁻¹ * (|f.1| + K*|f.2|) ≤ max |f.1| ((|f.1| + K * |f.2|) / 2)
        apply (inv_mul_le_iff₀ h).2
        linarith [le_max_right |f.1| ((|f.1| + K * |f.2|) / 2),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hm]
      · change ((n:ℝ)+2)⁻¹ * |f.2| ≤ |f.2|
        apply (inv_mul_le_iff₀ h).2
        linarith [abs_nonneg f.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (abs_nonneg f.2)]
  · intro v hv
    have a := hv (Set.mem_range_self 0)
    have b := hv (Set.mem_range_self 1)
    rw [h0] at a
    rw [h1] at b
    refine ⟨max_le a.1 ?_, a.2⟩
    have t : ((↑(0:ℕ):ℝ) + 2)⁻¹ * (|f.1| + K*|f.2|) ≤ v.1 := b.1
    simpa only [Nat.cast_zero, zero_add, div_eq_inv_mul] using t

private theorem sharp (K : ℝ) (hK : 1 ≤ K) (L : ℝ) (hL : 1 ≤ L) :
    (∀ f : V, energy (maximal K f) ≤ L * energy f) ↔
      K ^ 2 ≤ (4 * L - 1) * (4 * L - 4 - K ^ 2) := by
  have hp : 0 < 4 * L - 1 := by linarith
  constructor
  · intro h
    have t := h (K, 4 * L - 1)
    simp only [energy, maximal, abs_of_pos hp, abs_of_pos (show 0 < K by linarith)] at t
    have ts := pow_le_pow_left₀ (show 0 ≤ (K + K * (4 * L - 1)) / 2 by positivity)
      (le_max_right K ((K + K * (4 * L - 1)) / 2)) 2
    apply le_of_mul_le_mul_left _ hp
    linarith only [t, ts]
  · intro h f
    simp only [energy, maximal, sq_abs]
    rcases le_total ((|f.1| + K * |f.2|) / 2) |f.1| with hsmall | hlarge
    · rw [max_eq_left hsmall, sq_abs]
      exact le_mul_of_one_le_left (by positivity) hL
    · rw [max_eq_right hlarge, ← sq_abs f.1, ← sq_abs f.2]
      apply le_of_mul_le_mul_left _ hp
      linarith only [sq_nonneg ((4 * L - 1) * |f.1| - K * |f.2|),
        mul_le_mul_of_nonneg_right h (sq_nonneg |f.2|)]

theorem OMA.solution : type_of% @OMA.S_mo_191895_c2.main := by
  intro K hK
  refine ⟨?_, ?_, ?_, lub K, sharp K hK, ?_⟩
  · intro s f g
    ext <;> simp [shift] <;> ring
  · intro f hf
    exact ⟨mul_nonneg (by linarith) hf.2, le_rfl⟩
  · intro n f
    have hsq : 1 ≤ K ^ 2 := by nlinarith
    have hn : 0 ≤ energy f := by unfold energy; positivity
    match n with
    | 0 => exact le_mul_of_one_le_left hn hsq
    | 1 =>
      simp only [Function.iterate_one, shift, energy]
      linarith [sq_nonneg (K * f.1)]
    | n + 2 =>
      rw [iterZero]
      rw [show energy 0 = 0 by simp [energy]]
      exact mul_nonneg (sq_nonneg K) hn
  · rw [sharp K hK 4 (by norm_num)]
    constructor <;> intro h <;> linarith
