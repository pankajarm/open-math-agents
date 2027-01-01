import OMAStatements.S_mo_191145_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_191145_c2

theorem OMA.solution : type_of% @OMA.S_mo_191145_c2.main := by
  intro n a b ha hb
  have hp : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have counts (f : Fin n → ℝ) : tally f = (∑ i, f i, n) := by
    have aux (s : Finset (Fin n)) : (∑ i ∈ s, (f i,(1 : ℕ))) = (∑ i ∈ s, f i, s.card) := by
      induction s using Finset.induction_on with
      | empty => simp; rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Finset.card_insert_of_notMem ha]
        apply Prod.ext
        · rfl
        · change 1 + s.card = s.card + 1
          omega
    simpa [tally] using aux Finset.univ
  refine ⟨add_pos ha (mul_pos hb hp), ?_, ?_⟩
  · intro x
    have hav : ((x.1 + ∑ i, x.2 i) / ((n : ℝ)+1)) * ((n : ℝ)+1) =
        x.1 + ∑ i, x.2 i := div_mul_cancel₀ _ hp.ne'
    simp only [analyze, synth, counts, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor
    · apply Prod.ext
      · dsimp only
        linarith
      · funext i
        dsimp only
        ring
    · omega
  · intro c
    have htotal : total (synth c).1 = ((n : ℝ)+1)*c.1 := by
      simp [total, synth, counts, Finset.sum_add_distrib]
      ring
    constructor
    · have hm : total (synth c).1 / ((n : ℝ)+1) = c.1 :=
        (div_eq_iff hp.ne').mpr (by rw [htotal, mul_comm])
      simp only [analyze, counts]
      unfold total at hm
      rw [hm]
      apply Prod.ext
      · rfl
      · funext i
        simp [synth]
    · unfold applyT
      rw [htotal]
      simp only [synth, counts, diag, ← Finset.mul_sum]
      apply Prod.ext
      · dsimp only
        ring
      · funext i
        dsimp only
        ring
