import OMAStatements.S_arxiv_2105_06043_c2
import Mathlib.Data.Real.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2105_06043_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06043_c2.main := by
  intro I o c
  constructor
  · constructor
    · rintro ⟨hz,tri⟩
      have add : ∀ i j k m n, c i j m + c j k n = c i k (m+n) := by
        intro i j k m n
        have h := tri i k k (m+n) 0
        rw [hz, add_zero, add_zero] at h
        linarith [tri i j k m n]
      let G : ℤ →+ ℝ := {
        toFun := c o o
        map_zero' := hz o
        map_add' := fun m n => (add o o o m n).symm }
      have g (n : ℤ) : c o o n = (n:ℝ)*c o o 1 := by
        change G n = (n:ℝ)*G 1
        have h := G.map_zsmul n 1
        simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using h
      refine ⟨(c o o 1,fun i => c o i 0),⟨hz o,?_⟩,?_⟩
      · intro i j n
        have h := add o i j 0 n
        have k := add o o j n 0
        rw [zero_add] at h
        rw [add_zero,g] at k
        dsimp
        linarith
      · rintro ⟨r,f⟩ ⟨hf,h⟩
        dsimp only at hf h
        apply Prod.ext
        · simpa [hf] using (h o o 1).symm
        · funext i
          simpa [hf] using (h o i 0).symm
    · rintro ⟨p,⟨_,h⟩,_⟩
      constructor
      · intro i
        simp [h]
      · intro i j k m n
        rw [h,h,h,Int.cast_neg,Int.cast_add]
        ring
  · intro i j n u v hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [abs_nonneg]
