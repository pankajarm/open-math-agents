import OMAStatements.S_arxiv_2509_06152_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

open OMA.S_arxiv_2509_06152_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_06152_c2.main := by
  intro A c supply
  let g (B : ℕ) := Classical.choose (supply B)
  have hg (B : ℕ) : B < c (g B) := Classical.choose_spec (supply B)
  let f : ℕ → A := Nat.rec (g 0) (fun _ a => g (2 * c a))
  have gap (j : ℕ) : 2 * c (f j) < c (f (j+1)) := hg _
  have growth (j : ℕ) : j < c (f j) := by
    induction j with
    | zero => exact hg 0
    | succ j ih => have := gap j; omega
  have mono : StrictMono (fun j => c (f j)) :=
    strictMono_nat_of_lt_succ fun i => by
      change c (f i) < c (f (i+1))
      have := gap i
      omega
  have mem (X j : ℕ) : j ∈ indices c f X ↔ c (f j) ≤ X := by
    simp only [indices, Finset.mem_filter, Finset.mem_range]
    have := growth j
    omega
  have cuts (n : ℕ) : ∃ X, n < X ∧ (indices c f X).card = n+1 ∧
        ∀ (w : ℝ → ℝ), (∀ t, t ≤ 1/2 → w t = 0) →
          ∀ L : A → ℂ, moment c f w L X = 0 := by
    let X := 2 * c (f n)
    have hn : n < X := by unfold X; have := growth n; omega
    have hset : indices c f X = Finset.range (n+1) := by
      ext j
      rw [mem,Finset.mem_range]
      constructor
      · intro hj
        by_contra h
        have step : c (f (n+1)) ≤ c (f j) := mono.monotone (show n+1 ≤ j from by omega)
        exact (gap n).not_ge (step.trans hj)
      · intro hj
        have small : c (f j) ≤ c (f n) := mono.monotone (show j ≤ n from by omega)
        unfold X
        omega
    refine ⟨X,hn,by rw [hset, Finset.card_range],?_⟩
    intro w hw L
    unfold moment
    rw [hset]
    apply Finset.sum_eq_zero
    intro j hj
    have small : c (f j) ≤ c (f n) := mono.monotone (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hx : (0 : ℝ) < X := by exact_mod_cast Nat.zero_lt_of_lt hn
    have hcut : (c (f j) : ℝ) / X ≤ 1/2 := by
      rw [div_le_div_iff₀ hx (by norm_num), one_mul]
      exact_mod_cast (show c (f j) * 2 ≤ X from by unfold X; omega)
    simp [hw _ hcut]
  refine ⟨f,fun i j h => mono.injective (congrArg c h),mem,cuts,?_⟩
  rintro w hw L M ⟨B,hB⟩
  obtain ⟨X,hX,_,hvan⟩ := cuts B
  have bad := hB X hX.le
  rw [hvan w hw L,zero_div] at bad
  norm_num at bad
