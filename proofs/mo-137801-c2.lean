import OMAStatements.S_mo_137801_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_137801_c2

private theorem addRate {f g : ℕ → ℝ} {p q : ℝ}
    (h : Rate f p) (j : Rate g q) : Rate (fun n => f n + g n) (p+q) := by
  intro ε he
  obtain ⟨C,hC⟩ := h (ε/2) (by linarith)
  obtain ⟨D,hD⟩ := j (ε/2) (by linarith)
  refine ⟨C+D, fun n => ?_⟩
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (hC n)).1, (abs_le.mp (hC n)).2,
    (abs_le.mp (hD n)).1, (abs_le.mp (hD n)).2]

private theorem sumRate {A : Type} [DecidableEq A]
    (f : A → ℕ → ℝ) (q : A → ℝ) (h : ∀ i, Rate (f i) (q i)) (s : Finset A) :
    Rate (fun n => ∑ j ∈ s, f j n) (∑ j ∈ s, q j) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    refine ⟨0, fun n => ?_⟩
    simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) n) he.le
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact addRate (h i) ih

private theorem rateLe {f : ℕ → ℝ} {p q : ℝ} (h : Rate f p) (j : Rate f q) : p ≤ q := by
  by_contra! hbad
  let ε := (p-q)/3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨C,hC⟩ := h ε he
  obtain ⟨D,hD⟩ := j ε he
  obtain ⟨n,hn⟩ := exists_nat_gt ((C+D)/ε)
  have ht := (div_lt_iff₀ he).mp hn
  specialize hC n
  specialize hD n
  unfold ε at ht hC hD
  linarith [(abs_le.mp hC).1, (abs_le.mp hD).2]

private theorem evenCount {b : ℕ} (d : ℕ → Fin b) (i : Fin b) (n : ℕ) :
    count d i (2*n) =
    ∑ j, (count (pairs d) (i,j) n + count (pairs d) (j,i) n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [count, ih, pairs, Prod.mk.injEq, ite_and, Finset.sum_add_distrib]
    simp only [← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases h : d (2*n) = i <;> by_cases k : d (2*n+1) = i <;>
      simp [h,k] <;> ring

private theorem singleRate {A : Type} [DecidableEq A] (d : ℕ → A) (i : A)
    (p : ℝ) (h : Rate (fun n => count d i (2*n)) p) : Rate (count d i) (p/2) := by
  intro ε he
  obtain ⟨C,hC⟩ := h ε he
  refine ⟨C+1+|p|, fun n => ?_⟩
  obtain ⟨m,hm⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
  have h₀ := (abs_le.mp (hC m)).1
  have h₁ := (abs_le.mp (hC m)).2
  have hp := (abs_le.mp (le_refl |p|)).1
  have hq := (abs_le.mp (le_refl |p|)).2
  have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) he.le
  rcases hm with rfl | rfl
  · rw [abs_le]
    push_cast
    constructor <;> linarith
  · rw [count, abs_le]
    push_cast
    split <;> constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_137801_c2.main := by
  intro b _ d q h p
  have hm (i : Fin b) : Rate (count d i) ((∑ j, (q i j + q j i)) / 2) := by
    apply singleRate
    simp only [evenCount]
    exact sumRate (fun j n => count (pairs d) (i,j) n + count (pairs d) (j,i) n)
      (fun j => q i j + q j i) (fun j => addRate (h i j) (h j i)) _
  constructor
  · intro hp i
    exact le_antisymm (rateLe (hp i) (hm i)) (rateLe (hm i) (hp i))
  · intro hp i
    rw [hp]
    exact hm i
