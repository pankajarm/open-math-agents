import OMAStatements.S_arxiv_2111_11970_c2
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2111_11970_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970_c2.main := by
  intro G I ℓ T M L C r hc hl shell disp
  constructor
  · intro n
    have t := shell 0 n {g | ℓ g ≤ n} (fun g hg => ⟨Nat.zero_le _, hg⟩)
    simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one] at t
    exact t.trans (mul_le_mul_of_nonneg_left (hl n) hc)
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt ((C * ((2*r+1 : ℕ) : ℝ)) / ε)
  refine ⟨N, ?_⟩
  intro n hn i
  have bound := shell (n-r) (n+r) (boundary ℓ (T i) n) (by
    intro g hg
    have h := disp i g
    rcases hg with ⟨g₁,g₂⟩ | ⟨g₁,g₂⟩ <;> omega)
  have steps : n+r+1-(n-r) ≤ 2*r+1 := by omega
  have large : (N:ℝ) ≤ L n := by
    have t : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith [hl n]
  calc
    _ ≤ _ := bound
    _ ≤ C * ((2*r+1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr steps) hc
    _ ≤ (N:ℝ) * ε := ((div_lt_iff₀ he).mp hN).le
    _ ≤ ε * L n := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left large he.le
