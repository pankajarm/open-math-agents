import OMAStatements.S_arxiv_2202_12034_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2202_12034_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_12034_c2.main := by
  intro a b ha hb
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    rcases lt_or_ge i a with h | h
    · have h' : (i : ℝ) + 1 ≤ a := by exact_mod_cast h
      refine ⟨(i : ℝ)+1/2,0,?_,Or.inl ⟨h,rfl,by linarith,by linarith⟩,?_⟩
      · unfold feasible
        constructor <;> [linarith; exact ⟨by linarith,le_rfl,hb0,by ring⟩]
      · rintro u v ⟨_,_,hv,_,e⟩
        exact ⟨hv, fun he => by linarith⟩
    · have h' : (a : ℝ) ≤ i := by exact_mod_cast h
      have h'' : (i : ℝ) + 1 ≤ a + (b : ℝ) := by exact_mod_cast hi
      have h₁ : 0 < (i : ℝ)+1/2-a := by linarith
      have h₂ : (i : ℝ)+1/2-a < b := by linarith
      refine ⟨a,(i : ℝ)+1/2-a,⟨Nat.cast_nonneg _,le_rfl,h₁.le,h₂.le,by ring⟩,
        Or.inr ⟨h,rfl,h₁,h₂⟩,?_⟩
      rintro u v ⟨_,hu,_,_,e⟩
      exact ⟨by linarith, fun he => by linarith⟩
  · intro i j hi he
    unfold edge at he
    omega
  · intro S hex hsub close
    have toward : ∀ k : ℕ, ∀ i ∈ S, a-i ≤ k → i-a ≤ k → a ∈ S := by
      intro k
      induction k with
      | zero =>
        intro i h x y
        rwa [show a = i by omega]
      | succ k ih =>
        intro i h x y
        rcases lt_trichotomy i a with hia|hia|hia
        · exact ih (i+1) (close i h _ (by unfold edge; omega)) (by omega) (by omega)
        · exact hia ▸ h
        · exact ih (i-1) (close i h _ (by unfold edge; omega)) (by omega) (by omega)
    obtain ⟨i,hi⟩ := hex
    have aa := toward (i+a) i hi (by omega) (by omega)
    have ax := close a aa (a-1) (by unfold edge; omega)
    apply Set.Subset.antisymm
    · exact fun j hj => hsub j hj
    · intro j hj
      change j < a+b at hj
      by_cases hj' : j ≤ a
      · exact close a aa j (by unfold edge; omega)
      · exact close (a-1) ax j (by unfold edge; omega)
