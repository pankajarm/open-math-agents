import OMAStatements.S_mo_133437
import Mathlib
-- Credit: @pankajarm

theorem OMA.not_finite_mem_x203 (ω : Ultrafilter ℕ) (hω : ∀ n : ℕ, ({n} : Set ℕ) ∉ ω)
    (S : Set ℕ) (hS : S.Finite) : S ∉ ω := by
  intro hmem
  obtain ⟨x, _, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hS hmem
  apply hω x
  rw [hx]
  exact Ultrafilter.mem_pure.mpr rfl

theorem OMA.solution : type_of% @OMA.S_mo_133437.main := by
  intro ω ω' hω hω'
  have hU : ∀ A : Set (ℕ × ℕ), A ∈ ω.bind (fun k => ω'.map (Prod.mk k)) ↔
      {k : ℕ | {n : ℕ | (k, n) ∈ A} ∈ ω'} ∈ ω := fun A => Iff.rfl
  refine ⟨ω.bind (fun k => ω'.map (Prod.mk k)), hU, ?_⟩
  intro F hF hmem
  rw [hU] at hmem
  have hempty : {k : ℕ | {n : ℕ | (k, n) ∈ F} ∈ ω'} = (∅ : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    apply OMA.not_finite_mem_x203 ω' hω'
    apply (hF.image Prod.snd).subset
    intro n hn
    exact ⟨(k, n), hn, rfl⟩
  rw [hempty] at hmem
  exact Ultrafilter.empty_notMem hmem
