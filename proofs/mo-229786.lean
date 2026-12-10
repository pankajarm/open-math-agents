import OMAStatements.S_mo_229786
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229786.main := by
  intro Ω m0 μ _ 𝓕 f hf n ε
  have hsub : MeasureTheory.Submartingale (f ⊔ (0 : ℕ → Ω → ℝ)) 𝓕 μ := hf.submartingale.pos
  have hnn : (0 : ℕ → Ω → ℝ) ≤ f ⊔ (0 : ℕ → Ω → ℝ) := le_sup_right
  refine le_trans ?_ (MeasureTheory.maximal_ineq hsub hnn n)
  gcongr
  obtain ⟨k, hk, hk2⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Icc.mpr (Nat.sub_le n 10)) (fun k => f k ω)
  unfold OMA.S_mo_229786.windowMax
  rw [hk2]
  have hk' : k ∈ Finset.range (n + 1) := by
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]; omega
  refine le_trans ?_ (Finset.le_sup' (fun k => (f ⊔ (0 : ℕ → Ω → ℝ)) k ω) hk')
  simp
