import OMAStatements.S_mo_408993
import Mathlib

theorem OMA.S_mo_408993.card_lb (T : ℕ) :
    (T : ℝ) * T ≤ ((OMA.S_mo_408993.latticeAtoms T).card : ℝ) := by
  have hsub : Finset.Ico (T : ℤ) (2 * T) ×ˢ Finset.Ico (0 : ℤ) T ⊆
      OMA.S_mo_408993.latticeAtoms T := by
    intro z hz
    obtain ⟨a, b⟩ := z
    simp only [Finset.mem_product, Finset.mem_Ico] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    simp only [OMA.S_mo_408993.latticeAtoms, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by nlinarith, by nlinarith⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico] at this
  have h1 : ((2 * (T : ℤ)) - T).toNat = T := by omega
  have h2 : ((T : ℤ) - 0).toNat = T := by omega
  rw [h1, h2] at this
  exact_mod_cast this

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_408993.main := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  show ((n : ℕ) : ℝ) ≤ OMA.S_mo_408993.totalMass (n + 1)
  unfold OMA.S_mo_408993.totalMass
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  have := OMA.S_mo_408993.card_lb (n + 1)
  have h0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  push_cast at this ⊢
  nlinarith
