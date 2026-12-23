import OMAStatements.S_mo_388985
import Mathlib

namespace OMA.P388985

open OMA.S_mo_388985

theorem sources_vanish (W : Set Pt) (hW : IsOpen W) (hs : Pt → (Covec 2 ≃ₗ[ℝ] Covec 2))
    (hstar : LorentzStar W hs) (A V : KForm 1)
    (hA : ContDiffOn ℝ 2 A W) (hV : ContDiffOn ℝ 2 V W)
    (F : KForm 2) (Je Jm : KForm 3)
    (hpot : DualPotentials W hs A V F) (hmax : MaxwellWithSources W hs F Je Jm) :
    (∀ p ∈ W, Je p = 0) ∧ (∀ p ∈ W, Jm p = 0) := by
  obtain ⟨hFA, hFV⟩ := hpot
  obtain ⟨hJm, hJe⟩ := hmax
  have hUD : UniqueDiffOn ℝ W := hW.uniqueDiffOn
  have hcl : ∀ p ∈ W, p ∈ closure (interior W) := by
    intro p hp
    rw [hW.interior_eq]
    exact subset_closure hp
  have hr : minSmoothness ℝ 2 ≤ (2 : WithTop ℕ∞) := by simp
  constructor
  · intro p hp
    -- on W, the dual field strength is minus dV, whose exterior derivative vanishes
    have h1 : Set.EqOn (fun q => hs q (F q)) ((-1 : ℝ) • extDerivWithin V W) W := by
      intro q hq
      simp only [Pi.smul_apply, neg_one_smul]
      rw [hFV q hq]
      exact hstar q hq _
    rw [← hJe p hp, extDerivWithin_congr' h1 hp,
      extDerivWithin_smul _ _ (hUD.uniqueDiffWithinAt hp),
      extDerivWithin_extDerivWithin_apply (hV.contDiffWithinAt hp) hr hUD (hcl p hp) hp,
      smul_zero]
  · intro p hp
    have h2 : Set.EqOn F (extDerivWithin A W) W := fun q hq => hFA q hq
    rw [← hJm p hp, extDerivWithin_congr' h2 hp,
      extDerivWithin_extDerivWithin_apply (hA.contDiffWithinAt hp) hr hUD (hcl p hp) hp]

end OMA.P388985

theorem OMA.solution : type_of% @OMA.S_mo_388985.main := OMA.P388985.sources_vanish
