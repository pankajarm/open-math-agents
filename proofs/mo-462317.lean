import OMAStatements.S_mo_462317
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_462317.main := by
  refine ⟨?_, ?_⟩
  · intro L _ _ a b c h1 h2
    calc a = a ⊓ (b ⊔ c) := (inf_eq_left.mpr h2).symm
      _ = (a ⊓ b) ⊔ (a ⊓ c) := inf_sup_left _ _ _
      _ = a ⊓ c := by rw [h1, bot_sup_eq]
      _ ≤ c := inf_le_right
  · intro a b c h
    have hc : a ∣ b * c → a ∣ c := fun hd => Int.dvd_of_dvd_mul_right_of_gcd_one hd h
    refine ⟨⟨fun hd => (hc hd).trans ?_, fun hd => hd.trans ?_⟩, hc⟩
    · exact Int.dvd_lcm_right b c
    · exact Int.lcm_dvd_mul b c
