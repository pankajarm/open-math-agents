import OMAStatements.S_mo_499248
import Mathlib
-- Credit: @pankajarm

theorem OMA.x212w4_gs_zero (k : Type) [Field k] (x : OMA.S_mo_499248.GlobalSectionsO_neg1 k) :
    x.1 = (0, 0) := by
  obtain ⟨⟨p, q⟩, h⟩ := x
  simp only [Prod.mk.injEq]
  constructor
  · ext m
    have := h (m : ℤ)
    simp only [Int.toNat_natCast] at this
    rw [if_pos (by omega), if_neg (by omega)] at this
    simpa using this
  · ext m
    have := h (-1 - (m : ℤ))
    rw [if_neg (by omega), if_pos (by omega)] at this
    have e : (-1 - (-1 - (m : ℤ))).toNat = m := by omega
    rw [e] at this
    simpa using this.symm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499248.main) := by
  intro h
  have hn := h ℚ inferInstance
  obtain ⟨a, b, hab⟩ := hn.exists_pair_ne
  exact hab (Subtype.ext ((OMA.x212w4_gs_zero ℚ a).trans (OMA.x212w4_gs_zero ℚ b).symm))
