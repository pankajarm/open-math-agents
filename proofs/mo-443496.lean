import OMAStatements.S_mo_443496
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_443496.main := by
  intro R _ _ φ
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (v : IsLocalRing.ResidueField R)
    have hu : IsUnit a := by
      by_contra hna
      have : IsLocalRing.residue R a = 0 :=
        (IsLocalRing.residue_eq_zero_iff a).2 ((IsLocalRing.mem_maximalIdeal a).2 hna)
      rw [ha] at this
      exact v.ne_zero this
    refine ⟨hu.unit, ?_⟩
    ext
    simp [φ, ha]
  refine ⟨hsurj, ?_, ⟨QuotientGroup.quotientKerEquivOfSurjective φ hsurj⟩⟩
  intro u
  rw [MonoidHom.mem_ker, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero,
    Units.ext_iff]
  simp [φ]
