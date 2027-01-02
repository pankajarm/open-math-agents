import OMAStatements.S_mo_355256_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

open OMA.S_mo_355256_c2

theorem OMA.solution : type_of% @OMA.S_mo_355256_c2.main := by
  intro V _ _ D A B dir neu
  have shift (r : ℝ) (hr : 0 < r) (u : V) (hu : u ≠ 0)
      (e : D (D u) = (-r) • u) :
      D u ≠ 0 ∧ D (D (D u)) = (-r) • D u := by
    constructor
    · intro h
      rw [h, map_zero] at e
      apply hu
      have hne : -r ≠ 0 := neg_ne_zero.mpr hr.ne'
      have ez := congrArg (fun x : V => (-r)⁻¹ • x) e
      simpa only [smul_zero, smul_smul, inv_mul_cancel₀ hne, one_smul] using ez.symm
    · exact (congrArg D e).trans (map_smul D _ _)
  have heq (r) : dir r ↔ neu r := by
    constructor
    · rintro ⟨hr, u, hu, e, ha, hb⟩
      obtain ⟨hn, ed⟩ := shift r hr u hu e
      refine ⟨hr, D u, hn, ed, ?_, ?_⟩
      · rw [e, map_smul, ha, smul_zero]
      · rw [e, map_smul, hb, smul_zero]
    · rintro ⟨hr, u, hu, e, ha, hb⟩
      obtain ⟨hn, ed⟩ := shift r hr u hu e
      exact ⟨hr, D u, hn, ed, ha, hb⟩
  refine ⟨heq, ?_⟩
  intro d n hd hn
  exact le_antisymm (hd.2 n ((heq n).mpr hn.1)) (hn.2 d ((heq d).mp hd.1))
