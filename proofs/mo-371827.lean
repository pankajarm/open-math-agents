import OMAStatements.S_mo_371827
import Mathlib
-- Credit: @pankajarm

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_371827.main := by
  intro X A hA r s hrs f hf
  obtain ⟨φ, g, hφ, hg⟩ := hA f hf
  refine ⟨φ '' {n | Even n}, ?_⟩
  rintro ⟨x, h1, h2⟩
  have hev : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    (strictMono_id.const_mul (by norm_num : (0:ℕ) < 2)).tendsto_atTop
  have hod : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    (strictMono_id.const_mul (by norm_num : (0:ℕ) < 2)).add_const 1 |>.tendsto_atTop
  have t1 := (hg x).comp hev
  have t2 := (hg x).comp hod
  have l1 : g x ≤ r := by
    refine le_of_tendsto t1 (Eventually.of_forall fun m => ?_)
    exact h1 _ ⟨2 * m, even_two_mul m, rfl⟩
  have l2 : s ≤ g x := by
    refine ge_of_tendsto t2 (Eventually.of_forall fun m => ?_)
    refine h2 _ ?_
    rintro ⟨k, hk, hk'⟩
    have := hφ.injective hk'
    subst this
    exact (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)) hk
  linarith
