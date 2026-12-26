import OMAStatements.S_mo_275750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275750.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ T s n k h
    have hc : Commute (T ^ s - 1) (∑ i ∈ Finset.range k, (T ^ s) ^ i) := by
      refine Commute.sum_right _ _ _ (fun i _ => ?_)
      exact ((Commute.refl (T ^ s)).sub_left (Commute.one_left _)).pow_right i
    rw [mul_comm k s, pow_mul, ← mul_geom_sum (T ^ s) k, hc.mul_pow, h, zero_mul]
  · intro K V _ _ _ N n h0 hn
    obtain ⟨v, hv⟩ : ∃ v, (N ^ n) v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hn (LinearMap.ext fun x => by simp [hc x])
    have hz : ∀ m, n + 1 ≤ m → (N ^ m) v = 0 := by
      intro m hm
      rw [← Nat.sub_add_cancel hm, pow_add, h0, mul_zero, LinearMap.zero_apply]
    have li : LinearIndependent K (fun j : Fin (n + 1) ↦ (N ^ j.val) v) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have key : ∀ m, ∀ i : Fin (n+1), i.val = m → g i = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro i hi
          have h2 := congrArg (N ^ (n - i.val)) hg
          rw [map_sum, map_zero, Finset.sum_eq_single i] at h2
          · rw [map_smul, ← Module.End.mul_apply, ← pow_add] at h2
            have : n - i.val + i.val = n := by omega
            rw [this] at h2
            exact (smul_eq_zero.1 h2).resolve_right hv
          · intro j _ hj
            rcases lt_or_gt_of_ne (fun e => hj (Fin.ext e)) with hlt | hgt
            · rw [ih j.val (hi ▸ hlt) j rfl, zero_smul, map_zero]
            · rw [map_smul, ← Module.End.mul_apply, ← pow_add, hz _ (by omega), smul_zero]
          · intro hi'
            exact absurd (Finset.mem_univ i) hi'
      intro i
      exact key _ i rfl
    refine ⟨v, li, fun _ => ?_⟩
    simpa using li.fintype_card_le_finrank
  · intro K V _ _ _ T s n h hn
    rw [h, sub_self, zero_pow (by omega)]
