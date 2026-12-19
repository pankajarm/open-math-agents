import OMAStatements.S_mo_373560
import Mathlib
-- Credit: @pankajarm

theorem OMA.x245w2_finrank_ft (k : Type) [Field k] (r : ℕ) :
    Module.finrank k (OMA.S_mo_373560.FreeTerm k r) = 2 * r := by
  simp [OMA.S_mo_373560.FreeTerm, Module.finrank_prod]
  ring

theorem OMA.x245w2_odd (k : Type) [Field k] (r : ℕ → ℕ)
    (a : OMA.S_mo_373560.FreeTerm k (r 0) →ₗ[k] k)
    (d : ∀ n, OMA.S_mo_373560.FreeTerm k (r (n+1)) →ₗ[k] OMA.S_mo_373560.FreeTerm k (r n))
    (ha : Function.Surjective a)
    (h0 : LinearMap.range (d 0) = LinearMap.ker a)
    (hn : ∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) :
    ∀ n, Odd (Module.finrank k (LinearMap.range (d n))) := by
  intro n
  induction n with
  | zero =>
    have h := LinearMap.finrank_range_add_finrank_ker a
    rw [LinearMap.range_eq_top.mpr ha, finrank_top, Module.finrank_self,
      OMA.x245w2_finrank_ft, ← h0] at h
    refine ⟨r 0 - 1, ?_⟩
    omega
  | succ n ih =>
    have h := LinearMap.finrank_range_add_finrank_ker (d n)
    rw [OMA.x245w2_finrank_ft, ← hn n] at h
    obtain ⟨m, hm⟩ := ih
    refine ⟨r (n+1) - m - 1, ?_⟩
    omega

theorem OMA.solution : type_of% @OMA.S_mo_373560.main := by
  intro k _ r a d ha h0 hn
  have hodd := OMA.x245w2_odd k r a d ha h0 hn
  refine ⟨fun hinj => ?_, fun n hinj => ?_⟩
  · have hk : LinearMap.ker a = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have := hodd 0
    rw [h0, hk, finrank_bot] at this
    exact absurd this (by decide)
  · have hk : LinearMap.ker (d n) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have := hodd (n+1)
    rw [hn n, hk, finrank_bot] at this
    exact absurd this (by decide)
