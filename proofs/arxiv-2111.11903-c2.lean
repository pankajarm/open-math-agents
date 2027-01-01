import OMAStatements.S_arxiv_2111_11903_c2
import Mathlib

open OMA.S_arxiv_2111_11903_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11903_c2.main := by
  intro n α γ hαα hfix hγ hsupp
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd hγ (by intro h; obtain ⟨x, hx, _⟩ := h; exact Fin.elim0 x)
    · exact h
  -- sign of α
  have hαsupp : α.support = Finset.univ := by
    ext x; simp [hfix x]
  have hct : ∀ i ∈ α.cycleType, i = 2 := by
    intro i hi
    have h2 := Equiv.Perm.two_le_of_mem_cycleType hi
    have hd := Equiv.Perm.dvd_of_mem_cycleType hi
    have ho : orderOf α ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hαα)
    have := Nat.le_of_dvd (by norm_num) (hd.trans ho)
    omega
  have hsum : α.cycleType.sum = 2 * n := by
    rw [Equiv.Perm.sum_cycleType, hαsupp, Finset.card_univ, Fintype.card_fin]
  have hcard : 2 * α.cycleType.card = 2 * n := by
    have hr := Multiset.eq_replicate_of_mem hct
    have : α.cycleType.sum = α.cycleType.card * 2 := by
      conv_lhs => rw [hr]
      simp
    omega
  have hsα : Equiv.Perm.sign α = (-1) ^ n := by
    rw [Equiv.Perm.sign_of_cycleType, hsum]
    have : α.cycleType.card = n := by omega
    rw [this, pow_add, pow_mul]; simp
  have hsγ : Equiv.Perm.sign γ = -1 := by
    rw [hγ.sign, hsupp, Finset.card_univ, Fintype.card_fin, pow_mul]; simp
  set σ := γ * α
  have hsσ : Equiv.Perm.sign σ = (-1) ^ (n + 1) := by
    simp only [σ, map_mul, hsγ, hsα, pow_succ]; rw [mul_comm]
  have hle : σ.support.card ≤ 2 * n := by
    simpa using Finset.card_le_univ σ.support
  have key := Equiv.Perm.sign_of_cycleType σ
  rw [Equiv.Perm.sum_cycleType, hsσ] at key
  constructor
  · -- compare parities in units of ℤ
    have hpar : ∀ a b : ℕ, ((-1 : ℤˣ) ^ a = (-1) ^ b) → a % 2 = b % 2 := by
      intro a b h
      rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
      · rw [Nat.even_iff.mp ha, Nat.even_iff.mp hb]
      · rw [ha.neg_one_pow, hb.neg_one_pow] at h; exact absurd h (by decide)
      · rw [ha.neg_one_pow, hb.neg_one_pow] at h; exact absurd h (by decide)
      · rw [Nat.odd_iff.mp ha, Nat.odd_iff.mp hb]
    have := hpar _ _ key
    unfold numCycles
    omega
  · unfold numCycles
    by_contra h
    have h0 : σ.cycleType.card = 0 ∧ σ.support.card = 2 * n := by omega
    have : σ.cycleType = 0 := Multiset.card_eq_zero.mp h0.1
    rw [Equiv.Perm.cycleType_eq_zero] at this
    rw [this] at h0
    simp at h0
    omega
