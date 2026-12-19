import OMAStatements.S_mo_339717
import Mathlib
-- Credit: @pankajarm

open Finset

theorem OMA.x286w3_hs (q : ℕ → ℚ) (k : ℕ) :
    OMA.S_mo_339717.height q (k+1) = OMA.S_mo_339717.height q k + q k := by
  simp [OMA.S_mo_339717.height, Finset.sum_range_succ]

theorem OMA.x286w3_seq (n : ℕ) (p q : ℕ → ℚ)
    (hp : ∀ i, i+1 < n → p (i+1) ≤ p i) (hq : ∀ i, i+1 < n → q (i+1) ≤ q i)
    (hn : OMA.S_mo_339717.height p n = OMA.S_mo_339717.height q n)
    (hV : ∀ i, i+1 < n → q (i+1) < q i →
      OMA.S_mo_339717.height q (i+1) ≤ OMA.S_mo_339717.height p (i+1)) :
    ∀ k, k ≤ n → OMA.S_mo_339717.height q k ≤ OMA.S_mo_339717.height p k := by
  have L : ∀ k, k < n → q k ≤ p k →
      OMA.S_mo_339717.height q k ≤ OMA.S_mo_339717.height p k := by
    intro k
    induction k with
    | zero => intro _ _; simp [OMA.S_mo_339717.height]
    | succ j ih =>
      intro hk hc
      by_cases hv : q (j+1) < q j
      · exact hV j hk hv
      · have h1 : q j = q (j+1) := le_antisymm (not_lt.mp hv) (hq j hk)
        have h2 := hp j hk
        have := ih (by omega) (by linarith)
        rw [OMA.x286w3_hs, OMA.x286w3_hs]
        linarith
  have R : ∀ m k, n - k = m → k < n → p k ≤ q k →
      OMA.S_mo_339717.height q k ≤ OMA.S_mo_339717.height p k := by
    intro m
    induction m with
    | zero => intro k hk hk'; omega
    | succ m ih =>
      intro k hm hk hc
      have e1 := OMA.x286w3_hs p k
      have e2 := OMA.x286w3_hs q k
      by_cases hkn : k + 1 = n
      · subst hkn
        linarith
      · by_cases hv : q (k+1) < q k
        · have := hV k (by omega) hv
          linarith
        · have h1 : q k = q (k+1) := le_antisymm (not_lt.mp hv) (hq k (by omega))
          have h2 := hp k (by omega)
          have := ih (k+1) (by omega) (by omega) (by linarith)
          linarith
  intro k hk
  rcases eq_or_lt_of_le hk with h | h
  · subst h; exact hn.symm.le
  · rcases le_total (q k) (p k) with hc | hc
    · exact L k h hc
    · exact R _ k rfl h hc

theorem OMA.solution : type_of% @OMA.S_mo_339717.main := by
  intro S _ Q _ forget hcl n D p q ⟨x, hxp, hxq⟩
  have hne : (OMA.S_mo_339717.stratum forget n D q).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hxq
    exact hxq
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hpn, hpd, hpb, -⟩ := hxp
  obtain ⟨hqn, hqd, -, -⟩ := hy
  have hn : OMA.S_mo_339717.height p n = OMA.S_mo_339717.height q n := by
    rw [hpn, hqn]
  have hV : ∀ i, i+1 < n → q (i+1) < q i →
      OMA.S_mo_339717.height q (i+1) ≤ OMA.S_mo_339717.height p (i+1) := by
    intro i hi hlt
    have hsub : OMA.S_mo_339717.stratum forget n D q ⊆
        Set.range (forget (i+1) (OMA.S_mo_339717.height q (i+1))) := by
      intro z hz
      exact hz.2.2.2 i hi hlt
    have hc : IsClosed (Set.range (forget (i+1) (OMA.S_mo_339717.height q (i+1)))) :=
      (hcl _ _).isClosed_range
    have hx := closure_minimal hsub hc hxq
    exact hpb (i+1) hi.le _ hx
  have key := OMA.x286w3_seq n p q hpd hqd hn hV
  refine ⟨hn, fun k hk => ⟨key k hk, ?_⟩⟩
  have := key k hk
  linarith
