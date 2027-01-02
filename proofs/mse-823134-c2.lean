import OMAStatements.S_mse_823134_c2
import Mathlib

namespace OMA.P_mse_823134_c2

open OMA.S_mse_823134_c2

/-- A prime `p` at least `3` with `p + d` prime forces `d` to be even. -/
theorem even_of_pair {p d : ℕ} (hp3 : 3 ≤ p) (hp : p.Prime) (hpd : (p + d).Prime) : Even d := by
  have h1 : Odd p := hp.odd_of_ne_two (by omega)
  have h2 : Odd (p + d) := hpd.odd_of_ne_two (by omega)
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨b - a, by omega⟩

/-- From one prime above `p` at distance at most `B` to the gap from `p` to the next prime. -/
theorem next_gap {p q : ℕ} (hq : q.Prime) (hpq : p < q) :
    ∃ d : ℕ, 0 < d ∧ d ≤ q - p ∧ (p + d).Prime ∧ ∀ k : ℕ, p < k → k < p + d → ¬ k.Prime := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ (p + m).Prime := by
    refine ⟨q - p, by omega, ?_⟩
    rwa [show p + (q - p) = q by omega]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_le ⟨by omega, ?_⟩,
    (Nat.find_spec hex).2, ?_⟩
  · rwa [show p + (q - p) = q by omega]
  · intro k h1 h2 hk
    refine Nat.find_min hex (m := k - p) (by omega) ⟨by omega, ?_⟩
    rwa [show p + (k - p) = k by omega]

/-- The forward half of item 1: the pigeonhole step, in the consecutive-prime form. -/
theorem forward (B : ℕ) (h : BoundedGaps B) :
    ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ Even d ∧ GapInfinitelyOften d := by
  classical
  by_contra hcon
  have key : ∀ d : ℕ, ∃ M : ℕ, ∀ p : ℕ, M ≤ p → 3 ≤ p → 0 < d → d ≤ B → p.Prime →
      (p + d).Prime → (∀ k : ℕ, p < k → k < p + d → ¬ k.Prime) → False := by
    intro d
    by_cases hg : GapInfinitelyOften d
    · refine ⟨0, fun p _ hp3 hd0 hdB hp hpd _ => ?_⟩
      exact hcon ⟨d, hd0, hdB, even_of_pair hp3 hp hpd, hg⟩
    · have hnot : ∃ M : ℕ, ∀ p : ℕ, M ≤ p → ¬ (p.Prime ∧ (p + d).Prime ∧
          ∀ k : ℕ, p < k → k < p + d → ¬ k.Prime) := by
        by_contra hc
        push Not at hc
        refine hg fun N => ?_
        obtain ⟨p, hp1, hp2⟩ := hc N
        exact ⟨p, hp1, hp2.1, hp2.2.1, hp2.2.2⟩
      obtain ⟨M, hM⟩ := hnot
      exact ⟨M, fun p hMp _ _ _ hp hpd hk => hM p hMp ⟨hp, hpd, hk⟩⟩
  choose! M hM using key
  obtain ⟨p, q, hNp, hpq, hqp, hp, hq⟩ :=
    h (3 + ∑ e ∈ Finset.range (B + 1), M e)
  obtain ⟨d, hd0, hdq, hpd, hgap⟩ := next_gap hq hpq
  have hdB : d ≤ B := le_trans hdq hqp
  have hmem : d ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
  have hsum : M d ≤ ∑ e ∈ Finset.range (B + 1), M e :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  exact hM d p (by omega) (by omega) hd0 hdB hp hpd hgap

/-- The converse half of item 1. -/
theorem backward (B : ℕ) (h : ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ Even d ∧ GapInfinitelyOften d) :
    BoundedGaps B := by
  obtain ⟨d, hd0, hdB, _, hg⟩ := h
  intro N
  obtain ⟨p, hNp, hp, hpd, _⟩ := hg N
  exact ⟨p, p + d, hNp, by omega, by omega, hp, hpd⟩

end OMA.P_mse_823134_c2

open OMA.S_mse_823134_c2 OMA.P_mse_823134_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_823134_c2.main := by
  refine ⟨fun B => ⟨forward B, backward B⟩, ?_⟩
  intro d hd
  obtain ⟨p, hp3, hp, hpd⟩ := hd 3
  exact even_of_pair hp3 hp hpd
