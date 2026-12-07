import OMAStatements.S_arxiv_2505_08296
import Mathlib

namespace OMA.W204_2505b

open OMA.S_arxiv_2505_08296

theorem spec_single (P : (ℤ × ℤ) →₀ ℤ) (q : ℤ × ℤ) (hq : P q ≠ 0)
    (huniq : ∀ p ∈ P.support, weight p = weight q → p = q) :
    specializeCoeff P (weight q) = P q * (if Even q.2 then 1 else -1) := by
  unfold specializeCoeff
  rw [Finset.sum_eq_single q]
  · intro p hp hpq
    have h := Finset.mem_filter.1 hp
    exact absurd (huniq p h.1 h.2) hpq
  · intro hq'
    exact absurd (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hq, (rfl : weight q = weight q)⟩) hq'

theorem exists_of_ne (P : (ℤ × ℤ) →₀ ℤ) (k : ℤ) (h : specializeCoeff P k ≠ 0) :
    ∃ p ∈ P.support, weight p = k := by
  unfold specializeCoeff at h
  obtain ⟨p, hp, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨p, (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩

theorem sign_abs (b : ℤ) : (1 * (if Even b then (1 : ℤ) else -1)).natAbs = 1 := by
  split_ifs <;> rfl

end OMA.W204_2505b

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08296.main := by
  intro P A hspec ⟨lo, hi, hlo1, hhi1, hloe, hhie, hsupp⟩
  have hlo0 : P lo ≠ 0 := by rw [hlo1]; exact one_ne_zero
  have hhi0 : P hi ≠ 0 := by rw [hhi1]; exact one_ne_zero
  have ulo : ∀ p ∈ P.support, OMA.S_arxiv_2505_08296.weight p =
      OMA.S_arxiv_2505_08296.weight lo → p = lo := by
    intro p hp hw
    by_contra hne
    have := (hsupp p hp).1 hne
    omega
  have uhi : ∀ p ∈ P.support, OMA.S_arxiv_2505_08296.weight p =
      OMA.S_arxiv_2505_08296.weight hi → p = hi := by
    intro p hp hw
    by_contra hne
    have := (hsupp p hp).2 hne
    omega
  have elo : Even (OMA.S_arxiv_2505_08296.weight lo) := by
    obtain ⟨r, hr⟩ := hloe
    exact ⟨r - lo.2, by unfold OMA.S_arxiv_2505_08296.weight; omega⟩
  have ehi : Even (OMA.S_arxiv_2505_08296.weight hi) := by
    obtain ⟨r, hr⟩ := hhie
    exact ⟨r - hi.2, by unfold OMA.S_arxiv_2505_08296.weight; omega⟩
  refine ⟨OMA.S_arxiv_2505_08296.weight lo / 2, OMA.S_arxiv_2505_08296.weight hi / 2,
    ?_, ?_, ?_⟩
  · have h1 := hspec (OMA.S_arxiv_2505_08296.weight lo)
    rw [if_pos elo, OMA.W204_2505b.spec_single P lo hlo0 ulo, hlo1] at h1
    rw [← h1]
    exact OMA.W204_2505b.sign_abs _
  · have h1 := hspec (OMA.S_arxiv_2505_08296.weight hi)
    rw [if_pos ehi, OMA.W204_2505b.spec_single P hi hhi0 uhi, hhi1] at h1
    rw [← h1]
    exact OMA.W204_2505b.sign_abs _
  · intro j hj
    have hAj : A j ≠ 0 := Finsupp.mem_support_iff.1 hj
    have h2 := hspec (2 * j)
    rw [if_pos (even_two_mul j)] at h2
    have h3 : 2 * j / 2 = j := by omega
    rw [h3] at h2
    obtain ⟨p, hp, hw⟩ := OMA.W204_2505b.exists_of_ne P (2 * j) (by rw [h2]; exact hAj)
    have hl : OMA.S_arxiv_2505_08296.weight lo ≤ OMA.S_arxiv_2505_08296.weight p := by
      by_cases hpl : p = lo
      · rw [hpl]
      · exact le_of_lt ((hsupp p hp).1 hpl)
    have hh : OMA.S_arxiv_2505_08296.weight p ≤ OMA.S_arxiv_2505_08296.weight hi := by
      by_cases hph : p = hi
      · rw [hph]
      · exact le_of_lt ((hsupp p hp).2 hph)
    constructor <;> omega
