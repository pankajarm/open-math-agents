import OMAStatements.S_mo_349702
import Mathlib
-- Credit: @pankajarm

theorem x216_idem_trivial {R : Type} [CommRing R] [Nontrivial R]
    (h : ∀ s : Set (PrimeSpectrum R), IsClopen s → s = ∅ ∨ s = Set.univ)
    (e : R) (he : e * e = e) : e = 0 ∨ e = 1 := by
  have hie : IsIdempotentElem e := he
  have hc : ∀ x : R, IsIdempotentElem x →
      (x = 0 ∨ ((PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) = Set.univ)) := by
    intro x hx
    rcases h _ (PrimeSpectrum.isClopen_iff.mpr ⟨x, hx, rfl⟩) with h0 | h1
    · left
      apply hx.eq_zero_of_isNilpotent
      rw [← PrimeSpectrum.basicOpen_eq_bot_iff]
      ext p
      simp [h0]
    · right; exact h1
  rcases hc e hie with h0 | h1
  · exact Or.inl h0
  rcases hc (1 - e) hie.one_sub with h2 | h3
  · right; exact (sub_eq_zero.mp h2).symm
  exfalso
  obtain ⟨p⟩ := (PrimeSpectrum.nonempty_iff_nontrivial (R := R)).mpr inferInstance
  have hp1 : p ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) := h1 ▸ Set.mem_univ p
  have hp2 : p ∈ (PrimeSpectrum.basicOpen (1 - e) : Set (PrimeSpectrum R)) := h3 ▸ Set.mem_univ p
  have hz : e * (1 - e) ∈ p.asIdeal := by
    rw [mul_sub, mul_one, he, sub_self]; exact p.asIdeal.zero_mem
  rcases p.isPrime.mem_or_mem hz with h | h
  · exact hp1 h
  · exact hp2 h

theorem OMA.solution : type_of% @OMA.S_mo_349702.main := by
  intro R _
  rw [connectedSpace_iff_clopen, PrimeSpectrum.nonempty_iff_nontrivial]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, x216_idem_trivial h⟩
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun s hs => ?_⟩
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
    rcases h e he with h0 | h1
    · left; subst h0; simp
    · right; subst h1; simp
