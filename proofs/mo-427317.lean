import OMAStatements.S_mo_427317
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427317.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _ a b c ha hb hc hab hsum hdeg rad
    have hr : (UniqueFactorizationMonoid.radical (a * b * c)).natDegree = rad := by
      unfold UniqueFactorizationMonoid.radical UniqueFactorizationMonoid.primeFactors
      rw [Polynomial.natDegree_prod]
      · simp only [id]
        congr 1
        ext; simp
      · intro p hp
        simp only [Multiset.mem_toFinset] at hp
        exact (UniqueFactorizationMonoid.prime_of_normalized_factor p (by convert hp)).ne_zero
    have h0 : a + b + (-c) = 0 := by rw [hsum]; ring
    rcases Polynomial.abc ha hb (neg_ne_zero.mpr hc) hab h0 with h | ⟨h1, h2, h3⟩
    · have e : a * b * -c = -(a * b * c) := by ring
      have er : UniqueFactorizationMonoid.radical (-(a * b * c)) = UniqueFactorizationMonoid.radical (a * b * c) := by
        first
          | exact UniqueFactorizationMonoid.radical_neg
          | exact radical_neg
          | exact UniqueFactorizationMonoid.radical_eq_of_associated (Associated.neg_left (Associated.refl _))
          | exact (Associated.neg_left (Associated.refl _)).radical_eq
      rw [e, er, hr, Polynomial.natDegree_neg] at h
      omega
    · rw [Polynomial.derivative_neg, neg_eq_zero] at h3
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h1
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h2
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero h3
      omega
  · intro K _ _ n hn f g h hf hg hh hfg heq
    classical
    exact Polynomial.flt hn (by exact_mod_cast (show n ≠ 0 by omega)) hf hg hh hfg heq
  · intro p _ f g
    exact ⟨add_pow_char _ _ _, by rw [add_pow_char]⟩
  · intro R _ u v
    ring
