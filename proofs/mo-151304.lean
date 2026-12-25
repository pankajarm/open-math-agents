import OMAStatements.S_mo_151304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_151304.main := by
  intro K _ n d hd G hG hGB
  classical
  let φ : MvPolynomial (Fin (n+1)) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun i : Fin (n+1) => (Polynomial.X : Polynomial K) ^ (d ^ (n - i.val)))
  have hI : ∀ p ∈ Ideal.span (OMA.S_mo_151304.gens K n d), (Polynomial.X : Polynomial K) ^ (d^n) ∣ φ p := by
    intro p hp
    have : Ideal.span (OMA.S_mo_151304.gens K n d) ≤
        Ideal.comap φ (Ideal.span {(Polynomial.X : Polynomial K) ^ (d^n)}) := by
      rw [Ideal.span_le]
      rintro q (rfl | ⟨i, rfl⟩)
      · simp [φ, Ideal.mem_span_singleton]
      · have e : n - i.val = (n - (i.val+1)) + 1 := by omega
        have : φ (MvPolynomial.X i.castSucc - MvPolynomial.X i.succ ^ d) = 0 := by
          simp only [φ, map_sub, map_pow, MvPolynomial.aeval_X, Fin.val_castSucc, Fin.val_succ]
          rw [← pow_mul, ← pow_succ, ← e, sub_self]
        simp only [SetLike.mem_coe, Ideal.mem_comap, this, Ideal.zero_mem]
    exact Ideal.mem_span_singleton.1 (this hp)
  have mem : (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n+1)) K) ^ (d^n) ∈
      Ideal.span (OMA.S_mo_151304.gens K n d) := by
    have key : ∀ k (i : Fin (n+1)), i.val + k = n →
        (MvPolynomial.X i : MvPolynomial (Fin (n+1)) K) - MvPolynomial.X (Fin.last n) ^ (d^k)
          ∈ Ideal.span (OMA.S_mo_151304.gens K n d) := by
      intro k
      induction k with
      | zero =>
        intro i hi
        have : i = Fin.last n := Fin.ext (by simpa using hi)
        simp [this]
      | succ k ih =>
        intro i hi
        have hin : i.val < n := by omega
        let j : Fin n := ⟨i.val, hin⟩
        have h1 : (MvPolynomial.X j.castSucc - MvPolynomial.X j.succ ^ d : MvPolynomial (Fin (n+1)) K)
            ∈ Ideal.span (OMA.S_mo_151304.gens K n d) :=
          Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
        have h2 := ih j.succ (by simp [j]; omega)
        have h3 := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ d) h2
        have := Ideal.add_mem _ h1 h3
        have ej : j.castSucc = i := Fin.ext rfl
        rw [ej, ← pow_mul, ← pow_succ] at this
        simpa using this
    have h := key n 0 (by simp)
    have h0 : (MvPolynomial.X 0 : MvPolynomial (Fin (n+1)) K) ∈ Ideal.span (OMA.S_mo_151304.gens K n d) :=
      Ideal.subset_span (Set.mem_insert _ _)
    simpa using Ideal.sub_mem _ h0 h
  obtain ⟨g, hg, hg0, hle⟩ := hGB _ mem (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  refine ⟨g, hg, ?_⟩
  have hdeg : MonomialOrder.lex.degree ((MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n+1)) K) ^ (d^n))
      = Finsupp.single (Fin.last n) (d^n) := by
    rw [MvPolynomial.X_pow_eq_monomial, MonomialOrder.degree_monomial, if_neg one_ne_zero]
  rw [hdeg] at hle
  have only : ∀ c ∈ g.support, c = Finsupp.single (Fin.last n) (c (Fin.last n)) := by
    intro c hc
    have h1 := le_trans (MonomialOrder.lex.le_degree hc) (MonomialOrder.lex.toSyn_monotone hle)
    rw [MonomialOrder.lex_le_iff] at h1
    have hz : ∀ i, i ≠ Fin.last n → c i = 0 := by
      by_contra hne
      push Not at hne
      have ex : (Finset.univ.filter (fun i => i ≠ Fin.last n ∧ c i ≠ 0)).Nonempty := by
        obtain ⟨i, hi⟩ := hne
        exact ⟨i, by simpa using hi⟩
      set i := (Finset.univ.filter (fun i => i ≠ Fin.last n ∧ c i ≠ 0)).min' ex with hi
      have him := Finset.min'_mem _ ex
      rw [← hi, Finset.mem_filter] at him
      apply not_lt.2 h1
      rw [Finsupp.Lex.lt_iff]
      refine ⟨i, fun j hj => ?_, ?_⟩
      · have hjl : j ≠ Fin.last n := ne_of_lt (lt_of_lt_of_le hj (Fin.le_last _))
        have : c j = 0 := by
          by_contra hcj
          exact absurd (Finset.min'_le (Finset.univ.filter (fun i => i ≠ Fin.last n ∧ c i ≠ 0)) j
            (by simp [hjl, hcj])) (not_le.2 hj)
        simp [this, Finsupp.single_eq_of_ne hjl]
      · simp [Finsupp.single_eq_of_ne him.2.1]
        exact Nat.pos_of_ne_zero him.2.2
    ext i
    by_cases h : i = Fin.last n
    · subst h; simp
    · rw [hz i h, Finsupp.single_eq_of_ne h]
  obtain ⟨c, hc⟩ := MvPolynomial.support_nonempty.2 hg0
  have hφm : ∀ e ∈ g.support, φ (MvPolynomial.monomial e (g.coeff e))
      = Polynomial.monomial (e (Fin.last n)) (g.coeff e) := by
    intro e he
    conv_lhs => arg 2; arg 1; arg 1; rw [only e he]
    rw [← MvPolynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp [φ, ← only e he]
  have hco : (φ g).coeff (c (Fin.last n)) = g.coeff c := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum, Polynomial.finset_sum_coeff, Finset.sum_eq_single c]
    · rw [hφm c hc, Polynomial.coeff_monomial, if_pos rfl]
    · intro e he hne
      rw [hφm e he, Polynomial.coeff_monomial, if_neg]
      intro h
      apply hne
      rw [only e he, only c hc, h]
    · exact fun h => absurd hc h
  have hge : d^n ≤ c (Fin.last n) := by
    by_contra h
    have := Polynomial.X_pow_dvd_iff.1 (hI g (hG g hg)) _ (not_le.1 h)
    rw [hco] at this
    exact MvPolynomial.mem_support_iff.1 hc this
  have := MvPolynomial.le_totalDegree hc
  rw [only c hc, Finsupp.sum_single_index rfl] at this
  exact le_trans hge this
