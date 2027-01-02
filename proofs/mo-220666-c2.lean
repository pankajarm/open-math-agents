import OMAStatements.S_mo_220666_c2
import Mathlib

namespace P220666

open OMA.S_mo_220666_c2 Polynomial

variable {K : Type} [Field K]

/-- A nonzero one-variable power series is a monomial times a unit. -/
lemma mono_unit (d : MvPowerSeries Unit K) (hd : d ≠ 0) :
    ∃ (e : Unit →₀ ℕ) (u : MvPowerSeries Unit K), IsUnit u ∧ d = MvPowerSeries.monomial e 1 * u := by
  let d' : PowerSeries K := d
  have hd' : d' ≠ 0 := hd
  refine ⟨Finsupp.single () d'.order.toNat, d'.divXPowOrder,
    PowerSeries.isUnit_divided_by_X_pow_order hd', ?_⟩
  have h : PowerSeries.X ^ d'.order.toNat * d'.divXPowOrder = d' :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  rw [PowerSeries.X_pow_eq] at h
  exact h.symm

lemma discr_quad {R : Type} [CommRing R] [Nontrivial R] (c : R) :
    (X ^ 2 - C c : R[X]).discr = 4 * c := by
  rw [discr_of_degree_eq_two (degree_X_pow_sub_C (by norm_num) c)]
  simp [coeff_X_pow, coeff_C]

lemma monic_quad {R : Type} [CommRing R] (c : R) : (X ^ 2 - C c : R[X]).Monic :=
  monic_X_pow_sub_C c (by norm_num)

lemma sqfree_frac {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {F : R[X]}
    (hF : F.Monic) (hs : Squarefree F) : Squarefree (F.map (algebraMap R (FractionRing R))) := by
  intro G hG
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hG0 : G ≠ 0 := by
    rintro rfl
    exact (hF.map (algebraMap R (FractionRing R))).ne_zero (by simpa using hG)
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing R) hF
    ((dvd_mul_right G G).trans hG)
  have hlc : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG0
  have hu : IsUnit (C G.leadingCoeff) := isUnit_C.2 hlc.isUnit
  have hgm : g.Monic := by
    apply monic_of_injective hinj
    have h1 := congrArg leadingCoeff hg
    rw [leadingCoeff_mul, leadingCoeff_C] at h1
    exact mul_right_cancel₀ hlc (by rw [h1, one_mul])
  have hdvd : (g * g).map (algebraMap R (FractionRing R)) ∣ F.map (algebraMap R (FractionRing R)) := by
    refine dvd_trans ?_ hG
    rw [Polynomial.map_mul]
    exact mul_dvd_mul ⟨_, hg.symm⟩ ⟨_, hg.symm⟩
  have := hs g ((map_dvd_map _ hinj (hgm.mul hgm)).1 hdvd)
  rw [← hg]
  exact (this.map (mapRingHom _)).mul hu

lemma discr_ne_zero {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CharZero R]
    {F : R[X]} (hF : F.Monic) (hs : Squarefree F) : F.discr ≠ 0 := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have : CharZero (FractionRing R) := charZero_of_injective_algebraMap hinj
  by_cases h0 : F.natDegree = 0
  · rw [hF.natDegree_eq_zero.1 h0, ← C_1, discr_C]; exact one_ne_zero
  have hdeg : 0 < F.degree := natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero h0)
  have hsep := PerfectField.separable_iff_squarefree.2 (sqfree_frac hF hs)
  have hr := resultant_ne_zero _ _ hsep
  intro hd
  apply hr
  have h1 := resultant_deriv hdeg
  rw [hd, mul_zero] at h1
  have h2 : (derivative F).natDegree = F.natDegree - 1 := by
    have h3 := degree_derivative_eq F (Nat.pos_of_ne_zero h0)
    exact natDegree_eq_of_degree_eq_some h3
  rw [derivative_map, natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map, h2, h1, map_zero]

end P220666

open OMA.S_mo_220666_c2 P220666 in
theorem OMA.solution : type_of% @OMA.S_mo_220666_c2.main := by
  intro K _ _
  have h4 : (4 : K) ≠ 0 := by norm_num
  refine ⟨fun F hF hs => ⟨hF, ?_⟩, fun n t a => ⟨monic_quad _, ?_⟩, fun m f g => ?_, fun n => ?_⟩
  · have : IsDomain (MvPowerSeries Unit K) := inferInstanceAs (IsDomain (PowerSeries K))
    have : IsIntegrallyClosed (MvPowerSeries Unit K) :=
      inferInstanceAs (IsIntegrallyClosed (PowerSeries K))
    have : CharZero (MvPowerSeries Unit K) :=
      charZero_of_injective_algebraMap (R := K) (MvPowerSeries.C_injective (σ := Unit) (R := K))
    exact mono_unit _ (discr_ne_zero hF hs)
  · rw [doubleCoverGerm, discr_quad]
    apply mono_unit
    have hp : anFibre n t ≠ 0 := by
      have : (anFibre n t).coeff (n + 1) = 1 := by
        rw [anFibre, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Finset.sum_eq_zero]
        · simp
        · intro i _
          rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      intro h; rw [h] at this; simp at this
    have hq : (anFibre n t).comp (Polynomial.X + Polynomial.C a) ≠ 0 := by
      intro h
      rcases Polynomial.comp_eq_zero_iff.1 h with h | ⟨-, h⟩
      · exact hp h
      · have := congrArg (fun q => Polynomial.coeff q 1) h
        simp [Polynomial.coeff_C] at this
    have hq' : (((anFibre n t).comp (Polynomial.X + Polynomial.C a) : Polynomial K) :
        PowerSeries K) ≠ 0 := by
      simpa using hq
    have h4' : (4 : PowerSeries K) ≠ 0 := by
      intro h
      have := congrArg (PowerSeries.constantCoeff (R := K)) h
      rw [map_ofNat, map_zero] at this
      exact h4 this
    exact mul_ne_zero h4' hq'
  · rintro ⟨p, -, hp⟩
    have := hp (Sum.inr 0)
    have hr : ∀ q : MvPolynomial (Fin 2) K,
        MvPolynomial.pderiv (Sum.inr 0 : Fin 2 ⊕ Fin (m + 1)) (MvPolynomial.rename Sum.inl q) = 0 := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp, MvPolynomial.pderiv_X]
    have hx : ∀ i : Fin m, MvPolynomial.pderiv (Sum.inr 0 : Fin 2 ⊕ Fin (m + 1))
        (MvPolynomial.X (R := K) (Sum.inr i.succ)) = 0 := by
      intro i
      rw [MvPolynomial.pderiv_X_of_ne]
      simp [Fin.succ_ne_zero]
    simp [totalSpace, hr, hx] at this
  · classical
    rintro ⟨-, e, u, hu, h⟩
    rw [discr_quad] at h
    have e4 : (4 : MvPowerSeries (Fin 2) K) = MvPowerSeries.C 4 := (map_ofNat _ 4).symm
    have key : ∀ m : Fin 2 →₀ ℕ, MvPowerSeries.coeff m
        (4 * (MvPowerSeries.X 0 ^ (n + 1) + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K)) ≠ 0 →
        e ≤ m := by
      intro m hm
      rw [h, MvPowerSeries.coeff_monomial_mul] at hm
      by_contra hc
      exact hm (if_neg hc)
    have s1 : e ≤ Finsupp.single 0 (n + 1) := by
      apply key
      rw [e4, MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X,
        if_pos rfl, if_neg]
      · simpa using h4
      · intro hh
        have := DFunLike.congr_fun hh 1
        simp at this
    have s2 : e ≤ Finsupp.single 1 1 := by
      apply key
      rw [e4, MvPowerSeries.coeff_C_mul, map_add, MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X,
        if_pos rfl, if_neg]
      · simpa using h4
      · intro hh
        have := DFunLike.congr_fun hh 1
        simp at this
    have he : e = 0 := by
      ext i
      fin_cases i
      · simpa using s2 0
      · simpa using s1 1
    subst he
    have h0 := congrArg (MvPowerSeries.constantCoeff (σ := Fin 2) (R := K)) h
    have hu0 := (MvPowerSeries.isUnit_iff_constantCoeff.1 hu).ne_zero
    simp at h0
    exact hu0 h0.symm
