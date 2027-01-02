import OMAStatements.S_mo_67506_c2
import Mathlib

namespace K67w7_67506
open OMA.S_mo_67506_c2 NumberField nonZeroDivisors MeasureTheory ProbabilityTheory Filter Topology

variable (K : Type) [Field K] [NumberField K]

/-- number of ideals of norm `n` -/
private noncomputable def cnt (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

private noncomputable def w (s : ℝ) (I : NonzeroIdeal K) : ENNReal :=
  ENNReal.ofReal ((Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s))

private lemma norm_ne (I : NonzeroIdeal K) : Ideal.absNorm (I : Ideal (𝓞 K)) ≠ 0 := by
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact nonZeroDivisors.coe_ne_zero I

private lemma summ {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  have h1 := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 1, ((t : ℂ) - 1) * dedekindZeta K t ≠ 0 :=
    h1.eventually_ne (by exact_mod_cast dedekindZeta_residue_ne_zero K)
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 1, t < s := nhdsWithin_le_nhds (Iio_mem_nhds hs)
  obtain ⟨t, ht, hts⟩ := (h2.and h3).exists
  have h4 : dedekindZeta K t ≠ 0 := right_ne_zero_of_mul ht
  have h5 : LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) t := by
    by_contra h
    exact h4 (tsum_eq_zero_of_not_summable h)
  exact h5.of_re_le_re (by simpa using hts.le)

private noncomputable def a (s : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else cnt K n * (n : ℝ) ^ (-s)

private lemma term_eq (s : ℝ) (n : ℕ) :
    LSeries.term (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s n = (a K s n : ℂ) := by
  rw [LSeries.term_def, a]
  split_ifs with h
  · simp
  · rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rw [Complex.cpow_neg, div_eq_mul_inv]
    rfl

private lemma a_nonneg (s : ℝ) (n : ℕ) : 0 ≤ a K s n := by
  rw [a]; split_ifs <;> positivity

private lemma a_summ {s : ℝ} (hs : 1 < s) : Summable (a K s) := by
  have := summ K hs
  rw [LSeriesSummable, funext (term_eq K s)] at this
  exact_mod_cast this

private lemma zeta_eq (s : ℝ) : dedekindZeta K s = ((∑' n, a K s n : ℝ) : ℂ) := by
  rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
  exact tsum_congr (term_eq K s)

private lemma fiber (s : ℝ) (n : ℕ) :
    ∑' I : (fun I : NonzeroIdeal K => Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n}, w K s I
      = ENNReal.ofReal (a K s n) := by
  have h : ∀ I : (fun I : NonzeroIdeal K => Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n},
      w K s I = ENNReal.ofReal ((n : ℝ) ^ (-s)) := by
    rintro ⟨I, hI⟩
    have : Ideal.absNorm (I : Ideal (𝓞 K)) = n := hI
    simp only [w, this]
  rw [tsum_congr h, a]
  split_ifs with hn
  · subst hn
    have : IsEmpty ((fun I : NonzeroIdeal K => Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {0}) :=
      ⟨fun ⟨I, hI⟩ => norm_ne K I hI⟩
    simp
  · have e : ((fun I : NonzeroIdeal K => Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n}) ≃
        {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      { toFun := fun I => ⟨I.1.1, I.2⟩
        invFun := fun I => ⟨⟨I.1, mem_nonZeroDivisors_of_ne_zero (fun h0 => hn (by
          rw [← I.2, h0]; exact Ideal.absNorm_bot))⟩, I.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      Ideal.finite_setOfPred_absNorm_eq n
    have hfin' := Finite.of_equiv _ e.symm
    have := Fintype.ofFinite ((fun I : NonzeroIdeal K => Ideal.absNorm (I : Ideal (𝓞 K))) ⁻¹' {n})
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_congr e, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rfl

private lemma total {s : ℝ} (hs : 1 < s) :
    ∑' I, w K s I = ENNReal.ofReal (∑' n, a K s n) := by
  rw [← ENNReal.tsum_fiberwise (w K s) (fun I : NonzeroIdeal K => Ideal.absNorm (I : Ideal (𝓞 K))),
    tsum_congr (fiber K s), ENNReal.ofReal_tsum_of_nonneg (a_nonneg K s) (a_summ K hs)]

private lemma w_mul (s : ℝ) (I J : NonzeroIdeal K) : w K s (J * I) = w K s J * w K s I := by
  rw [w, w, w, ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  simp

private lemma mult (s : ℝ) (J : NonzeroIdeal K) :
    ∑' I, Set.indicator {I : NonzeroIdeal K | (J : Ideal (𝓞 K)) ∣ I} (w K s) I
      = w K s J * ∑' I, w K s I := by
  have hinj : Function.Injective (fun I : NonzeroIdeal K => J * I) := by
    intro I I' h
    have h' := congrArg (Subtype.val) h
    exact Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero J) h')
  rw [← hinj.tsum_eq, ← ENNReal.tsum_mul_left]
  · refine tsum_congr fun I => ?_
    rw [Set.indicator_of_mem, w_mul]
    exact ⟨I, rfl⟩
  · intro I hI
    have h1 : I ∈ {I : NonzeroIdeal K | (J : Ideal (𝓞 K)) ∣ I} := Set.mem_of_indicator_ne_zero hI
    obtain ⟨L, hL⟩ := h1
    refine ⟨⟨L, mem_nonZeroDivisors_of_ne_zero ?_⟩, Subtype.ext hL.symm⟩
    rintro rfl
    exact nonZeroDivisors.coe_ne_zero I (by rw [hL, mul_zero])

end K67w7_67506

open OMA.S_mo_67506_c2 K67w7_67506 NumberField nonZeroDivisors MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_67506_c2.main := by
  intro K _ _ s hs
  set Z := ∑' n, a K s n with hZ
  have hz : dedekindZeta K s = (Z : ℂ) := zeta_eq K s
  have hZpos : 0 < Z := by
    refine (a_summ K hs).tsum_pos (a_nonneg K s) 1 ?_
    have : cnt K 1 ≠ 0 := by
      have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} :=
        Ideal.finite_setOfPred_absNorm_eq 1
      have : Nonempty {I : Ideal (𝓞 K) // Ideal.absNorm I = 1} := ⟨⟨⊤, Ideal.absNorm_top⟩⟩
      exact Nat.card_pos.ne'
    simp only [a, one_ne_zero, if_false, Nat.cast_one, Real.one_rpow, mul_one]
    positivity
  have hre : (dedekindZeta K s).re = Z := by rw [hz]; simp
  have hc0 : ENNReal.ofReal Z ≠ 0 := by simpa using hZpos
  let q : NonzeroIdeal K → ENNReal := fun I => w K s I * (ENNReal.ofReal Z)⁻¹
  have hq : ∑' I, q I = 1 := by
    rw [ENNReal.tsum_mul_right, total K hs, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top]
  let p : PMF (NonzeroIdeal K) := ⟨q, by rw [← hq]; exact ENNReal.summable.hasSum⟩
  have hp : ∀ I, p I = w K s I * (ENNReal.ofReal Z)⁻¹ := fun I => rfl
  have hJ : ∀ J : NonzeroIdeal K, p.toMeasure {I | (J : Ideal (𝓞 K)) ∣ I} = w K s J := by
    intro J
    rw [p.toMeasure_apply]
    have : ∀ I, Set.indicator {I : NonzeroIdeal K | (J : Ideal (𝓞 K)) ∣ I} p I =
        Set.indicator {I : NonzeroIdeal K | (J : Ideal (𝓞 K)) ∣ I} (w K s) I * (ENNReal.ofReal Z)⁻¹ := by
      intro I
      by_cases h : I ∈ {I : NonzeroIdeal K | (J : Ideal (𝓞 K)) ∣ I}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hp]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [tsum_congr this, ENNReal.tsum_mul_right, mult, total K hs, mul_assoc,
      ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, mul_one]
    exact MeasurableSpace.measurableSet_top
  refine ⟨by rw [hre]; exact hZpos, by rw [hz]; simp, p.toMeasure, inferInstance, ?_, hJ, ?_⟩
  · intro I
    rw [p.toMeasure_apply_singleton _ trivial, hp, hre, ENNReal.ofReal_div_of_pos hZpos, div_eq_mul_inv]
    rfl
  · intro k
    let Q : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → NonzeroIdeal K := fun v =>
      ⟨v.asIdeal ^ k v, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ v.ne_bot)⟩
    refine ⟨?_, ?_⟩
    · rw [iIndepSet_iff_meas_biInter (fun _ => MeasurableSpace.measurableSet_top)]
      intro S
      have hset : (⋂ v ∈ S, {I : NonzeroIdeal K | v.asIdeal ^ k v ∣ (I : Ideal (𝓞 K))}) =
          {I : NonzeroIdeal K | ((∏ v ∈ S, Q v : NonzeroIdeal K) : Ideal (𝓞 K)) ∣ I} := by
        ext I
        simp only [Set.mem_iInter, Set.mem_setOf_eq, Submonoid.coe_finset_prod]
        constructor
        · intro h
          refine Finset.prod_dvd_of_coprime ?_ h
          intro u _ v _ huv
          have hu := u.isMaximal
          have hv := v.isMaximal
          exact (Ideal.isCoprime_of_isMaximal (fun h => huv
            (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
        · intro h v hv
          exact (Finset.dvd_prod_of_mem (fun v => (Q v : Ideal (𝓞 K))) hv).trans h
      rw [hset, hJ, Finset.prod_congr rfl (fun v _ => hJ (Q v))]
      clear hset
      induction S using Finset.cons_induction with
      | empty => simp [w]
      | cons v S hv ih =>
        rw [Finset.prod_cons, Finset.prod_cons, w_mul, ih]
    · intro v
      have := hJ (Q v)
      refine this.trans ?_
      simp only [w, Q, map_pow, Nat.cast_pow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 2
      ring
