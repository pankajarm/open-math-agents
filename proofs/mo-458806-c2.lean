import OMAStatements.S_mo_458806_c2
import Mathlib.Tactic

namespace WD458806

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- residue of `n` mod `p` as an element of `Fin p` -/
def res (n : ℤ) (p : Nat.Primes) : Fin p :=
  ⟨(n % (p : ℤ)).toNat, by
    have hp : (0 : ℤ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have h1 := Int.emod_nonneg n hp.ne'
    have h2 := Int.emod_lt_of_pos n hp
    omega⟩

lemma res_mem (n : ℤ) (p : Nat.Primes) :
    n ∈ OMA.S_mo_458806_c2.coset p (res n p) := by
  refine ⟨n / (p : ℤ), ?_⟩
  have hp : (0 : ℤ) < (p : ℕ) := by exact_mod_cast p.2.pos
  have h1 := Int.emod_nonneg n hp.ne'
  have h3 : (((res n p : Fin p) : ℕ) : ℤ) = n % (p : ℤ) := by
    simp only [res]; omega
  rw [h3]
  exact (Int.mul_ediv_add_emod n p).symm

lemma exists_sum_gt (c : ℝ) : ∃ S : Finset Nat.Primes, c < ∑ p ∈ S, (1 : ℝ) / (p : ℕ) := by
  by_contra h
  push Not at h
  exact Nat.Primes.not_summable_one_div
    (summable_of_sum_le (fun p => by positivity) h)

theorem bad_null (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (p : Nat.Primes) → Ω → Fin p)
    (hX : ∀ p, Measurable (X p))
    (hu : ∀ (p : Nat.Primes) (k : Fin p), μ {ω | X p ω = k} = 1 / (p : ℝ≥0∞))
    (hI : iIndepFun X μ) (n : ℤ) :
    μ (⋂ p : Nat.Primes, {ω | X p ω = res n p}ᶜ) = 0 := by
  set B := ⋂ p : Nat.Primes, {ω | X p ω = res n p}ᶜ with hB
  have hbound : ∀ S : Finset Nat.Primes,
      μ B ≤ ENNReal.ofReal (Real.exp (-∑ p ∈ S, (1 : ℝ) / (p : ℕ))) := by
    intro S
    have hsub : B ⊆ ⋂ p ∈ S, {ω | X p ω = res n p}ᶜ := by
      intro ω hω
      simp only [hB, Set.mem_iInter] at hω ⊢
      exact fun p _ => hω p
    refine (measure_mono hsub).trans ?_
    have key := hI.meas_biInter (S := S) (s := fun p => {ω | X p ω = res n p}ᶜ)
      (fun p _ => ⟨{k | k = res n p}ᶜ, trivial, rfl⟩)
    refine (le_of_eq key).trans ?_
    rw [← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun p _ => (Real.exp_pos _).le)]
    apply Finset.prod_le_prod' 
    intro p _
    have hm : MeasurableSet {ω | X p ω = res n p} := hX p (measurableSet_singleton (res n p))
    rw [measure_compl hm (measure_ne_top _ _), measure_univ, hu]
    have hp : (1 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.one_lt.le
    have h1 : (1 : ℝ≥0∞) / ((p : ℕ) : ℝ≥0∞) = ENNReal.ofReal (1 / ((p : ℕ) : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
    rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := Real.add_one_le_exp (-(1 / ((p : ℕ) : ℝ)))
    linarith
  by_contra h0
  have hr : 0 < (μ B).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  obtain ⟨S, hS⟩ := exists_sum_gt (-Real.log (μ B).toReal)
  have h1 : Real.exp (-∑ p ∈ S, (1 : ℝ) / (p : ℕ)) < (μ B).toReal := by
    rw [← Real.lt_log_iff_exp_lt hr]; linarith
  have h2 := hbound S
  have h3 : ENNReal.ofReal (Real.exp (-∑ p ∈ S, (1 : ℝ) / (p : ℕ))) < μ B := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal (Real.exp_pos _).le (measure_ne_top _ _)]
    exact h1
  exact absurd h2 (not_le.2 h3)

end WD458806

theorem OMA.solution : type_of% @OMA.S_mo_458806_c2.main := by
  intro Ω _ μ _ X hX hu hI
  apply MeasureTheory.lintegral_eq_zero_of_ae_eq_zero
  have hnull : μ (⋃ n : ℤ, ⋂ p : Nat.Primes, {ω | X p ω = WD458806.res n p}ᶜ) = 0 :=
    MeasureTheory.measure_iUnion_null (fun n => WD458806.bad_null Ω μ X hX hu hI n)
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null ?_ hnull
  intro ω hω
  simp only [Set.mem_setOf_eq, Pi.zero_apply] at hω
  have hne : ((⋃ p : Nat.Primes, OMA.S_mo_458806_c2.coset p (X p ω))ᶜ).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    apply hω
    simp [OMA.S_mo_458806_c2.missed, hc]
  obtain ⟨n, hn⟩ := hne
  simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_compl_iff, Set.mem_setOf_eq]
  refine ⟨n, fun p hp => hn ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨p, hp ▸ WD458806.res_mem n p⟩
