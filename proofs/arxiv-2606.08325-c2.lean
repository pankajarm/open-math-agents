import OMAStatements.S_arxiv_2606_08325_c2
import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace L3KE7

/-- A rational number is not absolutely normal: with `b = 2` and `h` the denominator, every
term of the Weyl mean is `1`. -/
lemma notAN (r : ℚ) : ¬ OMA.S_arxiv_2606_08325_c2.AbsolutelyNormal (r : ℝ) := by
  intro h
  have hd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have ht := h 2 r.den le_rfl hd
  have hr : (r.den : ℝ) * (r : ℝ) = (r.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num r
  have hterm : ∀ j : ℕ, Complex.exp
      (((2 * Real.pi * ((r.den : ℤ) : ℝ) * ((2 : ℕ) : ℝ) ^ j * (r : ℝ) : ℝ) : ℂ) * Complex.I)
      = 1 := by
    intro j
    have key : (2 * Real.pi * ((r.den : ℤ) : ℝ) * ((2 : ℕ) : ℝ) ^ j * (r : ℝ) : ℝ)
        = ((r.num * 2 ^ j : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linear_combination (2 * Real.pi * 2 ^ j) * hr
    rw [key]
    have := Complex.exp_int_mul_two_pi_mul_I (r.num * 2 ^ j)
    rw [← this]
    congr 1
    push_cast
    ring
  have h1 : ∀ N, 1 ≤ N → OMA.S_arxiv_2606_08325_c2.weylMean 2 r.den (r : ℝ) N = 1 := by
    intro N hN
    unfold OMA.S_arxiv_2606_08325_c2.weylMean
    rw [Finset.sum_congr rfl (fun j _ => hterm j)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast (show N ≠ 0 by omega))
  have h2 : Tendsto (OMA.S_arxiv_2606_08325_c2.weylMean 2 r.den (r : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN using (h1 N hN).symm)
  exact one_ne_zero (tendsto_nhds_unique h2 ht)

/-- Finitely many nonzero digits give a dyadic rational. -/
lemma dyadic {Ω : Type} (ξ : ℕ → Ω → Bool) (ω : Ω) (K : ℕ)
    (H : ∀ n, K ≤ n → ξ n ω = false) :
    ∃ q : ℚ, OMA.S_arxiv_2606_08325_c2.binaryValue ξ ω = q := by
  unfold OMA.S_arxiv_2606_08325_c2.binaryValue
  rw [tsum_eq_sum (s := Finset.range K) (fun b hb => by
    simp only [Finset.mem_range, not_lt] at hb
    simp [H b hb])]
  refine ⟨∑ j ∈ Finset.range K, (if ξ j ω then 1 else 0) / (2 : ℚ) ^ (j + 1), ?_⟩
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma polyRat (Q : Polynomial ℚ) (q : ℚ) :
    (Q.map (algebraMap ℚ ℝ)).eval (q : ℝ) = ((Q.eval q : ℚ) : ℝ) := by
  rw [Polynomial.eval_map, ← eq_ratCast (algebraMap ℚ ℝ) q, Polynomial.eval₂_at_apply,
    eq_ratCast]

lemma flipv {Ω : Type} (ξ : ℕ → Ω → Bool) (ω : Ω) :
    OMA.S_arxiv_2606_08325_c2.binaryValue (fun j ω => !ξ j ω) ω
      = 1 - OMA.S_arxiv_2606_08325_c2.binaryValue ξ ω := by
  unfold OMA.S_arxiv_2606_08325_c2.binaryValue
  have hle : ∀ j : ℕ, (1 : ℝ) / 2 ^ (j + 1) ≤ (1 / 2) ^ j := by
    intro j
    rw [pow_succ, one_div_pow]
    have : (0 : ℝ) < 2 ^ j := by positivity
    rw [div_le_div_iff₀ (by positivity) this]
    nlinarith
  have hg : Summable (fun j : ℕ => (1 : ℝ) / 2 ^ (j + 1)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hle summable_geometric_two
  have hs : Summable (fun j : ℕ => (if ξ j ω then (1 : ℝ) else 0) / 2 ^ (j + 1)) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hg
    · split_ifs <;> positivity
    · split_ifs <;> simp
  have h1 : ∑' j : ℕ, (1 : ℝ) / 2 ^ (j + 1) = 1 := by
    have e1 : (fun j : ℕ => (1 : ℝ) / 2 ^ (j + 1)) = fun n : ℕ => (1 : ℝ) / 2 / 2 ^ n := by
      funext j
      rw [pow_succ]
      field_simp
    rw [e1]
    exact tsum_geometric_two' 1
  have e : (fun j : ℕ => (if (!ξ j ω) then (1 : ℝ) else 0) / 2 ^ (j + 1))
      = fun j => (1 : ℝ) / 2 ^ (j + 1) - (if ξ j ω then (1 : ℝ) else 0) / 2 ^ (j + 1) := by
    funext j
    cases ξ j ω <;> simp
  rw [e, hg.tsum_sub hs, h1]

/-- Borel–Cantelli: summable `pⱼ` makes every rational polynomial image non-normal. -/
lemma summ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → Bool) (p : ℕ → ℝ) (hp : ∀ j, p j = (μ {ω | ξ j ω = true}).toReal)
    (hsumm : Summable p) :
    ∀ᵐ ω ∂μ, ∀ Q : Polynomial ℚ, ¬ OMA.S_arxiv_2606_08325_c2.AbsolutelyNormal
      ((Q.map (algebraMap ℚ ℝ)).eval (OMA.S_arxiv_2606_08325_c2.binaryValue ξ ω)) := by
  have hμs : ∀ j, μ {ω | ξ j ω = true} = ENNReal.ofReal (p j) := fun j => by
    rw [hp j, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hnn : ∀ j, 0 ≤ p j := fun j => by rw [hp j]; exact ENNReal.toReal_nonneg
  have hsum : ∑' j, μ {ω | ξ j ω = true} ≠ ⊤ := by
    simp_rw [hμs]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsumm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω
  have H : ∀ n, K ≤ n → ξ n ω = false := fun n hn => by
    have := hK n hn
    simpa using this
  obtain ⟨q, hq⟩ := dyadic ξ ω K H
  intro Q
  rw [hq, polyRat]
  exact notAN _

lemma part1 {Ω : Type} (ξ : ℕ → Ω → Bool) (P : Polynomial ℝ) (ω : Ω) :
    OMA.S_arxiv_2606_08325_c2.binaryValue (fun j ω => !ξ j ω) ω
        = 1 - OMA.S_arxiv_2606_08325_c2.binaryValue ξ ω ∧
      P.eval (OMA.S_arxiv_2606_08325_c2.binaryValue (fun j ω => !ξ j ω) ω)
        = (P.comp (1 - Polynomial.X)).eval (OMA.S_arxiv_2606_08325_c2.binaryValue ξ ω) ∧
      (P.comp (1 - Polynomial.X)).natDegree = P.natDegree := by
  refine ⟨flipv ξ ω, ?_, ?_⟩
  · rw [Polynomial.eval_comp, flipv ξ ω]
    simp
  · rw [Polynomial.natDegree_comp]
    have : (1 - Polynomial.X : Polynomial ℝ).natDegree = 1 := by
      rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by simp)]
      exact Polynomial.natDegree_X
    rw [this, mul_one]

end L3KE7

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_08325_c2.main := by
  intro Ω _ μ _ ξ p hξ hp
  have hms : ∀ j, MeasurableSet {ω | ξ j ω = true} := fun j => by
    have : MeasurableSet (ξ j ⁻¹' {true}) := hξ j MeasurableSpace.measurableSet_top
    exact this
  refine ⟨fun P ω => L3KE7.part1 ξ P ω, fun hs => L3KE7.summ μ ξ p hp hs, fun hs => ?_⟩
  set ξ' : ℕ → Ω → Bool := fun j ω => !ξ j ω with hξ'
  have hp' : ∀ j, 1 - p j = (μ {ω | ξ' j ω = true}).toReal := by
    intro j
    have hset : {ω | ξ' j ω = true} = {ω | ξ j ω = true}ᶜ := by
      ext ω
      simp [hξ']
    rw [hset, prob_compl_eq_one_sub (hms j), ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, hp j]
  filter_upwards [L3KE7.summ μ ξ' (fun j => 1 - p j) hp' hs] with ω hω
  intro Q
  have hX : OMA.S_arxiv_2606_08325_c2.binaryValue ξ ω
      = 1 - OMA.S_arxiv_2606_08325_c2.binaryValue ξ' ω := by
    rw [← L3KE7.flipv ξ' ω]
    simp [hξ']
  have e : (Q.map (algebraMap ℚ ℝ)).eval (OMA.S_arxiv_2606_08325_c2.binaryValue ξ ω)
      = ((Q.comp (1 - Polynomial.X)).map (algebraMap ℚ ℝ)).eval
          (OMA.S_arxiv_2606_08325_c2.binaryValue ξ' ω) := by
    rw [Polynomial.map_comp, Polynomial.eval_comp, hX]
    simp
  rw [e]
  exact hω _
