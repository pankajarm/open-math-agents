import OMAStatements.S_mo_194610
import Mathlib

namespace OMA.W3007

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Cauchy–Schwarz on an interval. -/
theorem cs_interval (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume a b) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  rcases eq_or_lt_of_le hab with h | h
  · subst h; simp
  set I1 := ∫ x in a..b, g x
  set I2 := ∫ x in a..b, g x ^ 2
  set L := b - a with hL
  have hLpos : 0 < L := by rw [hL]; linarith
  set m := I1 / L
  have hconst : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume a b := intervalIntegrable_const
  have hlin : IntervalIntegrable (fun x => 2 * m * g x) volume a b := hg.const_mul _
  have hnn : 0 ≤ ∫ x in a..b, (g x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hexp : (fun x => (g x - m) ^ 2) = fun x => (g x ^ 2 - 2 * m * g x) + m ^ 2 := by
    funext x; ring
  rw [hexp, intervalIntegral.integral_add (hg2.sub hlin) hconst,
    intervalIntegral.integral_sub hg2 hlin, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnn
  simp only [smul_eq_mul] at hnn
  rw [← hL] at hnn
  have key : I2 - 2 * m * I1 + L * m ^ 2 = I2 - I1 ^ 2 / L := by
    simp only [m]; field_simp; ring
  rw [key] at hnn
  have : I1 ^ 2 / L ≤ I2 := by linarith
  rw [div_le_iff₀ hLpos] at this
  linarith

/-- Partition points. -/
noncomputable def tp (T : ℝ≥0) (N : ℕ) (i : ℕ) : ℝ≥0 := (i : ℝ≥0) * T / N

theorem tp_coe (T : ℝ≥0) (N : ℕ) (i : ℕ) : ((tp T N i : ℝ≥0) : ℝ) = i * T / N := by
  simp [tp]

theorem tp_le (T : ℝ≥0) (N : ℕ) (hN : 0 < N) (i : ℕ) (hi : i ≤ N) : tp T N i ≤ T := by
  rw [← NNReal.coe_le_coe, tp_coe]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_le_iff₀ hN']
  have : (i : ℝ) ≤ N := by exact_mod_cast hi
  nlinarith [T.2]

theorem tp_mono (T : ℝ≥0) (N : ℕ) (i j : ℕ) (hij : i ≤ j) : (tp T N i : ℝ) ≤ tp T N j := by
  rw [tp_coe, tp_coe]
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hT : (0 : ℝ) ≤ T := T.2
  have hN : (0 : ℝ) ≤ N := by positivity
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hT) hN

theorem tp_step (T : ℝ≥0) (N : ℕ) (i : ℕ) :
    (tp T N (i + 1) : ℝ) - tp T N i = T / N := by
  rw [tp_coe, tp_coe]; push_cast; ring

theorem path_bound (T : ℝ≥0) (N : ℕ) (hN : 0 < N) (g : ℝ → ℝ)
    (hg : IntegrableOn g (Set.Ioc 0 (T : ℝ)))
    (hg2 : IntegrableOn (fun x => g x ^ 2) (Set.Ioc 0 (T : ℝ)))
    (b : ℝ≥0 → ℝ) (hb : ∀ t : ℝ≥0, t ≤ T → b t = ∫ s in (0 : ℝ)..(t : ℝ), g s) :
    ∑ i ∈ Finset.range N, (b (tp T N (i + 1)) - b (tp T N i)) ^ 2 ≤
      ((T : ℝ) / N) * ∫ x in Set.Ioc 0 (T : ℝ), g x ^ 2 := by
  have hii : ∀ (f : ℝ → ℝ), IntegrableOn f (Set.Ioc 0 (T : ℝ)) →
      ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ T → IntervalIntegrable f volume x y := by
    intro f hf x y hx hxy hy
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact hf.mono_set (Set.Ioc_subset_Ioc hx hy)
  have hT0 : (0 : ℝ) ≤ T := T.2
  have htp0 : ∀ i, (0 : ℝ) ≤ tp T N i := fun i => (tp T N i).2
  have htpT : ∀ i, i ≤ N → (tp T N i : ℝ) ≤ T := fun i hi => by
    exact_mod_cast tp_le T N hN i hi
  have hstep : ∀ i < N, b (tp T N (i + 1)) - b (tp T N i) =
      ∫ s in (tp T N i : ℝ)..(tp T N (i + 1) : ℝ), g s := by
    intro i hi
    rw [hb _ (tp_le T N hN _ hi), hb _ (tp_le T N hN _ hi.le)]
    apply intervalIntegral.integral_interval_sub_left
    · exact hii g hg 0 _ le_rfl (htp0 _) (htpT _ hi)
    · exact hii g hg 0 _ le_rfl (htp0 _) (htpT _ hi.le)
  have hsum : ∑ i ∈ Finset.range N,
      ∫ s in (tp T N i : ℝ)..(tp T N (i + 1) : ℝ), g s ^ 2 =
      ∫ x in Set.Ioc 0 (T : ℝ), g x ^ 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i => (tp T N i : ℝ))]
    · have h0 : (tp T N 0 : ℝ) = 0 := by rw [tp_coe]; simp
      have hN' : (tp T N N : ℝ) = T := by
        rw [tp_coe]; have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
      rw [h0, hN', intervalIntegral.integral_of_le hT0]
    · intro k hk
      exact hii _ hg2 _ _ (htp0 _) (tp_mono T N _ _ (Nat.le_succ k)) (htpT _ hk)
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hstep i hi, ← tp_step T N i]
  apply cs_interval
  · exact tp_mono T N _ _ (Nat.le_succ i)
  · exact hii g hg _ _ (htp0 _) (tp_mono T N _ _ (Nat.le_succ i)) (htpT _ hi)
  · exact hii _ hg2 _ _ (htp0 _) (tp_mono T N _ _ (Nat.le_succ i)) (htpT _ hi)

theorem incr_sq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (s t : ℝ≥0) :
    Integrable (fun ω => (B s ω - B t ω) ^ 2) P ∧
      ∫ ω, (B s ω - B t ω) ^ 2 ∂P = dist (s : ℝ) t := by
  have hl := hB.toIsPreBrownianReal.hasLaw_sub s t
  have hm : MemLp (B s - B t) 2 P := hl.hasGaussianLaw.memLp_two
  refine ⟨hm.integrable_sq, ?_⟩
  have hint : P[B s - B t] = 0 := by
    rw [hl.integral_eq, integral_id_gaussianReal]
  have hv := hl.variance_eq
  rw [variance_id_gaussianReal, variance_of_integral_eq_zero hl.aemeasurable hint] at hv
  simpa using hv

end OMA.W3007

open MeasureTheory ProbabilityTheory in
open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_194610.main := by
  intro Ω _ P B hB T hT ⟨G, hG, hae⟩
  have hGm : AEStronglyMeasurable G P := hG.1
  have hint : Integrable (fun ω => ‖G ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hGm).1 hG
  set C := ∫ ω, ‖G ω‖ ^ 2 ∂P
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hNpos : 0 < N := by
    have : 0 ≤ C := integral_nonneg (fun _ => sq_nonneg _)
    exact_mod_cast (this.trans_lt hN)
  -- pathwise bound
  have hpath : ∀ᵐ ω ∂P,
      ∑ i ∈ Finset.range N, (B (OMA.W3007.tp T N (i + 1)) ω - B (OMA.W3007.tp T N i) ω) ^ 2
        ≤ ((T : ℝ) / N) * ‖G ω‖ ^ 2 := by
    filter_upwards [hae] with ω hω
    have hmem : MemLp (G ω : ℝ → ℝ) 2 (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) :=
      Lp.memLp (G ω)
    have hg : IntegrableOn (G ω : ℝ → ℝ) (Set.Ioc 0 (T : ℝ)) :=
      hmem.integrable one_le_two
    have hg2 : IntegrableOn (fun x => (G ω : ℝ → ℝ) x ^ 2) (Set.Ioc 0 (T : ℝ)) :=
      hmem.integrable_sq
    have hb := OMA.W3007.path_bound T N hNpos (G ω) hg hg2 (fun t => B t ω) hω
    have hnorm : ‖G ω‖ ^ 2 = ∫ x in Set.Ioc 0 (T : ℝ), (G ω : ℝ → ℝ) x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      congr 1
      funext x
      simp [sq]
    rw [hnorm]
    exact hb
  have hint_sum : Integrable (fun ω => ∑ i ∈ Finset.range N,
      (B (OMA.W3007.tp T N (i + 1)) ω - B (OMA.W3007.tp T N i) ω) ^ 2) P :=
    integrable_finsetSum _ (fun i _ => (OMA.W3007.incr_sq P B hB _ _).1)
  have hle := integral_mono_ae hint_sum (hint.const_mul ((T : ℝ) / N)) hpath
  rw [integral_finsetSum _ (fun i _ => (OMA.W3007.incr_sq P B hB _ _).1),
    integral_const_mul] at hle
  have hterm : ∀ i ∈ Finset.range N,
      ∫ ω, (B (OMA.W3007.tp T N (i + 1)) ω - B (OMA.W3007.tp T N i) ω) ^ 2 ∂P = (T : ℝ) / N := by
    intro i _
    rw [(OMA.W3007.incr_sq P B hB _ _).2, Real.dist_eq, OMA.W3007.tp_step, abs_of_nonneg]
    positivity
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have : (N : ℝ) * ((T : ℝ) / N) = T := by field_simp
  rw [this] at hle
  have h2 : (T : ℝ) / N * C < (T : ℝ) / N * N := by
    apply mul_lt_mul_of_pos_left hN (by positivity)
  have h3 : (T : ℝ) / N * N = T := by field_simp
  linarith
