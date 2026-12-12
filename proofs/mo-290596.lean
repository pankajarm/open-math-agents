import OMAStatements.S_mo_290596
import Mathlib
-- Credit: @pankajarm
namespace OMA.X183W2C
open Filter Metric Set Topology Polynomial

def PG (f : ℂ → ℂ) : Prop := ∃ C : ℝ, ∃ N : ℕ, ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → ‖f z‖ ≤ C * (1 + ‖z‖) ^ N

theorem PG.mono_one {f : ℂ → ℂ} (h : PG f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ z : ℂ, M ≤ ‖z‖ → ‖f z‖ ≤ C * (1 + ‖z‖) ^ N := by
  obtain ⟨C, N, M, h⟩ := h
  refine ⟨|C|, abs_nonneg _, N, max M 1, le_max_right _ _, fun z hz => ?_⟩
  refine (h z (le_trans (le_max_left _ _) hz)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)

theorem pow_le_pow_one (x : ℝ) (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    (1 + x) ^ a ≤ (1 + x) ^ b := pow_le_pow_right₀ (by linarith) hab

theorem PG.add {f g : ℂ → ℂ} (hf : PG f) (hg : PG g) : PG (fun z => f z + g z) := by
  obtain ⟨C1, hC1, N1, M1, hM1, h1⟩ := hf.mono_one
  obtain ⟨C2, hC2, N2, M2, hM2, h2⟩ := hg.mono_one
  refine ⟨C1 + C2, N1 + N2, max M1 M2, fun z hz => ?_⟩
  have a1 := h1 z (le_trans (le_max_left _ _) hz)
  have a2 := h2 z (le_trans (le_max_right _ _) hz)
  have e1 := pow_le_pow_one ‖z‖ (norm_nonneg z) (Nat.le_add_right N1 N2)
  have e2 := pow_le_pow_one ‖z‖ (norm_nonneg z) (Nat.le_add_left N2 N1)
  calc ‖f z + g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C1 * (1 + ‖z‖) ^ (N1 + N2) + C2 * (1 + ‖z‖) ^ (N1 + N2) := by
        gcongr
        · exact a1.trans (mul_le_mul_of_nonneg_left e1 hC1)
        · exact a2.trans (mul_le_mul_of_nonneg_left e2 hC2)
    _ = (C1 + C2) * (1 + ‖z‖) ^ (N1 + N2) := by ring

theorem PG.mul {f g : ℂ → ℂ} (hf : PG f) (hg : PG g) : PG (fun z => f z * g z) := by
  obtain ⟨C1, hC1, N1, M1, hM1, h1⟩ := hf.mono_one
  obtain ⟨C2, hC2, N2, M2, hM2, h2⟩ := hg.mono_one
  refine ⟨C1 * C2, N1 + N2, max M1 M2, fun z hz => ?_⟩
  have a1 := h1 z (le_trans (le_max_left _ _) hz)
  have a2 := h2 z (le_trans (le_max_right _ _) hz)
  rw [norm_mul, pow_add]
  calc ‖f z‖ * ‖g z‖ ≤ (C1 * (1 + ‖z‖) ^ N1) * (C2 * (1 + ‖z‖) ^ N2) :=
        mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
    _ = C1 * C2 * ((1 + ‖z‖) ^ N1 * (1 + ‖z‖) ^ N2) := by ring

theorem PG.const (a : ℂ) : PG (fun _ => a) :=
  ⟨‖a‖, 0, 0, fun z _ => by simp⟩

theorem PG.congr {f g : ℂ → ℂ} (hf : PG f) (h : ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → g z = f z) :
    PG g := by
  obtain ⟨C, N, M, h1⟩ := hf
  obtain ⟨M', h2⟩ := h
  exact ⟨C, N, max M M', fun z hz => by
    rw [h2 z (le_trans (le_max_right _ _) hz)]; exact h1 z (le_trans (le_max_left _ _) hz)⟩

theorem poly_bound (p : Polynomial ℂ) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) * (1 + ‖z‖) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
    _ ≤ (1 + ‖z‖) ^ p.natDegree := pow_le_pow_one ‖z‖ (norm_nonneg z) hi'

theorem PG.poly (p : Polynomial ℂ) : PG (fun z => p.eval z) :=
  ⟨_, p.natDegree, 0, fun z _ => poly_bound p z⟩

/-- composition with a map of linear growth from both sides. -/
theorem PG.comp {f g : ℂ → ℂ} (hf : PG f) (a b M0 : ℝ) (hb : 0 < b)
    (hg : ∀ z : ℂ, M0 ≤ ‖z‖ → b * ‖z‖ ≤ ‖g z‖ ∧ ‖g z‖ ≤ a * ‖z‖) : PG (fun z => f (g z)) := by
  obtain ⟨C, hC, N, M, hM, h⟩ := hf.mono_one
  refine ⟨C * (1 + |a|) ^ N, N, max (max M0 1) (M / b), fun z hz => ?_⟩
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hz0 : M0 ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hzb : M / b ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  obtain ⟨g1, g2⟩ := hg z hz0
  have hMg : M ≤ ‖g z‖ := by
    have : M ≤ b * ‖z‖ := by rw [div_le_iff₀ hb] at hzb; linarith
    linarith
  refine (h (g z) hMg).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have : a * ‖z‖ ≤ |a| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _)
  nlinarith [abs_nonneg a, norm_nonneg z]

theorem PG.multiset_prod {ι : Type} (s : Multiset ι) (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, PG (f i)) :
    PG (fun z => (s.map (fun i => f i z)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using PG.const 1
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact PG.mul (hf a (Multiset.mem_cons_self a s))
      (ih fun i hi => hf i (Multiset.mem_cons_of_mem hi))

theorem poly_of_PG (N : ℕ) : ∀ g : ℂ → ℂ, Differentiable ℂ g →
    (∃ C M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → ‖g z‖ ≤ C * (1 + ‖z‖) ^ N) →
    ∃ p : Polynomial ℂ, ∀ z, g z = p.eval z := by
  induction N with
  | zero =>
    intro g hg ⟨C, M, h⟩
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    have hbd : Bornology.IsBounded (Set.range g) := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max B C, ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      by_cases hz : M ≤ ‖z‖
      · have := h z hz
        simp only [pow_zero, mul_one] at this
        exact this.trans (le_max_right _ _)
      · exact (hB z (by rw [mem_closedBall, dist_zero_right]; linarith)).trans (le_max_left _ _)
    obtain ⟨c, hc⟩ := hg.exists_const_forall_eq_of_bounded hbd
    exact ⟨Polynomial.C c, fun z => by simp [hc z]⟩
  | succ N ih =>
    intro g hg ⟨C, M, h⟩
    have hd : Differentiable ℂ (dslope g 0) := by
      have := (Complex.differentiableOn_dslope (s := Set.univ) (c := (0 : ℂ)) Filter.univ_mem).mpr
        hg.differentiableOn
      exact fun z => (this z (Set.mem_univ z)).differentiableAt Filter.univ_mem
    have hbound : ∀ z : ℂ, max M 1 ≤ ‖z‖ → ‖dslope g 0 z‖ ≤ (2 * |C| + ‖g 0‖) * (1 + ‖z‖) ^ N := by
      intro z hz
      have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
      have hzM : M ≤ ‖z‖ := le_trans (le_max_left _ _) hz
      have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1; linarith
      have e := sub_smul_dslope g 0 z
      simp only [sub_zero, smul_eq_mul] at e
      have hpos : 0 < ‖z‖ := by linarith
      have hgz := h z hzM
      have key : ‖z‖ * ‖dslope g 0 z‖ ≤ |C| * (1 + ‖z‖) ^ (N + 1) + ‖g 0‖ := by
        rw [← norm_mul, e]
        refine (norm_sub_le _ _).trans ?_
        have : C * (1 + ‖z‖) ^ (N + 1) ≤ |C| * (1 + ‖z‖) ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        linarith
      have hX : 1 ≤ (1 + ‖z‖) ^ N := one_le_pow₀ (by linarith)
      have h2 : (1 + ‖z‖) ^ (N + 1) ≤ 2 * ‖z‖ * (1 + ‖z‖) ^ N := by
        rw [pow_succ]; nlinarith
      have hC0 := abs_nonneg C
      have hg0 := norm_nonneg (g 0)
      have hds := norm_nonneg (dslope g 0 z)
      by_contra hcon
      push Not at hcon
      have : ‖z‖ * ((2 * |C| + ‖g 0‖) * (1 + ‖z‖) ^ N) < ‖z‖ * ‖dslope g 0 z‖ :=
        mul_lt_mul_of_pos_left hcon hpos
      nlinarith [mul_le_mul_of_nonneg_left h2 hC0, mul_le_mul_of_nonneg_left hX hg0,
        mul_le_mul_of_nonneg_left hz1 (mul_nonneg hg0 (le_trans zero_le_one hX))]
    obtain ⟨p, hp⟩ := ih (dslope g 0) hd ⟨2 * |C| + ‖g 0‖, max M 1, hbound⟩
    refine ⟨Polynomial.C (g 0) + Polynomial.X * p, fun z => ?_⟩
    have := sub_smul_dslope g 0 z
    simp only [sub_zero, smul_eq_mul] at this
    simp only [eval_add, eval_C, eval_mul, eval_X, ← hp z, this]
    ring

theorem eq_at_point (U : Set ℂ) (hU : IsOpen U) (f : ℂ → ℂ) (hf : ContinuousOn f U)
    (z0 : ℂ) (hz0 : z0 ∈ U) (h : ∀ z ∈ U, z ≠ z0 → f z = 0) : f z0 = 0 := by
  have hc : ContinuousAt f z0 := hf.continuousAt (hU.mem_nhds hz0)
  have t1 : Tendsto f (𝓝[≠] z0) (𝓝 (f z0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto f (𝓝[≠] z0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    have : U ∈ 𝓝[≠] z0 := nhdsWithin_le_nhds (hU.mem_nhds hz0)
    filter_upwards [this, self_mem_nhdsWithin] with z hz hz'
    exact (h z hz hz').symm
  exact tendsto_nhds_unique t1 t2

theorem divide_out (U : Set ℂ) (hU : IsOpen U) (F : ℂ → ℂ) (hF : ContinuousOn F U) (n : ℕ) :
    ∀ D Ph : Polynomial ℂ, D ≠ 0 → D.natDegree ≤ n → (∀ z ∈ U, F z * D.eval z = Ph.eval z) →
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ Q.natDegree ≤ n ∧
      ∀ z ∈ U, Q.eval z ≠ 0 ∧ F z = P.eval z / Q.eval z := by
  induction n with
  | zero =>
    intro D Ph hD hdeg h
    refine ⟨Ph, D, hD, hdeg, fun z hz => ?_⟩
    have : D = Polynomial.C (D.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
    have hne : D.eval z ≠ 0 := by
      rw [this, eval_C]; intro h0; apply hD; rw [this, h0, map_zero]
    exact ⟨hne, by rw [← h z hz]; field_simp⟩
  | succ n ih =>
    intro D Ph hD hdeg h
    by_cases hr : ∃ z0 ∈ U, D.eval z0 = 0
    · obtain ⟨z0, hz0U, hz0⟩ := hr
      have hPh : Ph.eval z0 = 0 := by rw [← h z0 hz0U, hz0, mul_zero]
      have eD := (Polynomial.mul_divByMonic_eq_iff_isRoot (p := D) (a := z0)).mpr hz0
      have eP := (Polynomial.mul_divByMonic_eq_iff_isRoot (p := Ph) (a := z0)).mpr hPh
      set D' := D /ₘ (X - C z0)
      set P' := Ph /ₘ (X - C z0)
      have hD' : D' ≠ 0 := by intro h0; apply hD; rw [← eD, h0, mul_zero]
      have hdeg' : D'.natDegree ≤ n := by
        have := Polynomial.natDegree_mul (p := X - C z0) (q := D') (X_sub_C_ne_zero z0) hD'
        rw [eD, natDegree_X_sub_C] at this
        omega
      suffices hh : ∀ z ∈ U, F z * D'.eval z = P'.eval z by
        obtain ⟨P1, Q1, h1, h2, h3⟩ := ih D' P' hD' hdeg' hh
        exact ⟨P1, Q1, h1, h2.trans (Nat.le_succ n), h3⟩
      have hcont : ContinuousOn (fun z => F z * D'.eval z - P'.eval z) U :=
        (hF.mul (Polynomial.continuous _).continuousOn).sub (Polynomial.continuous _).continuousOn
      have hne : ∀ z ∈ U, z ≠ z0 → F z * D'.eval z - P'.eval z = 0 := by
        intro z hz hzz
        have := h z hz
        rw [← eD, ← eP] at this
        simp only [eval_mul, eval_sub, eval_X, eval_C] at this
        have hz' : z - z0 ≠ 0 := sub_ne_zero.mpr hzz
        have : (z - z0) * (F z * D'.eval z - P'.eval z) = 0 := by rw [mul_sub, ← this]; ring
        exact (mul_eq_zero.mp this).resolve_left hz'
      intro z hz
      by_cases hzz : z = z0
      · subst hzz
        exact sub_eq_zero.mp (eq_at_point U hU _ hcont z hz hne)
      · exact sub_eq_zero.mp (hne z hz hzz)
    · push Not at hr
      refine ⟨Ph, D, hD, hdeg, fun z hz => ⟨hr z hz, ?_⟩⟩
      rw [← h z hz]; field_simp [hr z hz]

end OMA.X183W2C

namespace OMA.X183W2C
open Filter Metric Set Topology Polynomial

theorem cocompact_M {p : ℂ → Prop} (h : ∀ᶠ z in cocompact ℂ, p z) :
    ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → p z := by
  obtain ⟨R, hR⟩ := closedBall_compl_subset_of_mem_cocompact h 0
  refine ⟨R + 1, fun z hz => hR ?_⟩
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  linarith

theorem PG.comp_global {g : ℂ → ℂ} (p : Polynomial ℂ) (a M0 : ℝ)
    (hg : ∀ z : ℂ, M0 ≤ ‖z‖ → ‖g z‖ ≤ a * ‖z‖) : PG (fun z => p.eval (g z)) := by
  set K := ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨K * (1 + |a|) ^ p.natDegree, p.natDegree, M0, fun z hz => ?_⟩
  refine (poly_bound p (g z)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h1 := hg z hz
  have : a * ‖z‖ ≤ |a| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _)
  nlinarith [abs_nonneg a, norm_nonneg z]

theorem Phi_bounds {Φ : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun z => Φ z / z) (cocompact ℂ) (𝓝 (c : ℂ))) :
    ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ → c / 2 * ‖z‖ ≤ ‖Φ z‖ ∧ ‖Φ z‖ ≤ 2 * c * ‖z‖ := by
  have h1 : ∀ᶠ z in cocompact ℂ, dist (Φ z / z) (c : ℂ) < c / 2 :=
    (Metric.tendsto_nhds.mp h) (c / 2) (by linarith)
  obtain ⟨M, hM⟩ := cocompact_M h1
  refine ⟨max M 1, fun z hz => ?_⟩
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz1; linarith
  have hd := hM z (le_trans (le_max_left _ _) hz)
  rw [dist_eq_norm] at hd
  have e : ‖Φ z‖ = ‖Φ z / z‖ * ‖z‖ := by
    rw [norm_div]; field_simp [norm_ne_zero_iff.mpr hz0]
  have hcn : ‖(c : ℂ)‖ = c := by simp [abs_of_pos hc]
  have l1 : ‖Φ z / z‖ ≤ ‖Φ z / z - c‖ + c := by
    have := norm_le_insert' (Φ z / z) (c : ℂ); rw [hcn] at this; linarith
  have l2 : c - ‖Φ z / z - c‖ ≤ ‖Φ z / z‖ := by
    have := norm_sub_norm_le (c : ℂ) (Φ z / z); rw [hcn, norm_sub_rev] at this; linarith
  have hzn := norm_nonneg z
  rw [e]
  constructor <;> nlinarith

theorem Psi_bound {Φ Ψ : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun z => Φ z / z) (cocompact ℂ) (𝓝 (c : ℂ)))
    (hΨΦ : ∀ w : ℂ, 1 < ‖w‖ → Φ (Ψ w) = w)
    (hlim : Tendsto (fun w => ‖Ψ w‖) (cocompact ℂ) atTop) :
    ∃ M : ℝ, ∀ w : ℂ, M ≤ ‖w‖ → ‖Ψ w‖ ≤ 2 / c * ‖w‖ := by
  obtain ⟨M1, hM1⟩ := Phi_bounds hc h
  obtain ⟨M2, hM2⟩ := cocompact_M (tendsto_atTop.mp hlim M1)
  refine ⟨max M2 2, fun w hw => ?_⟩
  have hw2 : 2 ≤ ‖w‖ := le_trans (le_max_right _ _) hw
  have := (hM1 (Ψ w) (hM2 w (le_trans (le_max_left _ _) hw))).1
  rw [hΨΦ w (by linarith)] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

theorem diff_prod_dslope (Ψ : ℂ → ℂ) (Ω : Set ℂ) (hΩ : IsOpen Ω) (hΨ : DifferentiableOn ℂ Ψ Ω)
    (s : Multiset ℂ) (hs : ∀ p ∈ s, p ∈ Ω) :
    DifferentiableOn ℂ (fun w => (s.map (fun p => dslope Ψ p w)).prod) Ω := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((Complex.differentiableOn_dslope (hΩ.mem_nhds (hs a (Multiset.mem_cons_self a s)))).mpr
      hΨ).mul (ih fun p hp => hs p (Multiset.mem_cons_of_mem hp))

theorem PG_dslope {Ψ : ℂ → ℂ} (a M : ℝ) (hΨ : ∀ w : ℂ, M ≤ ‖w‖ → ‖Ψ w‖ ≤ a * ‖w‖) (p : ℂ) :
    PG (dslope Ψ p) := by
  refine ⟨|a| + ‖Ψ p‖, 1, max M (‖p‖ + 1), fun w hw => ?_⟩
  have hwM : M ≤ ‖w‖ := le_trans (le_max_left _ _) hw
  have hwp : ‖p‖ + 1 ≤ ‖w‖ := le_trans (le_max_right _ _) hw
  have hne : w ≠ p := by intro h; subst h; linarith
  have hd1 : 1 ≤ ‖w - p‖ := by
    have := norm_sub_norm_le w p; linarith
  rw [dslope_of_ne _ hne, slope_def_module, norm_smul, norm_inv]
  have hn : ‖Ψ w - Ψ p‖ ≤ ‖Ψ w‖ + ‖Ψ p‖ := norm_sub_le _ _
  have h1 := hΨ w hwM
  have h2 : a * ‖w‖ ≤ |a| * ‖w‖ := mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg _)
  have hinv : ‖w - p‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have hpos : 0 ≤ ‖w - p‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  calc ‖w - p‖⁻¹ * ‖Ψ w - Ψ p‖ ≤ 1 * (‖Ψ w‖ + ‖Ψ p‖) :=
        mul_le_mul hinv hn (norm_nonneg _) zero_le_one
    _ ≤ (|a| + ‖Ψ p‖) * (1 + ‖w‖) ^ 1 := by
        nlinarith [abs_nonneg a, norm_nonneg w, norm_nonneg (Ψ p)]

end OMA.X183W2C

namespace OMA.X183W2C
open Filter Metric Set Topology Polynomial

theorem near_E {E : Set ℂ} {Φ Ψ : ℂ → ℂ} {r : ℝ} (hr : 1 < r) (hE : IsCompact E)
    (hΨd : DifferentiableOn ℂ Ψ {w : ℂ | 1 < ‖w‖})
    (hΦΨ : ∀ z ∈ Eᶜ, 1 < ‖Φ z‖ ∧ Ψ (Φ z) = z)
    (hΨΦ : ∀ w : ℂ, 1 < ‖w‖ → Ψ w ∈ Eᶜ ∧ Φ (Ψ w) = w)
    (hlim : Tendsto (fun w => ‖Ψ w‖) (cocompact ℂ) atTop) :
    ∀ z ∈ E, ∀ᶠ y in 𝓝 z, y ∉ E → ‖Φ y‖ < r := by
  intro z hz
  obtain ⟨B, hB⟩ := hE.isBounded.subset_closedBall 0
  obtain ⟨R', hR'⟩ := cocompact_M (tendsto_atTop.mp hlim (B + 1))
  set A := closedBall (0 : ℂ) R' ∩ {w : ℂ | r ≤ ‖w‖}
  have hA : IsCompact A := (isCompact_closedBall 0 R').inter_right
    (isClosed_le continuous_const continuous_norm)
  have hAsub : A ⊆ {w : ℂ | 1 < ‖w‖} := fun w hw => by
    have := hw.2; simp only [Set.mem_ofPred_eq] at this ⊢; linarith
  have hT : IsCompact (Ψ '' A) := hA.image_of_continuousOn (hΨd.continuousOn.mono hAsub)
  have hzT : z ∉ Ψ '' A := by
    rintro ⟨w, hw, rfl⟩
    exact (hΨΦ w (hAsub hw)).1 hz
  have h1 : (Ψ '' A)ᶜ ∈ 𝓝 z := hT.isClosed.isOpen_compl.mem_nhds hzT
  have h2 : ball z 1 ∈ 𝓝 z := ball_mem_nhds z one_pos
  filter_upwards [h1, h2] with y hy1 hy2 hyE
  by_contra hcon
  push Not at hcon
  obtain ⟨hw1, hyw⟩ := hΦΨ y hyE
  by_cases hwR : ‖Φ y‖ ≤ R'
  · apply hy1
    refine ⟨Φ y, ⟨?_, hcon⟩, hyw⟩
    rw [mem_closedBall, dist_zero_right]; exact hwR
  · push Not at hwR
    have := hR' (Φ y) hwR.le
    rw [hyw] at this
    have hzB := hB hz
    rw [mem_closedBall, dist_zero_right] at hzB
    rw [mem_ball, dist_eq_norm] at hy2
    have := norm_le_insert' y z
    have := norm_sub_rev y z
    linarith

end OMA.X183W2C

namespace OMA.X183W2C
open Filter Metric Set Topology Polynomial

theorem solve290596 :
    ∀ (E U : Set ℂ) (Φ Ψ F : ℂ → ℂ) (r : ℝ) (m : ℕ),
      IsCompact E → E.Infinite →
      IsSimplyConnected ((OnePoint.some '' E)ᶜ : Set (OnePoint ℂ)) →
      OMA.S_mo_290596.IsExteriorConformal E Φ Ψ →
      IsOpen U → IsPreconnected U → E ⊆ U →
      DifferentiableOn ℂ F U →
      1 < r → (∀ w : ℂ, 1 < ‖w‖ → ‖w‖ ≤ r → Ψ w ∈ U) →
      (∃ R S : ℂ → ℂ,
        AnalyticOnNhd ℂ R (ball 0 r) ∧
        AnalyticOnNhd ℂ S {w : ℂ | 1 < ‖w‖} ∧
        Tendsto S (cocompact ℂ) (𝓝 0) ∧
        (∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < r → F (Ψ w) = R w + S w) ∧
        OMA.S_mo_290596.IsRationalWithPoles (m - 1) R (ball 0 r)) →
      OMA.S_mo_290596.IsRationalWithPoles (m - 1) F U := by
  intro E U Φ Ψ F r m hE _ _ hconf hUo hUc hEU hF hr hΨU hRS
  obtain ⟨R, S, _, hS, hSlim, hFRS, P, Q, hQ, hQdeg, hPQ⟩ := hRS
  obtain ⟨hΦd, hΨd, hΦΨ, hΨΦ, hΨlim, c, hc, hΦlim⟩ := hconf
  set Ω : Set ℂ := {w : ℂ | 1 < ‖w‖} with hΩdef
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hEc : IsOpen Eᶜ := hE.isClosed.isOpen_compl
  -- roots
  have hroots : ∀ p ∈ Q.roots, r ≤ ‖p‖ := by
    intro p hp
    by_contra hcon
    push Not at hcon
    have := (hPQ p (by rw [mem_ball, dist_zero_right]; exact hcon)).1
    exact this ((Polynomial.mem_roots hQ).mp hp)
  have hrootsΩ : ∀ p ∈ Q.roots, p ∈ Ω := fun p hp => by
    have := hroots p hp; show 1 < ‖p‖; linarith
  set lc := Q.leadingCoeff
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hQfac : ∀ w, Q.eval w = lc * (Q.roots.map (fun p => w - p)).prod := by
    intro w
    have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (k := ℂ) (p := Q))
    conv_lhs => rw [← e]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro p _
    simp
  set D : Polynomial ℂ := ((Q.roots.map Ψ).map (fun a => X - C a)).prod with hDdef
  have hDmonic : D.Monic := Polynomial.monic_multiset_prod_of_monic _ _
    (fun a _ => Polynomial.monic_X_sub_C a)
  have hD0 : D ≠ 0 := hDmonic.ne_zero
  have hDdeg : D.natDegree ≤ m - 1 := by
    rw [hDdef, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
    exact (Polynomial.card_roots' Q).trans hQdeg
  have hDeval : ∀ y, D.eval y = (Q.roots.map (fun p => y - Ψ p)).prod := by
    intro y
    rw [hDdef, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro p _
    simp
  set H : ℂ → ℂ := fun w => (Q.roots.map (fun p => dslope Ψ p w)).prod with hHdef
  have hDH : ∀ w, D.eval (Ψ w) = (Q.roots.map (fun p => w - p)).prod * H w := by
    intro w
    rw [hDeval, hHdef]
    simp only
    rw [← Multiset.prod_map_mul]
    congr 1
    apply Multiset.map_congr rfl
    intro p _
    have := sub_smul_dslope Ψ p w
    rw [smul_eq_mul] at this
    exact this.symm
  set J : ℂ → ℂ := fun w => P.eval w * H w * lc⁻¹ + D.eval (Ψ w) * S w with hJdef
  have hJann : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < r → J w = D.eval (Ψ w) * F (Ψ w) := by
    intro w hw1 hwr
    have hwb : w ∈ ball (0 : ℂ) r := by rw [mem_ball, dist_zero_right]; exact hwr
    obtain ⟨hQw, hRw⟩ := hPQ w hwb
    rw [hFRS w hw1 hwr, hRw, hDH, hJdef]
    simp only
    rw [hQfac w] at hQw ⊢
    have hπ : (Q.roots.map (fun p => w - p)).prod ≠ 0 := by
      intro h0; apply hQw; rw [h0, mul_zero]
    field_simp
    rw [hDH w]
    ring
  have hJd : DifferentiableOn ℂ J Ω := by
    have hH : DifferentiableOn ℂ H Ω := diff_prod_dslope Ψ Ω hΩ hΨd Q.roots hrootsΩ
    have hDΨ : DifferentiableOn ℂ (fun w => D.eval (Ψ w)) Ω :=
      (Polynomial.differentiable D).comp_differentiableOn hΨd
    exact ((((Polynomial.differentiable P).differentiableOn).mul hH).mul_const _).add
      (hDΨ.mul hS.differentiableOn)
  -- growth of J
  obtain ⟨MΨ, hMΨ⟩ := Psi_bound hc hΦlim (fun w hw => (hΨΦ w hw).2) hΨlim
  have hPGJ : PG J := by
    have hPGH : PG H := PG.multiset_prod Q.roots (fun p => dslope Ψ p)
      (fun p _ => PG_dslope _ _ hMΨ p)
    have hPGS : PG S := by
      have h1 : ∀ᶠ w in cocompact ℂ, ‖S w‖ ≤ 1 := by
        have := (Metric.tendsto_nhds.mp hSlim) 1 one_pos
        filter_upwards [this] with w hw
        rw [dist_zero_right] at hw; exact hw.le
      obtain ⟨M, hM⟩ := cocompact_M h1
      exact ⟨1, 0, M, fun w hw => by simpa using hM w hw⟩
    exact PG.add (PG.mul (PG.mul (PG.poly P) hPGH) (PG.const lc⁻¹))
      (PG.mul (PG.comp_global D _ _ hMΨ) hPGS)
  -- the glued function
  have hnear := near_E hr hE hΨd hΦΨ hΨΦ hΨlim
  have : DecidablePred (· ∈ E) := Classical.decPred _
  set G : ℂ → ℂ := fun z => if z ∈ E then D.eval z * F z else J (Φ z) with hGdef
  have hGd : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ E
    · have hev : (fun y => D.eval y * F y) =ᶠ[𝓝 z] G := by
        filter_upwards [hnear z hz, hUo.mem_nhds (hEU hz)] with y hy hyU
        rw [hGdef]
        simp only
        split_ifs with hyE
        · rfl
        · have h1 := hΦΨ y hyE
          rw [hJann (Φ y) h1.1 (hy hyE), h1.2]
      have : DifferentiableAt ℂ (fun y => D.eval y * F y) z :=
        (Polynomial.differentiable D z).mul
          ((hF z (hEU hz)).differentiableAt (hUo.mem_nhds (hEU hz)))
      exact this.congr_of_eventuallyEq hev.symm
    · have hev : (fun y => J (Φ y)) =ᶠ[𝓝 z] G := by
        filter_upwards [hEc.mem_nhds hz] with y hy
        rw [hGdef]
        simp only
        rw [if_neg hy]
      have hΦz := hΦΨ z hz
      have : DifferentiableAt ℂ (fun y => J (Φ y)) z :=
        ((hJd (Φ z) hΦz.1).differentiableAt (hΩ.mem_nhds hΦz.1)).comp z
          ((hΦd z hz).differentiableAt (hEc.mem_nhds hz))
      exact this.congr_of_eventuallyEq hev.symm
  have hPGG : PG G := by
    obtain ⟨M1, hM1⟩ := Phi_bounds hc hΦlim
    have hc2 : 0 < c / 2 := by linarith
    have hJΦ : PG (fun z => J (Φ z)) := PG.comp hPGJ (2 * c) (c / 2) M1 hc2 hM1
    obtain ⟨B, hB⟩ := hE.isBounded.subset_closedBall 0
    refine hJΦ.congr ⟨B + 1, fun z hz => ?_⟩
    have hzE : z ∉ E := by
      intro hzE
      have := hB hzE
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    rw [hGdef]
    simp only
    rw [if_neg hzE]
  obtain ⟨CG, NG, MG, hG⟩ := hPGG
  obtain ⟨Ph, hPh⟩ := poly_of_PG NG G hGd ⟨CG, MG, hG⟩
  -- identity theorem
  have hFD : ∀ z ∈ U, F z * D.eval z = Ph.eval z := by
    set w0 : ℂ := (((1 + r) / 2 : ℝ) : ℂ)
    have hw0n : ‖w0‖ = (1 + r) / 2 := by
      simp only [w0, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    have hw01 : 1 < ‖w0‖ := by rw [hw0n]; linarith
    have hw0r : ‖w0‖ < r := by rw [hw0n]; linarith
    set z0 := Ψ w0
    have hz0E : z0 ∈ Eᶜ := (hΨΦ w0 hw01).1
    have hz0U : z0 ∈ U := hΨU w0 hw01 hw0r.le
    have hΦz0 : Φ z0 = w0 := (hΨΦ w0 hw01).2
    have hΦc : ContinuousAt Φ z0 := ((hΦd z0 hz0E).differentiableAt (hEc.mem_nhds hz0E)).continuousAt
    have hev : (fun z => F z * D.eval z) =ᶠ[𝓝 z0] (fun z => Ph.eval z) := by
      have hlt : ∀ᶠ y in 𝓝 z0, ‖Φ y‖ < r := by
        have : Tendsto (fun y => ‖Φ y‖) (𝓝 z0) (𝓝 ‖w0‖) := by
          rw [← hΦz0]; exact hΦc.norm
        exact this.eventually (gt_mem_nhds hw0r)
      filter_upwards [hlt, hEc.mem_nhds hz0E] with y hy hyE
      rw [← hPh y, hGdef]
      simp only
      rw [if_neg hyE]
      have h1 := hΦΨ y hyE
      rw [hJann (Φ y) h1.1 hy, h1.2, mul_comm]
    have hA1 : AnalyticOnNhd ℂ (fun z => F z * D.eval z) U :=
      (hF.mul (Polynomial.differentiable D).differentiableOn).analyticOnNhd hUo
    have hA2 : AnalyticOnNhd ℂ (fun z => Ph.eval z) U :=
      ((Polynomial.differentiable Ph).differentiableOn.analyticOnNhd isOpen_univ).mono
        (subset_univ U)
    exact hA1.eqOn_of_preconnected_of_eventuallyEq hA2 hUc hz0U hev
  exact divide_out U hUo F hF.continuousOn (m - 1) D Ph hD0 hDdeg hFD

end OMA.X183W2C

theorem OMA.solution : type_of% @OMA.S_mo_290596.main := OMA.X183W2C.solve290596
