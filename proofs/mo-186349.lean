import OMAStatements.S_mo_186349
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_186349
namespace OMA.S_mo_186349.Pf

open MeasureTheory Filter Topology Set Metric

theorem p1a (X : Type*) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (E : Set X) (s : ℝ) (hs : 0 < s)
    (H : ∃ c : ℝ, 0 < c ∧
          ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
            ∃ μ : Measure X,
              μ Set.univ < ENNReal.ofReal ε ∧
              ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ r < δ ∧
                ENNReal.ofReal (c * r ^ s) ≤ μ (Metric.closedBall x r)) :
    μH[s] E = 0 := by
  obtain ⟨c, hc, H⟩ := H
  let τ : ℝ := 4
  let K : ENNReal := ENNReal.ofReal ((2 * τ) ^ s / c)
  have step : ∀ n : ℕ, ∃ u : Set X, u.Countable ∧ ∃ ρ : X → ℝ,
      (∀ b ∈ u, 0 < ρ b ∧ ρ b < 1 / ((n : ℝ) + 1)) ∧
      E ⊆ ⋃ b ∈ u, closedBall b (τ * ρ b) ∧
      ∑' b : u, ediam (closedBall (b : X) (τ * ρ b)) ^ s ≤
        K * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨μ, hμ, hE⟩ := H _ hpos _ hpos
    choose! ρ hρ0 hρδ hρμ using hE
    obtain ⟨u, huE, hdisj, hcov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall E id ρ
        (1 / ((n : ℝ) + 1)) (fun a ha => (hρδ a ha).le) τ (by norm_num [τ])
    have hdisj' : u.PairwiseDisjoint fun a => closedBall a (ρ a) := hdisj
    have hcount : u.Countable := by
      apply (hdisj'.mono (fun a => Metric.ball_subset_closedBall)).countable_of_isOpen
        (fun a _ => isOpen_ball) (fun a ha => ⟨a, mem_ball_self (hρ0 a (huE ha))⟩)
    refine ⟨u, hcount, ρ, fun b hb => ⟨hρ0 b (huE hb), hρδ b (huE hb)⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨b, hb, hsub⟩ := hcov x hx
      exact mem_iUnion₂.2 ⟨b, hb, hsub (mem_closedBall_self (hρ0 x hx).le)⟩
    · have hU := measure_biUnion (μ := μ) hcount hdisj' (fun b _ => measurableSet_closedBall)
      calc ∑' b : u, ediam (closedBall (b : X) (τ * ρ b)) ^ s
          ≤ ∑' b : u, K * μ (closedBall (b : X) (ρ b)) := by
            apply ENNReal.tsum_le_tsum
            intro b
            have hb0 := hρ0 b (huE b.2)
            have h1 : ediam (closedBall (b : X) (τ * ρ b)) ≤ ENNReal.ofReal (2 * (τ * ρ b)) := by
              apply Metric.ediam_le_of_forall_dist_le
              intro x hx y hy
              rw [mem_closedBall] at hx hy
              have := dist_triangle_right x y b
              linarith
            calc ediam (closedBall (b : X) (τ * ρ b)) ^ s
                ≤ (ENNReal.ofReal (2 * (τ * ρ b))) ^ s := ENNReal.rpow_le_rpow h1 hs.le
              _ = ENNReal.ofReal ((2 * τ) ^ s / c * (c * ρ b ^ s)) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le]
                congr 1
                rw [← mul_assoc, Real.mul_rpow (by positivity) hb0.le]
                field_simp
              _ = K * ENNReal.ofReal (c * ρ b ^ s) := ENNReal.ofReal_mul (by positivity)
              _ ≤ K * μ (closedBall (b : X) (ρ b)) := by
                gcongr
                exact hρμ b (huE b.2)
        _ = K * ∑' b : u, μ (closedBall (b : X) (ρ b)) := ENNReal.tsum_mul_left
        _ = K * μ (⋃ b ∈ u, closedBall b (ρ b)) := by rw [hU]
        _ ≤ K * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          gcongr
          exact (measure_mono (subset_univ _)).trans hμ.le
  choose U hU ρ hρ hcov hsum using step
  have : ∀ n, Countable (U n) := fun n => (hU n).to_subtype
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (τ * (1 / ((n : ℝ) + 1))))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => 2 * (τ * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (2 * (τ * 0))) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul τ).const_mul 2
    simp only [mul_zero] at h0
    simpa using ENNReal.tendsto_ofReal h0
  have hle := Measure.hausdorffMeasure_le_liminf_tsum (ι := fun n => ↥(U n)) s E _ hr
    (fun n i => closedBall (i : X) (τ * ρ n i))
    (Eventually.of_forall fun n i => by
      apply Metric.ediam_le_of_forall_dist_le
      intro x hx y hy
      rw [mem_closedBall] at hx hy
      have := dist_triangle_right x y i
      have := (hρ n i i.2).2
      have hτ : (0 : ℝ) ≤ τ := by norm_num [τ]
      have : τ * ρ n i ≤ τ * (1 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left this.le hτ
      linarith)
    (Eventually.of_forall fun n => by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hcov n hx)
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hxb⟩)
  have hg : Tendsto (fun n : ℕ => K * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)
  apply le_antisymm _ bot_le
  calc μH[s] E ≤ _ := hle
    _ ≤ liminf (fun n : ℕ => K * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop :=
      liminf_le_liminf (Eventually.of_forall hsum)
    _ = 0 := hg.liminf_eq

theorem p1b (X : Type*) [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (E : Set X) (d : NNReal)
    (H : ∀ s : NNReal, d < s →
          ∃ c : ℝ, 0 < c ∧
            ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
              ∃ μ : Measure X,
                μ Set.univ < ENNReal.ofReal ε ∧
                ∀ x ∈ E, ∃ r : ℝ, 0 < r ∧ r < δ ∧
                  ENNReal.ofReal (c * r ^ (s : ℝ)) ≤ μ (Metric.closedBall x r)) :
    dimH E ≤ (d : ENNReal) := by
  apply dimH_le
  intro d' hd'
  by_contra hlt
  push Not at hlt
  have hlt' : d < d' := by exact_mod_cast hlt
  have hpos : (0 : ℝ) < d' := by
    have : (0 : NNReal) < d' := lt_of_le_of_lt bot_le hlt'
    exact_mod_cast this
  have := p1a X E d' hpos (H d' hlt')
  rw [this] at hd'
  exact ENNReal.zero_ne_top hd'

end OMA.S_mo_186349.Pf

namespace OMA.S_mo_186349.Pf

open MeasureTheory Filter Topology Set

theorem p2 : ∀ (n q s C r : ℝ), 0 < q → n - q < s → 0 < C → 0 < r →
      r ^ ((s - (n - q)) / q) < (1 - (2 : ℝ) ^ (-((s - (n - q)) / q))) / (2 * C ^ (1 / q)) →
      ∀ (E : ℕ → ℝ), (∀ k : ℕ, 0 ≤ E k) →
        Summable (fun k : ℕ => (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q)) →
        (1 / 2 : ℝ) ≤ ∑' k : ℕ, (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q) →
        ∃ k : ℕ, C * ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ s < E k := by
  intro n q s C r hq hs hC hr hsmall E hE hsum hge
  by_contra hcon
  push Not at hcon
  set β := (s - (n - q)) / q with hβ
  have hβpos : 0 < β := div_pos (by linarith) hq
  set g := (2 : ℝ) ^ (-β) with hg
  have hg0 : 0 ≤ g := by positivity
  have hg1 : g < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hCq : 0 < C ^ (1 / q) := Real.rpow_pos_of_pos hC _
  have hrβ : 0 < r ^ β := Real.rpow_pos_of_pos hr _
  have bound : ∀ k : ℕ, (E k / ((2 : ℝ) ^ (-(k : ℤ)) * r) ^ (n - q)) ^ (1 / q) ≤
      C ^ (1 / q) * r ^ β * g ^ k := by
    intro k
    set ρ := (2 : ℝ) ^ (-(k : ℤ)) * r with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρn : 0 < ρ ^ (n - q) := Real.rpow_pos_of_pos hρ0 _
    have h1 : E k / ρ ^ (n - q) ≤ C * ρ ^ (s - (n - q)) := by
      rw [div_le_iff₀ hρn, mul_assoc, ← Real.rpow_add hρ0]
      have e : s - (n - q) + (n - q) = s := by ring
      rw [e]
      exact hcon k
    have h2 := Real.rpow_le_rpow (div_nonneg (hE k) hρn.le) h1 (by positivity : (0:ℝ) ≤ 1 / q)
    refine h2.trans (le_of_eq ?_)
    rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul hρ0.le]
    have e1 : (s - (n - q)) * (1 / q) = β := by rw [hβ]; ring
    rw [e1, hρ, Real.mul_rpow (by positivity) hr.le]
    have e2 : ((2 : ℝ) ^ (-(k : ℤ))) ^ β = g ^ k := by
      have e3 : (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k : ℝ)) := by
        rw [← Real.rpow_intCast]
        push_cast
        rfl
      rw [e3, hg, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [e2]
    ring
  have hsg : Summable (fun k : ℕ => C ^ (1 / q) * r ^ β * g ^ k) :=
    (summable_geometric_of_lt_one hg0 hg1).mul_left _
  have hle := hsum.tsum_le_tsum bound hsg
  rw [tsum_mul_left, tsum_geometric_of_lt_one hg0 hg1] at hle
  have h3 : r ^ β * (2 * C ^ (1 / q)) < 1 - g := by
    rw [lt_div_iff₀ (by positivity)] at hsmall
    exact hsmall
  have h4 : C ^ (1 / q) * r ^ β * (1 - g)⁻¹ < 1 / 2 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
    linarith
  linarith

theorem p3 : ∀ (n q r R : ℝ), 1 < q → q < n → 0 < r → r < R →
      let α : ℝ := (n - q) / (q - 1)
      let D : ℝ := r ^ (-α) - R ^ (-α)
      let u' : ℝ → ℝ := fun t => -(α * t ^ (-α - 1)) / D
      0 < D ∧
      (∫ t in r..R, u' t) = -1 ∧
      (∫ t in r..R, |u' t| ^ q * t ^ (n - 1)) = α ^ (q - 1) * D ^ (-(q - 1)) ∧
      α ^ (q - 1) * r ^ (n - q) < α ^ (q - 1) * D ^ (-(q - 1)) := by
  intro n q r R hq hqn hr hrR α D u'
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have hq1 : q - 1 ≠ 0 := by linarith
  have hR : 0 < R := by linarith
  have hD : 0 < D := by
    have := Real.rpow_lt_rpow_of_neg hr hrR (by linarith : -α < 0)
    show 0 < r ^ (-α) - R ^ (-α)
    linarith
  have h0 : (0 : ℝ) ∉ Set.uIcc r R := by
    rw [Set.uIcc_of_le hrR.le]
    intro h
    exact absurd h.1 (by linarith)
  have hint : ∫ t in r..R, t ^ (-α - 1) = D / α := by
    rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
    have e : -α - 1 + 1 = -α := by ring
    rw [e]
    show (R ^ (-α) - r ^ (-α)) / -α = (r ^ (-α) - R ^ (-α)) / α
    rw [div_neg, ← neg_div, neg_sub]
  refine ⟨hD, ?_, ?_, ?_⟩
  · show (∫ t in r..R, -(α * t ^ (-α - 1)) / D) = -1
    rw [intervalIntegral.integral_div, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul, hint]
    field_simp
  · have hcongr : Set.EqOn (fun t => |u' t| ^ q * t ^ (n - 1))
        (fun t => α ^ q / D ^ q * t ^ (-α - 1)) (Set.uIcc r R) := by
      intro t ht
      rw [Set.uIcc_of_le hrR.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hr ht.1
      have hp : 0 < t ^ (-α - 1) := Real.rpow_pos_of_pos ht0 _
      show |-(α * t ^ (-α - 1)) / D| ^ q * t ^ (n - 1) = α ^ q / D ^ q * t ^ (-α - 1)
      rw [abs_div, abs_neg, abs_of_pos (mul_pos hα hp), abs_of_pos hD,
        Real.div_rpow (by positivity) hD.le, Real.mul_rpow hα.le hp.le,
        ← Real.rpow_mul ht0.le]
      have e : (-α - 1) * q = (-α - 1) - (n - 1) := by
        simp only [α]
        field_simp
        ring
      rw [e, Real.rpow_sub ht0]
      field_simp
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hint]
    have e1 : α ^ q = α ^ (q - 1) * α := by
      rw [← Real.rpow_add_one hα.ne']; ring_nf
    have e2 : D ^ (-(q - 1)) = D / D ^ q := by
      rw [Real.rpow_neg hD.le, Real.rpow_sub_one hD.ne']
      field_simp
    rw [e1, e2]
    field_simp
  · apply mul_lt_mul_of_pos_left _ (Real.rpow_pos_of_pos hα _)
    have hDr : D < r ^ (-α) := by
      show r ^ (-α) - R ^ (-α) < r ^ (-α)
      have := Real.rpow_pos_of_pos hR (-α)
      linarith
    have := Real.rpow_lt_rpow_of_neg hD hDr (by linarith : -(q - 1) < 0)
    refine lt_of_eq_of_lt ?_ this
    rw [← Real.rpow_mul hr.le]
    congr 1
    simp only [α]
    field_simp

end OMA.S_mo_186349.Pf

theorem OMA.solution : type_of% @OMA.S_mo_186349.main :=
  ⟨⟨fun X _ _ _ _ E s hs H => OMA.S_mo_186349.Pf.p1a X E s hs H,
    fun X _ _ _ _ E d H => OMA.S_mo_186349.Pf.p1b X E d H⟩,
    OMA.S_mo_186349.Pf.p2, OMA.S_mo_186349.Pf.p3⟩
