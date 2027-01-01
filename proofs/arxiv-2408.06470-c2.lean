import OMAStatements.S_arxiv_2408_06470_c2
import Mathlib

open Filter Topology OMA.S_arxiv_2408_06470_c2 RealInnerProductSpace

namespace GlacierVI

section Hilbert
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strongly monotone Lipschitz case, by the projection and the contraction principle. -/
lemma strong (C : Set H) (hC : IsClosed C) (hc : Convex ℝ C) (hn : C.Nonempty) (g : H → H)
    (L m : ℝ) (hm : 0 < m) (hL : 0 ≤ L) (hg : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hs : ∀ x ∈ C, ∀ y ∈ C, m * ‖x - y‖ ^ 2 ≤ ⟪g x - g y, x - y⟫) :
    ∃ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪g u, v - u⟫ := by
  have hP : ∀ x : H, ∃ p ∈ C, ∀ w ∈ C, ⟪x - p, w - p⟫ ≤ 0 := fun x => by
    obtain ⟨p, hp, h⟩ := exists_norm_eq_iInf_of_complete_convex hn hC.isComplete hc x
    exact ⟨p, hp, (norm_eq_iInf_iff_real_inner_le_zero hc hp).1 h⟩
  choose P hPC hPi using hP
  have hPn : ∀ x y, ‖P x - P y‖ ≤ ‖x - y‖ := by
    intro x y
    have h1 := hPi x (P y) (hPC y)
    have h2 := hPi y (P x) (hPC x)
    have h3 : ‖P x - P y‖ ^ 2 ≤ ⟪x - y, P x - P y⟫ := by
      have e : ⟪x - y, P x - P y⟫ - ‖P x - P y‖ ^ 2
          = -⟪x - P x, P y - P x⟫ - ⟪y - P y, P x - P y⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right]
        ring
      linarith
    have h4 := real_inner_le_norm (x - y) (P x - P y)
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (x - y), norm_nonneg (P x - P y)]
  set L' := L + m with hL'
  have hL'0 : 0 < L' := by positivity
  set ρ := m / L' ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  set k := √(1 - m ^ 2 / L' ^ 2) with hk
  have hk1 : k < 1 := by
    rw [hk, Real.sqrt_lt' one_pos]
    have : 0 < m ^ 2 / L' ^ 2 := by positivity
    linarith
  have hk2 : k ^ 2 = 1 - m ^ 2 / L' ^ 2 := by
    rw [hk, Real.sq_sqrt]
    have : m ^ 2 / L' ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      gcongr
      linarith
    linarith
  have hT : ∀ x ∈ C, ∀ y ∈ C, ‖P (x - ρ • g x) - P (y - ρ • g y)‖ ≤ k * ‖x - y‖ := by
    intro x hx y hy
    refine (hPn _ _).trans ?_
    have h1 := hg x hx y hy
    have h2 := hs x hx y hy
    have h3 : ‖g x - g y‖ ^ 2 ≤ (L' * ‖x - y‖) ^ 2 := by
      gcongr
      exact h1.trans (by gcongr; linarith)
    have h4 : ‖x - ρ • g x - (y - ρ • g y)‖ ^ 2
        = ‖x - y‖ ^ 2 - 2 * ρ * ⟪g x - g y, x - y⟫ + ρ ^ 2 * ‖g x - g y‖ ^ 2 := by
      have : x - ρ • g x - (y - ρ • g y) = (x - y) - ρ • (g x - g y) := by
        rw [smul_sub]; abel
      rw [this, norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, mul_pow,
        Real.norm_eq_abs, sq_abs]
      ring
    have h5 : ‖x - ρ • g x - (y - ρ • g y)‖ ^ 2 ≤ (k * ‖x - y‖) ^ 2 := by
      rw [h4, mul_pow, hk2]
      have h6 : 2 * ρ * (m * ‖x - y‖ ^ 2) ≤ 2 * ρ * ⟪g x - g y, x - y⟫ := by gcongr
      have h7 : ρ ^ 2 * ‖g x - g y‖ ^ 2 ≤ ρ ^ 2 * (L' * ‖x - y‖) ^ 2 := by gcongr
      have h8 : ρ ^ 2 * (L' * ‖x - y‖) ^ 2 = m ^ 2 / L' ^ 2 * ‖x - y‖ ^ 2 := by
        rw [hρ]; field_simp
      have h9 : 2 * ρ * (m * ‖x - y‖ ^ 2) = 2 * (m ^ 2 / L' ^ 2 * ‖x - y‖ ^ 2) := by
        rw [hρ]; field_simp
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h5
  have : CompleteSpace C := hC.completeSpace_coe
  have : Nonempty C := hn.to_subtype
  let T : C → C := fun x => ⟨P (x.1 - ρ • g x.1), hPC _⟩
  have hTc : ContractingWith ⟨k, Real.sqrt_nonneg _⟩ T := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · exact hk1
    · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact hT x.1 x.2 y.1 y.2
  have hfix := hTc.fixedPoint_isFixedPt
  set u := ContractingWith.fixedPoint T hTc
  have hu : P (u.1 - ρ • g u.1) = u.1 := congrArg Subtype.val hfix
  refine ⟨u.1, u.2, fun v hv => ?_⟩
  have h1 := hPi (u.1 - ρ • g u.1) v hv
  rw [hu] at h1
  have e : u.1 - ρ • g u.1 - u.1 = -(ρ • g u.1) := by abel
  rw [e, inner_neg_left, real_inner_smul_left] at h1
  by_contra hneg
  push Not at hneg
  nlinarith

/-- Coercive case on a bounded set, by adding a vanishing multiple of the identity. -/
lemma bounded (C : Set H) (hC : IsClosed C) (hc : Convex ℝ C) (hn : C.Nonempty) (g : H → H)
    (L R q a : ℝ) (ha : 0 < a) (hq : 1 < q) (hL : 0 ≤ L) (hR : ∀ x ∈ C, ‖x‖ ≤ R)
    (hg : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hs : ∀ x ∈ C, ∀ y ∈ C, a * ‖x - y‖ ^ q ≤ ⟪g x - g y, x - y⟫) :
    ∃ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪g u, v - u⟫ := by
  have hR0 : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hn
    exact (norm_nonneg x).trans (hR x hx)
  have key : ∀ n : ℕ, ∃ u ∈ C, ∀ v ∈ C, 0 ≤ ⟪g u + (1 / ((n : ℝ) + 1)) • u, v - u⟫ := by
    intro n
    have he : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine strong C hC hc hn (fun u => g u + (1 / ((n : ℝ) + 1)) • u) (L + 1 / ((n : ℝ) + 1))
      (1 / ((n : ℝ) + 1)) he (by positivity) (fun x hx y hy => ?_) (fun x hx y hy => ?_)
    · have e : g x + (1 / ((n : ℝ) + 1)) • x - (g y + (1 / ((n : ℝ) + 1)) • y)
          = (g x - g y) + (1 / ((n : ℝ) + 1)) • (x - y) := by rw [smul_sub]; abel
      rw [e, add_mul]
      refine (norm_add_le _ _).trans (add_le_add (hg x hx y hy) ?_)
      rw [norm_smul, Real.norm_of_nonneg he.le]
    · have e : g x + (1 / ((n : ℝ) + 1)) • x - (g y + (1 / ((n : ℝ) + 1)) • y)
          = (g x - g y) + (1 / ((n : ℝ) + 1)) • (x - y) := by rw [smul_sub]; abel
      rw [e, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have := hs x hx y hy
      have h2 : 0 ≤ a * ‖x - y‖ ^ q := by positivity
      linarith
  choose u huC hu using key
  have hb : ∀ x ∈ C, ∀ y ∈ C, ⟪x, y - x⟫ ≤ R * (2 * R) := by
    intro x hx y hy
    refine (real_inner_le_norm _ _).trans ?_
    have h1 := hR x hx
    have h2 := hR y hy
    have h3 := norm_sub_le y x
    gcongr
    linarith
  have hdiff : ∀ n k, a * ‖u n - u k‖ ^ q
      ≤ (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) * (R * (2 * R)) := by
    intro n k
    have h1 := hu n (u k) (huC k)
    have h2 := hu k (u n) (huC n)
    have h3 := hs _ (huC n) _ (huC k)
    have h4 := hb _ (huC n) _ (huC k)
    have h5 := hb _ (huC k) _ (huC n)
    rw [inner_add_left, real_inner_smul_left] at h1 h2
    have e : ⟪g (u n) - g (u k), u n - u k⟫
        = -⟪g (u n), u k - u n⟫ - ⟪g (u k), u n - u k⟫ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    have h6 : 1 / ((n : ℝ) + 1) * ⟪u n, u k - u n⟫ ≤ 1 / ((n : ℝ) + 1) * (R * (2 * R)) := by gcongr
    have h7 : 1 / ((k : ℝ) + 1) * ⟪u k, u n - u k⟫ ≤ 1 / ((k : ℝ) + 1) * (R * (2 * R)) := by gcongr
    linarith
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcau : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have hηq : 0 < a * η ^ q := by positivity
    have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (R * (2 * R))) atTop (𝓝 0) := by
      simpa using hzero.mul_const (R * (2 * R))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually_lt_const (half_pos hηq))
    refine ⟨N, fun n hn k hk => ?_⟩
    have h2 := hdiff n k
    have h3 := hN n hn
    have h4 := hN k hk
    rw [dist_eq_norm]
    refine (Real.rpow_lt_rpow_iff (norm_nonneg _) hη.le (by linarith : 0 < q)).1 ?_
    refine lt_of_mul_lt_mul_left ?_ ha.le
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  have hxC : x ∈ C := hC.mem_of_tendsto hx (Eventually.of_forall huC)
  have hgx : Tendsto (fun n => g (u n)) atTop (𝓝 (g x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hx ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hg _ (huC n) _ hxC) ?_
    simpa using hx.const_mul L
  refine ⟨x, hxC, fun v hv => ?_⟩
  have hl : Tendsto (fun n => ⟪g (u n) + (1 / ((n : ℝ) + 1)) • u n, v - u n⟫) atTop
      (𝓝 ⟪g x + (0 : ℝ) • x, v - x⟫) :=
    (hgx.add (hzero.smul hx)).inner (tendsto_const_nhds.sub hx)
  rw [zero_smul, add_zero] at hl
  exact ge_of_tendsto' hl fun n => hu n v hv

/-- The coercive case on an unbounded set. -/
lemma unbounded (K : Set H) (hC : IsClosed K) (hc : Convex ℝ K) (hn : K.Nonempty) (g : H → H)
    (q a : ℝ) (ha : 0 < a) (hq : 1 < q)
    (hg : ∀ R : ℝ, ∃ L, ∀ x ∈ K, ∀ y ∈ K, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hs : ∀ x ∈ K, ∀ y ∈ K, a * ‖x - y‖ ^ q ≤ ⟪g x - g y, x - y⟫) :
    ∃ u ∈ K, ∀ v ∈ K, 0 ≤ ⟪g u, v - u⟫ := by
  obtain ⟨w, hw⟩ := hn
  obtain ⟨R, hR, hR0⟩ : ∃ R : ℝ, ‖g w‖ / a < R ^ (q - 1) ∧ 0 < R :=
    (((tendsto_rpow_atTop (by linarith : 0 < q - 1)).eventually_gt_atTop _).and
      (eventually_gt_atTop 0)).exists
  have hball : ∀ x ∈ K ∩ Metric.closedBall w R, ‖x‖ ≤ ‖w‖ + R := by
    intro x hx
    have h1 := hx.2
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    have := norm_le_norm_add_norm_sub w x
    rw [norm_sub_rev w x] at this
    linarith
  obtain ⟨L, hL⟩ := hg (‖w‖ + R)
  obtain ⟨u, hu, hu'⟩ := bounded (K ∩ Metric.closedBall w R) (hC.inter Metric.isClosed_closedBall)
    (hc.inter (convex_closedBall w R)) ⟨w, hw, Metric.mem_closedBall_self hR0.le⟩ g (max L 0)
    (‖w‖ + R) q a ha hq (le_max_right _ _) hball
    (fun x hx y hy => (hL x hx.1 y hy.1 (hball x hx) (hball y hy)).trans (by
      gcongr; exact le_max_left _ _))
    (fun x hx y hy => hs x hx.1 y hy.1)
  have hlt : ‖u - w‖ < R := by
    have h1 := hu.2
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    refine lt_of_le_of_ne h1 fun h => ?_
    have h2 := hu' w ⟨hw, Metric.mem_closedBall_self hR0.le⟩
    have h3 := hs u hu.1 w hw
    have h4 := real_inner_le_norm (g w) (w - u)
    rw [norm_sub_rev w u] at h4
    have e : ⟪g u - g w, u - w⟫ = -⟪g u, w - u⟫ + ⟪g w, w - u⟫ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [h] at h3 h4
    have h5 : R ^ q = R ^ (q - 1) * R := by
      rw [← Real.rpow_add_one hR0.ne']; congr 1; ring
    rw [div_lt_iff₀ ha] at hR
    rw [h5] at h3
    have h6 : ‖g w‖ * R < R ^ (q - 1) * a * R := by gcongr
    linarith
  refine ⟨u, hu.1, fun v hv => ?_⟩
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * ‖v - u‖ ≤ R - ‖u - w‖ := by
    refine ⟨min 1 ((R - ‖u - w‖) / (‖v - u‖ + 1)), ?_, min_le_left _ _, ?_⟩
    · have : 0 < R - ‖u - w‖ := by linarith
      positivity
    · have h0 : 0 < R - ‖u - w‖ := by linarith
      calc _ ≤ (R - ‖u - w‖) / (‖v - u‖ + 1) * (‖v - u‖ + 1) := by
            gcongr
            · exact min_le_right _ _
            · linarith
        _ = _ := by field_simp
  have hmem : u + t • (v - u) ∈ K ∩ Metric.closedBall w R := by
    refine ⟨hc.add_smul_sub_mem hu.1 hv ⟨ht0.le, ht1⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have e : u + t • (v - u) - w = (u - w) + t • (v - u) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    linarith
  have h1 := hu' _ hmem
  rw [add_sub_cancel_left, real_inner_smul_right] at h1
  exact nonneg_of_mul_nonneg_right h1 ht0

end Hilbert

/-- Existence on a space homeomorphic to a Hilbert space. -/
lemma exists_sol {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (e : X ≃L[ℝ] H)
    (K : Set X) (hK : IsClosed K) (hc : Convex ℝ K) (hn : K.Nonempty) (F : X → StrongDual ℝ X)
    (q a : ℝ) (ha : 0 < a) (hq : 1 < q) (hF : LipschitzOnBounded K F) (hs : CoerciveWith K F q a)
    (l : StrongDual ℝ X) : ∃ s, Solves K F l s := by
  set E : H →L[ℝ] X := e.symm.toContinuousLinearMap with hE
  have hEe : ∀ x, E (e x) = x := fun x => e.symm_apply_apply x
  set g : H → H := fun y => (InnerProductSpace.toDual ℝ H).symm ((F (E y) - l).comp E) with hg
  have hgi : ∀ y z, ⟪g y, z⟫ = F (E y) (E z) - l (E z) := by
    intro y z
    rw [hg]
    simp only [InnerProductSpace.toDual_symm_apply]
    simp
  have hpre : ∀ y ∈ e.symm ⁻¹' K, E y ∈ K := fun y hy => hy
  have hee : 0 < ‖e.toContinuousLinearMap‖ + 1 := by positivity
  have hA : ∀ R : ℝ, ∃ L, ∀ x ∈ e.symm ⁻¹' K, ∀ y ∈ e.symm ⁻¹' K, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖g x - g y‖ ≤ L * ‖x - y‖ := by
    intro R
    obtain ⟨C, hC⟩ := hF (‖E‖ * R)
    refine ⟨max C 0 * ‖E‖ * ‖E‖, fun x hx y hy hxR hyR => ?_⟩
    have h1 := hC _ (hpre x hx) _ (hpre y hy) ((E.le_opNorm x).trans (by gcongr))
      ((E.le_opNorm y).trans (by gcongr))
    have h2 : g x - g y = (InnerProductSpace.toDual ℝ H).symm ((F (E x) - F (E y)).comp E) := by
      rw [hg, ← map_sub]
      congr 1
      ext z
      simp
    rw [h2, LinearIsometryEquiv.norm_map]
    calc _ ≤ ‖F (E x) - F (E y)‖ * ‖E‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (max C 0 * ‖E x - E y‖) * ‖E‖ := by
          gcongr
          exact h1.trans (by gcongr; exact le_max_left _ _)
      _ ≤ (max C 0 * (‖E‖ * ‖x - y‖)) * ‖E‖ := by
          gcongr
          rw [← map_sub]
          exact E.le_opNorm _
      _ = _ := by ring
  have hB : ∀ x ∈ e.symm ⁻¹' K, ∀ y ∈ e.symm ⁻¹' K,
      a / (‖e.toContinuousLinearMap‖ + 1) ^ q * ‖x - y‖ ^ q ≤ ⟪g x - g y, x - y⟫ := by
    intro x hx y hy
    have h1 := hs _ (hpre x hx) _ (hpre y hy)
    have h2 : ⟪g x - g y, x - y⟫ = (F (E x) - F (E y)) (E x - E y) := by
      rw [inner_sub_left, hgi, hgi, ← map_sub]
      simp
    rw [h2]
    refine le_trans ?_ h1
    have h3 : ‖x - y‖ ≤ (‖e.toContinuousLinearMap‖ + 1) * ‖E x - E y‖ := by
      have h4 := e.toContinuousLinearMap.le_opNorm (E x - E y)
      have h5 : e.toContinuousLinearMap (E x - E y) = x - y := by
        rw [← map_sub]; exact e.apply_symm_apply _
      rw [h5] at h4
      refine h4.trans ?_
      gcongr
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    gcongr
    rw [mul_comm, ← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (norm_nonneg _) h3 (by linarith)
  obtain ⟨u, hu, hu'⟩ := unbounded (e.symm ⁻¹' K) (hK.preimage e.symm.continuous)
    (hc.linear_preimage e.symm.toLinearMap)
    (by obtain ⟨x, hx⟩ := hn; exact ⟨e x, by simpa using hx⟩) g q
    (a / (‖e.toContinuousLinearMap‖ + 1) ^ q) (by positivity) hq hA hB
  refine ⟨E u, hu, fun σ hσ => ?_⟩
  have := hu' (e σ) (by simpa using hσ)
  rw [hgi, map_sub, hEe] at this
  linarith

end GlacierVI

open GlacierVI in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06470_c2.main := by
  intro X H _ _ _ _ _ e K Φ A M q α δ ε dt hK hc hn hΦ hA hM hq hdt hε hε1 hlt hcA hcΦ
  have ha : 0 < dt * (ε * α - (1 - ε) * δ) := mul_pos hdt (by linarith)
  have hco : CoerciveWith K (update dt ε Φ A M) q (dt * (ε * α - (1 - ε) * δ)) := by
    intro v hv w hw
    have h1 := hcA v hv w hw
    have h2 := hcΦ v hv w hw
    have h3 := hM (v - w)
    have e : (update dt ε Φ A M v - update dt ε Φ A M w) (v - w)
        = dt * ((1 - ε) * (Φ v - Φ w) (v - w) + ε * (A v - A w) (v - w)) + M (v - w) (v - w) := by
      simp [update]
      ring
    rw [e]
    have h4 : (1 - ε) * (-δ * ‖v - w‖ ^ q) ≤ (1 - ε) * (Φ v - Φ w) (v - w) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h5 : ε * (α * ‖v - w‖ ^ q) ≤ ε * (A v - A w) (v - w) := by gcongr
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hdt.le
    linarith
  have hLip : LipschitzOnBounded K (update dt ε Φ A M) := by
    intro R
    obtain ⟨C₁, h₁⟩ := hΦ R
    obtain ⟨C₂, h₂⟩ := hA R
    refine ⟨dt * ((1 - ε) * C₁ + ε * C₂) + ‖M‖, fun v hv w hw hvR hwR => ?_⟩
    have e : update dt ε Φ A M v - update dt ε Φ A M w
        = dt • ((1 - ε) • (Φ v - Φ w) + ε • (A v - A w)) + M (v - w) := by
      simp only [update, map_sub]
      module
    rw [e]
    have h3 := h₁ v hv w hw hvR hwR
    have h4 := h₂ v hv w hw hvR hwR
    have h0 : 0 ≤ 1 - ε := by linarith
    calc _ ≤ ‖dt • ((1 - ε) • (Φ v - Φ w) + ε • (A v - A w))‖ + ‖M (v - w)‖ := norm_add_le _ _
      _ ≤ dt * ((1 - ε) * ‖Φ v - Φ w‖ + ε * ‖A v - A w‖) + ‖M‖ * ‖v - w‖ := by
          refine add_le_add ?_ (M.le_opNorm _)
          rw [norm_smul, Real.norm_of_nonneg hdt.le]
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg hε]
      _ ≤ dt * ((1 - ε) * (C₁ * ‖v - w‖) + ε * (C₂ * ‖v - w‖)) + ‖M‖ * ‖v - w‖ := by gcongr
      _ = _ := by ring
  have stab : ∀ (l₁ l₂ : StrongDual ℝ X) (s₁ s₂ : X), Solves K (update dt ε Φ A M) l₁ s₁ →
      Solves K (update dt ε Φ A M) l₂ s₂ →
      dt * (ε * α - (1 - ε) * δ) * ‖s₁ - s₂‖ ^ (q - 1) ≤ ‖l₁ - l₂‖ := by
    intro l₁ l₂ s₁ s₂ h₁ h₂
    rcases (norm_nonneg (s₁ - s₂)).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      exact norm_nonneg _
    have h3 := hco s₁ h₁.1 s₂ h₂.1
    have h4 := h₁.2 s₂ h₂.1
    have h5 := h₂.2 s₁ h₁.1
    have h6 : (l₁ - l₂) (s₁ - s₂) ≤ ‖l₁ - l₂‖ * ‖s₁ - s₂‖ :=
      (le_abs_self _).trans ((l₁ - l₂).le_opNorm _)
    have h7 : ‖s₁ - s₂‖ ^ q = ‖s₁ - s₂‖ ^ (q - 1) * ‖s₁ - s₂‖ := by
      rw [← Real.rpow_add_one h0.ne']; congr 1; ring
    rw [h7, ← mul_assoc] at h3
    refine le_of_mul_le_mul_right ?_ h0
    simp only [map_sub, sub_apply] at h3 h4 h5 h6 ⊢
    linarith
  refine ⟨fun l => ?_, stab⟩
  obtain ⟨s, hs⟩ := exists_sol e K hK hc hn _ q _ ha hq hLip hco l
  refine ⟨s, hs, fun s' hs' => ?_⟩
  have h := stab l l s' s hs' hs
  rw [sub_self, norm_zero] at h
  by_contra hne
  have h1 : 0 < ‖s' - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have : 0 < dt * (ε * α - (1 - ε) * δ) * ‖s' - s‖ ^ (q - 1) := by positivity
  linarith
