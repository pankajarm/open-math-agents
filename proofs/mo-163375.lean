import OMAStatements.S_mo_163375
import Mathlib

open OMA.S_mo_163375 Asymptotics Filter Topology

section W19eGen

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

theorem W19e_exp2 :
    (fun x : 𝔸 => NormedSpace.exp x - 1 - x) =O[𝓝 0] (fun x => ‖x‖ ^ 2) := by
  have h := (NormedSpace.hasFPowerSeriesAt_exp_zero_of_radius_pos
    (NormedSpace.expSeries_radius_pos ℂ 𝔸)).isBigO_sub_partialSum_pow 2
  refine h.congr_left (fun x => ?_)
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, NormedSpace.expSeries_apply_eq]
  abel

theorem W19e_exp3 :
    (fun x : 𝔸 => NormedSpace.exp x - 1 - x - (2⁻¹ : ℂ) • (x * x)) =O[𝓝 0]
      (fun x => ‖x‖ ^ 3) := by
  have h := (NormedSpace.hasFPowerSeriesAt_exp_zero_of_radius_pos
    (NormedSpace.expSeries_radius_pos ℂ 𝔸)).isBigO_sub_partialSum_pow 3
  refine h.congr_left (fun x => ?_)
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, NormedSpace.expSeries_apply_eq,
    pow_two]
  abel

theorem W19e_extract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (K : E) (k : ℕ)
    (h : (fun t : ℂ => t ^ k • K) =O[𝓝 0] (fun t => t ^ (k + 1))) : K = 0 := by
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hC
  have key : ∀ s : ℝ, 0 < s → s < δ → ‖K‖ ≤ C * s := by
    intro s hs hsδ
    have := hball (y := (s : ℂ)) (by simpa [abs_of_pos hs] using hsδ)
    rw [norm_smul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      pow_succ] at this
    have hsk : 0 < s ^ k := pow_pos hs k
    nlinarith [norm_nonneg K]
  have hlim : Tendsto (fun s : ℝ => C * s) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => C * s) (𝓝 0) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖K‖ ≤ C * s := by
    have : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
    filter_upwards [this] with s hs
    exact key s hs.1 hs.2
  have := ge_of_tendsto hlim hev
  exact norm_le_zero_iff.mp this

theorem W19e_ps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (w : ℕ → E) (ε : ℝ)
    (hε : 0 < ε) (hS : ∀ t : ℂ, ‖t‖ < ε → Summable (fun n : ℕ => t ^ (n + 1) • w n)) :
    (fun t : ℂ => (∑' n : ℕ, t ^ (n + 1) • w n) - t • w 0) =O[𝓝 0] (fun t => t ^ 2) := by
  set r₀ : ℝ := ε / 2 with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hsum0 := hS (r₀ : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀pos]; linarith)
  obtain ⟨K, hK⟩ : ∃ K, ∀ n, ‖(r₀ : ℂ) ^ (n + 1) • w n‖ ≤ K := by
    have hb := Metric.isBounded_range_of_tendsto _ hsum0.tendsto_atTop_zero
    obtain ⟨K, hK⟩ := (isBounded_iff_forall_norm_le).mp hb
    exact ⟨K, fun n => hK _ (Set.mem_range_self n)⟩
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0)
  have hw : ∀ n, ‖w n‖ * r₀ ^ (n + 1) ≤ K := by
    intro n
    have := hK n
    rwa [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀pos,
      mul_comm] at this
  refine IsBigO.of_bound (2 * K / r₀ ^ 2) ?_
  have hball : Metric.ball (0 : ℂ) (r₀ / 2) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by positivity)
  filter_upwards [hball] with t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  have htε : ‖t‖ < ε := by linarith
  have hs := hS t htε
  rw [hs.tsum_eq_zero_add]
  simp only [zero_add, pow_one, add_sub_cancel_left]
  set q : ℝ := ‖t‖ / r₀ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ hr₀pos]; linarith
  have hgeom : HasSum (fun n : ℕ => K * q ^ 2 * q ^ n) (K * q ^ 2 * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left (K * q ^ 2)
  have hbound : ∀ n : ℕ, ‖t ^ (n + 1 + 1) • w (n + 1)‖ ≤ K * q ^ 2 * q ^ n := by
    intro n
    rw [norm_smul, norm_pow]
    have e1 : ‖t‖ ^ (n + 1 + 1) * ‖w (n + 1)‖
        = q ^ (n + 1 + 1) * (‖w (n + 1)‖ * r₀ ^ (n + 1 + 1)) := by
      rw [hq, div_pow]; field_simp
    rw [e1]
    calc q ^ (n + 1 + 1) * (‖w (n + 1)‖ * r₀ ^ (n + 1 + 1)) ≤ q ^ (n + 1 + 1) * K :=
          mul_le_mul_of_nonneg_left (hw (n + 1)) (pow_nonneg hq0 _)
      _ = K * q ^ 2 * q ^ n := by ring
  have hle := tsum_of_norm_bounded hgeom hbound
  have hinv : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖∑' n : ℕ, t ^ (n + 1 + 1) • w (n + 1)‖ ≤ K * q ^ 2 * (1 - q)⁻¹ := hle
    _ ≤ K * q ^ 2 * 2 := by gcongr
    _ = 2 * K / r₀ ^ 2 * ‖t ^ 2‖ := by rw [hq, norm_pow]; field_simp

theorem W19e_O1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : ℂ → E) (w : E)
    (hP : (fun t => P t - t • w) =O[𝓝 0] (fun t : ℂ => t ^ 2)) :
    P =O[𝓝 0] (fun t : ℂ => t) := by
  have h1 : (fun t : ℂ => t ^ 2) =O[𝓝 0] (fun t : ℂ => t) := by
    refine IsBigO.of_bound 1 ?_
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [hball] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [norm_pow, one_mul, pow_two]
    exact mul_le_of_le_one_right (norm_nonneg _) ht.le
  have h2 : (fun t : ℂ => t • w) =O[𝓝 0] (fun t : ℂ => t) := by
    refine IsBigO.of_bound ‖w‖ (Eventually.of_forall fun t => ?_)
    rw [norm_smul, mul_comm]
  have := (hP.trans h1).add h2
  refine this.congr_left (fun t => ?_)
  simp

theorem W19e_tendsto {E : Type*} [NormedAddCommGroup E] (P : ℂ → E)
    (hP : P =O[𝓝 0] (fun t : ℂ => t)) : Tendsto P (𝓝 0) (𝓝 0) :=
  hP.trans_tendsto tendsto_id

theorem W19e_exp3' :
    (fun x : 𝔸 => (2 : ℕ) • (NormedSpace.exp x - 1 - x) - x * x) =O[𝓝 0]
      (fun x => ‖x‖ ^ 3) := by
  refine ((W19e_exp3 (𝔸 := 𝔸)).const_smul_left (2 : ℂ)).congr_left (fun x => ?_)
  rw [← Nat.cast_smul_eq_nsmul ℂ, Pi.smul_apply, smul_sub (2 : ℂ) (NormedSpace.exp x - 1 - x),
    smul_smul]
  norm_num

theorem W19e_sqO : (fun t : ℂ => t ^ 2) =O[𝓝 0] (fun t : ℂ => t) := by
  refine IsBigO.of_bound 1 ?_
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by norm_num)
  filter_upwards [hball] with t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  rw [norm_pow, one_mul, pow_two]
  exact mul_le_of_le_one_right (norm_nonneg _) ht.le

theorem W19e_comm (P Q : ℂ → 𝔸) (w v : 𝔸)
    (hP : (fun t => P t - t • w) =O[𝓝 0] (fun t : ℂ => t ^ 2))
    (hQ : (fun t => Q t - t • v) =O[𝓝 0] (fun t : ℂ => t ^ 2))
    (hE : ∀ᶠ t in 𝓝 (0 : ℂ),
      NormedSpace.exp (P t + Q t) = NormedSpace.exp (P t) * NormedSpace.exp (Q t)) :
    v * w = w * v := by
  have hP1 := W19e_O1 P w hP
  have hQ1 := W19e_O1 Q v hQ
  have hPQ1 : (fun t => P t + Q t) =O[𝓝 0] (fun t : ℂ => t) := hP1.add hQ1
  have hPt := W19e_tendsto P hP1
  have hQt := W19e_tendsto Q hQ1
  have hPQt := W19e_tendsto _ hPQ1
  have R3 : ∀ X : ℂ → 𝔸, X =O[𝓝 0] (fun t : ℂ => t) → Tendsto X (𝓝 0) (𝓝 0) →
      (fun t => (2 : ℕ) • (NormedSpace.exp (X t) - 1 - X t) - X t * X t) =O[𝓝 0]
        (fun t : ℂ => t ^ 3) := fun X hX1 hXt =>
    ((W19e_exp3' (𝔸 := 𝔸)).comp_tendsto hXt).trans (hX1.norm_left.pow 3)
  have F2 : ∀ X : ℂ → 𝔸, X =O[𝓝 0] (fun t : ℂ => t) → Tendsto X (𝓝 0) (𝓝 0) →
      (fun t => NormedSpace.exp (X t) - 1 - X t) =O[𝓝 0] (fun t : ℂ => t ^ 2) := fun X hX1 hXt =>
    ((W19e_exp2 (𝔸 := 𝔸)).comp_tendsto hXt).trans (hX1.norm_left.pow 2)
  have mul12 : ∀ X Y : ℂ → 𝔸, X =O[𝓝 0] (fun t : ℂ => t) → Y =O[𝓝 0] (fun t : ℂ => t ^ 2) →
      (fun t => X t * Y t) =O[𝓝 0] (fun t : ℂ => t ^ 3) := fun X Y hX hY =>
    (hX.mul hY).congr_right (fun t => by ring)
  have mul21 : ∀ X Y : ℂ → 𝔸, X =O[𝓝 0] (fun t : ℂ => t ^ 2) → Y =O[𝓝 0] (fun t : ℂ => t) →
      (fun t => X t * Y t) =O[𝓝 0] (fun t : ℂ => t ^ 3) := fun X Y hX hY =>
    (hX.mul hY).congr_right (fun t => by ring)
  have hw1 : (fun t : ℂ => t • w) =O[𝓝 0] (fun t : ℂ => t) := by
    refine IsBigO.of_bound ‖w‖ (Eventually.of_forall fun t => ?_)
    rw [norm_smul, mul_comm]
  have hv1 : (fun t : ℂ => t • v) =O[𝓝 0] (fun t : ℂ => t) := by
    refine IsBigO.of_bound ‖v‖ (Eventually.of_forall fun t => ?_)
    rw [norm_smul, mul_comm]
  have hFP := F2 P hP1 hPt
  have hFQ := F2 Q hQ1 hQt
  have hT1 := R3 P hP1 hPt
  have hT2 := R3 Q hQ1 hQt
  have hT3 := R3 _ hPQ1 hPQt
  have hT4' := mul12 P _ hP1 hFQ
  have hT4 := hT4'.add hT4'
  have hT5' := mul21 _ (fun t => Q t + (NormedSpace.exp (Q t) - 1 - Q t)) hFP
    (hQ1.add (hFQ.trans W19e_sqO))
  have hT5 := hT5'.add hT5'
  have hT6 := mul21 _ P hQ hP1
  have hT7 := mul12 _ _ hv1 hP
  have hT8 := mul21 _ Q hP hQ1
  have hT9 := mul12 _ _ hw1 hQ
  have hsum := ((((((((hT1.add hT2).sub hT3).add hT4).add hT5).sub hT6).sub hT7).add hT8).add hT9)
  have hfin : (fun t : ℂ => t ^ 2 • (v * w - w * v)) =O[𝓝 0] (fun t : ℂ => t ^ (2 + 1)) := by
    refine hsum.congr' ?_ (Eventually.of_forall fun t => rfl)
    filter_upwards [hE] with t ht
    rw [ht]
    simp only [smul_sub, smul_add, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul, two_nsmul, mul_one, one_mul]
    rw [pow_two]
    abel_nf
  have := W19e_extract (v * w - w * v) 2 hfin
  exact sub_eq_zero.mp this

theorem W19e_first (P : ℂ → 𝔸) (w : 𝔸) (L : 𝔸 →L[ℂ] ℂ) (β γ : ℂ)
    (hP : (fun t => P t - t • w) =O[𝓝 0] (fun t : ℂ => t ^ 2))
    (hT : ∀ᶠ t in 𝓝 (0 : ℂ), L (NormedSpace.exp (P t)) = L 1 + β * t + γ * t ^ 2) :
    L w = β := by
  have hP1 := W19e_O1 P w hP
  have hPt := W19e_tendsto P hP1
  have hF : (fun t => NormedSpace.exp (P t) - 1 - P t) =O[𝓝 0] (fun t : ℂ => t ^ 2) :=
    ((W19e_exp2 (𝔸 := 𝔸)).comp_tendsto hPt).trans (hP1.norm_left.pow 2)
  have h1 := (L.isBigO_comp _ _).trans hF
  have h2 := (L.isBigO_comp _ _).trans hP
  have h3 : (fun t : ℂ => γ * t ^ 2) =O[𝓝 0] (fun t : ℂ => t ^ 2) :=
    isBigO_const_mul_self γ _ _
  have hsum := (h1.add h2).sub h3
  have hfin : (fun t : ℂ => t ^ 1 • (β - L w)) =O[𝓝 0] (fun t : ℂ => t ^ (1 + 1)) := by
    refine hsum.congr' ?_ (Eventually.of_forall fun t => rfl)
    filter_upwards [hT] with t ht
    simp only [map_sub, map_smul, ht, smul_eq_mul, pow_one]
    ring
  have := W19e_extract (β - L w) 1 hfin
  exact (sub_eq_zero.mp this).symm

end W19eGen

def W19eA : SL2C := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

def W19eB (t : ℂ) : SL2C := ⟨!![t, -1; 1 - t + t ^ 2, 1 - t], by simp [Matrix.det_fin_two]; ring⟩

def W19eF (t : ℂ) : Bool → SL2C := fun x => if x then W19eA else W19eB t

theorem W19e_rel (t : ℂ) : ∀ r ∈ ({trefoilRel} : Set (FreeGroup Bool)),
    FreeGroup.lift (W19eF t) r = 1 := by
  intro r hr
  rw [Set.mem_singleton_iff] at hr
  subst hr
  simp only [trefoilRel, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, W19eF]
  rw [mul_inv_eq_one]
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_pow, W19eA, W19eB]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def W19eσ (t : ℂ) : TrefoilGroup →* SL2C := PresentedGroup.toGroup (W19e_rel t)

theorem W19e_σa (t : ℂ) : W19eσ t (PresentedGroup.of true) = W19eA := by
  simp [W19eσ, PresentedGroup.toGroup.of, W19eF]

theorem W19e_σb (t : ℂ) : W19eσ t (PresentedGroup.of false) = W19eB t := by
  simp [W19eσ, PresentedGroup.toGroup.of, W19eF]

theorem W19e_σc (t : ℂ) :
    (W19eσ t (PresentedGroup.of true * PresentedGroup.of false)).1 = !![1 - t + t ^ 2, 1 - t; -t, 1] := by
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, W19e_σa, W19e_σb]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [W19eA, W19eB]

theorem W19e_trc (t : ℂ) :
    charOf (W19eσ t) (PresentedGroup.of true * PresentedGroup.of false) = 2 - t + t ^ 2 := by
  rw [charOf, W19e_σc, Matrix.trace_fin_two]
  simp
  ring

theorem W19e_irred (t : ℂ) (ht : ‖t‖ < 1 / 10) : IsIrreducible (W19eσ t) := by
  intro v hv
  by_contra hcon
  push Not at hcon
  obtain ⟨c₁, hc₁⟩ := hcon (PresentedGroup.of true)
  obtain ⟨c₂, hc₂⟩ := hcon (PresentedGroup.of false)
  rw [W19e_σa] at hc₁
  rw [W19e_σb] at hc₂
  have e1 := congrFun hc₁ 0
  have e2 := congrFun hc₁ 1
  have e3 := congrFun hc₂ 0
  have e4 := congrFun hc₂ 1
  simp [W19eA, W19eB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e1 e2 e3 e4
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv
    funext i
    fin_cases i
    · simpa using h0
    · simp [e1, h0]
  have hc1sq : c₁ ^ 2 = -1 := by
    have h : (c₁ ^ 2 + 1) * v 0 = 0 := by rw [e1] at e2; linear_combination -e2
    have := (mul_eq_zero.mp h).resolve_right hv0
    linear_combination this
  have key : t ^ 2 - t + c₁ * (1 - 2 * t) = 0 := by
    have h3 : (t - c₁ - c₂) * v 0 = 0 := by rw [e1] at e3; linear_combination e3
    have hc2 : c₂ = t - c₁ := by
      have := (mul_eq_zero.mp h3).resolve_right hv0; linear_combination -this
    have h4 : ((1 - t + t ^ 2) + (1 - t) * c₁ - c₂ * c₁) * v 0 = 0 := by
      rw [e1] at e4; linear_combination e4
    have := (mul_eq_zero.mp h4).resolve_right hv0
    rw [hc2] at this
    linear_combination this - hc1sq
  have hn1 : ‖c₁‖ = 1 := by
    have h : ‖c₁‖ ^ 2 = 1 := by rw [← norm_pow, hc1sq]; simp
    nlinarith [norm_nonneg c₁]
  have h5 : c₁ * (1 - 2 * t) = t - t ^ 2 := by linear_combination key
  have h6 : ‖c₁ * (1 - 2 * t)‖ = ‖t - t ^ 2‖ := by rw [h5]
  rw [norm_mul, hn1, one_mul] at h6
  have h7 : 1 - 2 * ‖t‖ ≤ ‖1 - 2 * t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (2 * t)
    rw [norm_one, norm_mul] at this
    norm_num at this
    linarith
  have h8 : ‖t - t ^ 2‖ ≤ ‖t‖ + ‖t‖ ^ 2 := by
    calc ‖t - t ^ 2‖ ≤ ‖t‖ + ‖t ^ 2‖ := norm_sub_le _ _
      _ = ‖t‖ + ‖t‖ ^ 2 := by rw [norm_pow]
  nlinarith [norm_nonneg t]

def W19eH : Subgroup TrefoilGroup where
  carrier := {g | ∀ i j, AnalyticOnNhd ℂ (fun t => (W19eσ t g).1 i j) Set.univ}
  one_mem' := by
    intro i j
    simp only [map_one, Matrix.SpecialLinearGroup.coe_one]
    exact analyticOnNhd_const
  mul_mem' := by
    intro x y hx hy i j
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hx i 0).mul (hy 0 j)).add ((hx i 1).mul (hy 1 j))
  inv_mem' := by
    intro x hx i j
    simp only [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · simpa using hx 1 1
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      exact (hx 0 1).neg
    · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      exact (hx 1 0).neg
    · simpa using hx 0 0

theorem W19e_anal (g : TrefoilGroup) (i j : Fin 2) :
    AnalyticOnNhd ℂ (fun t => (W19eσ t g).1 i j) Set.univ := by
  have hgen : ∀ x : Bool, PresentedGroup.of x ∈ W19eH := by
    intro x i j
    cases x
    · simp only [W19e_σb]
      fin_cases i <;> fin_cases j <;> simp [W19eB]
      · exact analyticOnNhd_id
      · exact analyticOnNhd_const
      · exact (analyticOnNhd_const.sub analyticOnNhd_id).add (analyticOnNhd_id.pow 2)
      · exact analyticOnNhd_const.sub analyticOnNhd_id
    · simp only [W19e_σa]
      exact analyticOnNhd_const
  exact PresentedGroup.generated_by _ W19eH hgen g i j

theorem W19e_alg (u : ℕ → TrefoilGroup → Matrix (Fin 2) (Fin 2) ℂ)
    (hu : ∀ n, IsAdCocycle (W19eσ 0) (u n)) (ε : ℝ)
    (hS : ∀ g : TrefoilGroup, ∀ t : ℂ, ‖t‖ < ε → Summable (fun n : ℕ => (t ^ (n + 1)) • u n g))
    (hH : ∀ t : ℂ, ‖t‖ < ε → ∀ g₁ g₂ : TrefoilGroup,
      expLift u (W19eσ 0) t (g₁ * g₂) = expLift u (W19eσ 0) t g₁ * expLift u (W19eσ 0) t g₂)
    (t : ℂ) (ht : ‖t‖ < ε) :
    NormedSpace.exp ((∑' n : ℕ, t ^ (n + 1) • u n (PresentedGroup.of true * PresentedGroup.of false))
      + (W19eσ 0 (PresentedGroup.of true * PresentedGroup.of false)).1
        * (∑' n : ℕ, t ^ (n + 1) • u n (PresentedGroup.of true * PresentedGroup.of false))
        * ((W19eσ 0 (PresentedGroup.of true * PresentedGroup.of false))⁻¹).1)
    = NormedSpace.exp (∑' n : ℕ, t ^ (n + 1) • u n (PresentedGroup.of true * PresentedGroup.of false))
      * NormedSpace.exp ((W19eσ 0 (PresentedGroup.of true * PresentedGroup.of false)).1
        * (∑' n : ℕ, t ^ (n + 1) • u n (PresentedGroup.of true * PresentedGroup.of false))
        * ((W19eσ 0 (PresentedGroup.of true * PresentedGroup.of false))⁻¹).1) := by
  set c : TrefoilGroup := PresentedGroup.of true * PresentedGroup.of false with hc
  set N : Matrix (Fin 2) (Fin 2) ℂ := (W19eσ 0 c).1 with hNdef
  set Ni : Matrix (Fin 2) (Fin 2) ℂ := ((W19eσ 0 c)⁻¹).1 with hNidef
  set P : Matrix (Fin 2) (Fin 2) ℂ := ∑' n : ℕ, t ^ (n + 1) • u n c with hPdef
  have hNNi : N * Ni = 1 := by
    rw [hNdef, hNidef, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hNiN : Ni * N = 1 := by
    rw [hNdef, hNidef, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one]
  have hinv : N⁻¹ = Ni := Matrix.inv_eq_right_inv hNNi
  have hunit : IsUnit N := ⟨⟨N, Ni, hNNi, hNiN⟩, rfl⟩
  have hconj : NormedSpace.exp (N * P * Ni) = N * NormedSpace.exp P * Ni := by
    rw [← hinv]; exact Matrix.exp_conj N P hunit
  have hs1 := hS c t ht
  have hX : ∑' n : ℕ, t ^ (n + 1) • u n (c * c) = P + N * P * Ni := by
    have hcoc : ∀ n, u n (c * c) = u n c + N * u n c * Ni := fun n => (hu n).2 c c
    simp_rw [hcoc, smul_add]
    have e2 : ∀ n : ℕ, t ^ (n + 1) • (N * u n c * Ni) = N * (t ^ (n + 1) • u n c) * Ni := by
      intro n; rw [mul_smul_comm, smul_mul_assoc]
    simp_rw [e2]
    have hs2 : Summable (fun n : ℕ => N * (t ^ (n + 1) • u n c) * Ni) :=
      (hs1.mul_left N).mul_right Ni
    rw [hs1.tsum_add hs2, (hs1.mul_left N).tsum_mul_right Ni, hs1.tsum_mul_left N]
  have hh := hH t ht c c
  simp only [expLift] at hh
  rw [hX, map_mul, Matrix.SpecialLinearGroup.coe_mul, ← hNdef, ← hPdef] at hh
  rw [hconj]
  have hNN : N * N * (Ni * Ni) = 1 := by
    rw [mul_assoc, ← mul_assoc N Ni Ni, hNNi, one_mul, hNNi]
  calc NormedSpace.exp (P + N * P * Ni)
      = NormedSpace.exp (P + N * P * Ni) * (N * N) * (Ni * Ni) := by
        rw [mul_assoc (NormedSpace.exp _) (N * N) (Ni * Ni), hNN, mul_one]
    _ = NormedSpace.exp P * N * (NormedSpace.exp P * N) * (Ni * Ni) := by rw [hh]
    _ = NormedSpace.exp P * (N * NormedSpace.exp P * Ni) := by
        simp only [mul_assoc]; rw [← mul_assoc N Ni Ni, hNNi, one_mul]

theorem W19e_contra (w : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (N Ni : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℝ)
    (hε : 0 < ε)
    (hS : ∀ t : ℂ, ‖t‖ < ε → Summable (fun n : ℕ => t ^ (n + 1) • w n))
    (hE : ∀ t : ℂ, ‖t‖ < ε →
      NormedSpace.exp ((∑' n : ℕ, t ^ (n + 1) • w n) + N * (∑' n : ℕ, t ^ (n + 1) • w n) * Ni)
        = NormedSpace.exp (∑' n : ℕ, t ^ (n + 1) • w n)
          * NormedSpace.exp (N * (∑' n : ℕ, t ^ (n + 1) • w n) * Ni))
    (hT : ∀ t : ℂ, ‖t‖ < ε →
      (NormedSpace.exp (∑' n : ℕ, t ^ (n + 1) • w n) * N).trace = 2 - t + t ^ 2)
    (hN : N = !![1, 1; 0, 1]) (hNi : Ni = !![1, -1; 0, 1]) (htr : (w 0).trace = 0) : False := by
  let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) := FiniteDimensional.complete ℂ _
  have hP := W19e_ps w ε hε hS
  have hQ : (fun t : ℂ => N * (∑' n : ℕ, t ^ (n + 1) • w n) * Ni - t • (N * w 0 * Ni))
      =O[𝓝 0] (fun t : ℂ => t ^ 2) := by
    have h1 := (hP.const_mul_left N).mul
      (isBigO_const_const Ni (one_ne_zero (α := ℂ)) (𝓝 (0 : ℂ)))
    refine (h1.congr_right (fun t => by simp)).congr_left (fun t => ?_)
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    rfl
  have hEv : ∀ᶠ t in 𝓝 (0 : ℂ),
      NormedSpace.exp ((∑' n : ℕ, t ^ (n + 1) • w n) + N * (∑' n : ℕ, t ^ (n + 1) • w n) * Ni)
        = NormedSpace.exp (∑' n : ℕ, t ^ (n + 1) • w n)
          * NormedSpace.exp (N * (∑' n : ℕ, t ^ (n + 1) • w n) * Ni) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    exact hE t ht
  have hcomm := W19e_comm (fun t : ℂ => ∑' n : ℕ, t ^ (n + 1) • w n)
    (fun t : ℂ => N * (∑' n : ℕ, t ^ (n + 1) • w n) * Ni) (w 0) (N * w 0 * Ni) hP hQ hEv
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).comp (LinearMap.mulRight ℂ N))
  have hL : ∀ X, L X = (X * N).trace := fun X => rfl
  have hTv : ∀ᶠ t in 𝓝 (0 : ℂ), L (NormedSpace.exp (∑' n : ℕ, t ^ (n + 1) • w n))
      = L 1 + (-1) * t + 1 * t ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    rw [hL, hL, hT t ht, one_mul, hN]
    simp [Matrix.trace_fin_two]
    ring
  have hfirst := W19e_first (fun t : ℂ => ∑' n : ℕ, t ^ (n + 1) • w n) (w 0) L (-1) 1 hP hTv
  have hfirst' : (w 0 * N).trace = -1 := hfirst
  rw [hN, Matrix.eta_fin_two (w 0)] at hfirst'
  rw [Matrix.eta_fin_two (w 0)] at htr
  have e := congrFun (congrFun hcomm 1) 0
  rw [hN, hNi, Matrix.eta_fin_two (w 0)] at e
  simp [Matrix.mul_fin_two, Matrix.trace_fin_two] at e hfirst' htr
  have hγ : w 0 1 0 = -1 := by linear_combination hfirst' - htr
  rw [hγ] at e
  have : (2 : ℂ) = 0 := by linear_combination -e
  norm_num at this

theorem OMA.solution : type_of% @OMA.S_mo_163375.main := by
  refine ⟨W19eσ 0, 1 / 10, W19eσ, by norm_num, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨PresentedGroup.of true, PresentedGroup.of false, ?_⟩
    rw [W19e_σa, W19e_σb]
    intro h
    have := congrArg (fun M : SL2C => (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
    simp only [Matrix.SpecialLinearGroup.coe_mul] at this
    simp [W19eA, W19eB, Matrix.mul_apply, Fin.sum_univ_two] at this
  · intro t ht
    exact W19e_irred t ht
  · intro g
    have h : (fun t => charOf (W19eσ t) g)
        = fun t => (W19eσ t g).1 0 0 + (W19eσ t g).1 1 1 := by
      funext t
      rw [charOf, Matrix.trace_fin_two]
    rw [h]
    exact ((W19e_anal g 0 0).add (W19e_anal g 1 1)).mono (Set.subset_univ _)
  · refine ⟨PresentedGroup.of true * PresentedGroup.of false, 1 / 20, ?_, ?_⟩
    · norm_num
    · rw [W19e_trc, W19e_trc]
      norm_num
  · rintro u hu ε hε ⟨hS, hH, hT⟩
    have hE := fun t ht => W19e_alg u hu ε hS hH t ht
    apply W19e_contra (fun n => u n (PresentedGroup.of true * PresentedGroup.of false))
      (W19eσ 0 (PresentedGroup.of true * PresentedGroup.of false)).1
      ((W19eσ 0 (PresentedGroup.of true * PresentedGroup.of false))⁻¹).1 ε hε
      (fun t ht => hS _ t ht) hE
    · intro t ht
      have := hT t ht (PresentedGroup.of true * PresentedGroup.of false)
      rw [W19e_trc] at this
      exact this
    · rw [W19e_σc]
      simp
    · rw [Matrix.SpecialLinearGroup.coe_inv, W19e_σc, Matrix.adjugate_fin_two_of]
      simp
    · exact (hu 0).1 _
