import OMAStatements.S_mo_100903_c2
import Mathlib

namespace OMA_H_rw
open MeasureTheory ProbabilityTheory Filter OMA.S_mo_100903_c2
open scoped Topology

section wald
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A bounded real function that is measurable for the sigma-algebra `F`. -/
def Bm (F : MeasurableSpace Ω) (f : Ω → ℝ) : Prop :=
  Measurable[F] f ∧ ∃ C : ℝ, ∀ ω, |f ω| ≤ C

lemma Bm.add {F : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Bm F f) (hg : Bm F g) :
    Bm F (fun ω => f ω + g ω) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun ω => (abs_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩

lemma Bm.sub {F : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Bm F f) (hg : Bm F g) :
    Bm F (fun ω => f ω - g ω) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.sub hg.1, C + D, fun ω => (abs_sub _ _).trans (add_le_add (hC ω) (hD ω))⟩

lemma Bm.mul {F : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Bm F f) (hg : Bm F g) :
    Bm F (fun ω => f ω * g ω) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, C * D, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))

lemma Bm.const (F : MeasurableSpace Ω) (c : ℝ) : Bm F (fun _ => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

lemma Bm.mono {F G : MeasurableSpace Ω} {f : Ω → ℝ} (h : F ≤ G) (hf : Bm F f) : Bm G f :=
  ⟨hf.1.mono h le_rfl, hf.2⟩

lemma Bm.sq {F : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Bm F f) : Bm F (fun ω => f ω ^ 2) := by
  have h := hf.mul hf
  simpa [pow_two] using h

lemma Bm.sum {F : MeasurableSpace Ω} (s : Finset ℕ) {f : ℕ → Ω → ℝ} (h : ∀ k ∈ s, Bm F (f k)) :
    Bm F (fun ω => ∑ k ∈ s, f k ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using Bm.const F 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma Bm.integrable {F : MeasurableSpace Ω} {f : Ω → ℝ} (hF : F ≤ mΩ) (hf : Bm F f) :
    Integrable f P := by
  obtain ⟨C, hC⟩ := hf.2
  exact Integrable.of_bound (hf.1.mono hF le_rfl).aestronglyMeasurable C
    (ae_of_all _ (fun ω => by rw [Real.norm_eq_abs]; exact hC ω))

/-- A Wald-type second moment identity: centred increments `Z k`, independent of the past `F k`,
weighted by bounded predictable coefficients `a k`. -/
lemma wald (F G : ℕ → MeasurableSpace Ω) (hFmono : Monotone F) (hF : ∀ k, F k ≤ mΩ)
    (hG : ∀ k, G k ≤ F (k + 1)) (hind : ∀ k, Indep (F k) (G k) P)
    (Z a : ℕ → Ω → ℝ) (hZ : ∀ k, Bm (G k) (Z k)) (ha : ∀ k, Bm (F k) (a k))
    (s2 : ℝ) (hZ0 : ∀ k, ∫ ω, Z k ω ∂P = 0) (hZ2 : ∀ k, ∫ ω, (Z k ω) ^ 2 ∂P = s2) (N : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range N, Z k ω * a k ω) ^ 2 ∂P
      = s2 * ∑ k ∈ Finset.range N, ∫ ω, (a k ω) ^ 2 ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hR : Bm (F N) (fun ω => ∑ k ∈ Finset.range N, Z k ω * a k ω) :=
      Bm.sum _ (fun k hk =>
        ((hZ k).mono ((hG k).trans (hFmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))).mul
          ((ha k).mono (hFmono (Finset.mem_range.mp hk).le)))
    have hGm : G N ≤ mΩ := (hG N).trans (hF (N + 1))
    have e : ∀ ω, (∑ k ∈ Finset.range (N + 1), Z k ω * a k ω) ^ 2
        = (∑ k ∈ Finset.range N, Z k ω * a k ω) ^ 2
          + 2 * (((∑ k ∈ Finset.range N, Z k ω * a k ω) * a N ω) * Z N ω)
          + (a N ω) ^ 2 * (Z N ω) ^ 2 := by
      intro ω
      rw [Finset.sum_range_succ]
      ring
    simp_rw [e]
    have hRa : Bm (F N) (fun ω => (∑ k ∈ Finset.range N, Z k ω * a k ω) * a N ω) := hR.mul (ha N)
    have i1 : Integrable (fun ω => (∑ k ∈ Finset.range N, Z k ω * a k ω) ^ 2) P :=
      hR.sq.integrable (hF N)
    have i2 : Integrable
        (fun ω => 2 * (((∑ k ∈ Finset.range N, Z k ω * a k ω) * a N ω) * Z N ω)) P :=
      ((Bm.const mΩ 2).mul ((hRa.mono (hF N)).mul ((hZ N).mono hGm))).integrable le_rfl
    have i3 : Integrable (fun ω => (a N ω) ^ 2 * (Z N ω) ^ 2) P :=
      (((ha N).sq.mono (hF N)).mul ((hZ N).sq.mono hGm)).integrable le_rfl
    have ind1 : IndepFun (fun ω => (∑ k ∈ Finset.range N, Z k ω * a k ω) * a N ω) (Z N) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (hind N) hRa.1.comap_le)
        (hZ N).1.comap_le
    have ind2 : IndepFun (fun ω => (a N ω) ^ 2) (fun ω => (Z N ω) ^ 2) P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (hind N) (ha N).sq.1.comap_le)
        (hZ N).sq.1.comap_le
    have s1 := integral_add (i1.add i2) i3
    have s1' := integral_add i1 i2
    simp only [Pi.add_apply] at s1
    rw [s1, s1', integral_const_mul,
      ind1.integral_fun_mul_eq_mul_integral (hRa.mono (hF N)).1.aestronglyMeasurable
        ((hZ N).mono hGm).1.aestronglyMeasurable,
      ind2.integral_fun_mul_eq_mul_integral ((ha N).sq.mono (hF N)).1.aestronglyMeasurable
        ((hZ N).sq.mono hGm).1.aestronglyMeasurable, ih, Finset.sum_range_succ]
    simp only [hZ0 N, hZ2 N]
    ring

end wald

section sums

/-- Summing against the indicator of an initial segment. -/
lemma sum_ind (f : ℕ → ℝ) (T N : ℕ) (h : T ≤ N) :
    ∑ k ∈ Finset.range N, f k * (if k < T then (1 : ℝ) else 0) = ∑ k ∈ Finset.range T, f k := by
  have e : (Finset.range N).filter (fun k => k < T) = Finset.range T := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, e]

lemma sum_ind_sq (T n N : ℕ) (hT : T ≤ N) (hn : n ≤ N) :
    ∑ k ∈ Finset.range N, ((if k < T then (1 : ℝ) else 0) - (if k < n then (1 : ℝ) else 0)) ^ 2
      = |(T : ℝ) - (n : ℝ)| := by
  have e : ∀ k, ((if k < T then (1 : ℝ) else 0) - (if k < n then (1 : ℝ) else 0)) ^ 2
      = 1 * (if k < max T n then (1 : ℝ) else 0) - 1 * (if k < min T n then (1 : ℝ) else 0) := by
    intro k
    rcases le_total T n with h | h
    · rw [max_eq_right h, min_eq_left h]
      by_cases h1 : k < T
      · have h2 : k < n := lt_of_lt_of_le h1 h
        simp [h1, h2]
      · by_cases h2 : k < n <;> simp [h1, h2]
    · rw [max_eq_left h, min_eq_right h]
      by_cases h2 : k < n
      · have h1 : k < T := lt_of_lt_of_le h2 h
        simp [h1, h2]
      · by_cases h1 : k < T <;> simp [h1, h2]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, sum_ind _ _ _ (max_le hT hn), sum_ind _ _ _ ((min_le_left _ _).trans hT)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases le_total T n with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

end sums

section walk
variable {Ω : Type} {S : Finset (ℤ × ℤ)} (ξ : ℕ → Ω → S)

lemma X_succ (n : ℕ) (ω : Ω) : walkX ξ (n + 1) ω = walkX ξ n ω + (ξ n ω).1.1 :=
  Finset.sum_range_succ _ _

lemma Y_succ (n : ℕ) (ω : Ω) : walkY ξ (n + 1) ω = walkY ξ n ω + (ξ n ω).1.2 :=
  Finset.sum_range_succ _ _

lemma step_pos (hpos : ∀ s ∈ S, 0 < s.1) (n : ℕ) (ω : Ω) : 1 ≤ (ξ n ω).1.1 := by
  have h := hpos _ (ξ n ω).2
  omega

lemma X_ge (hpos : ∀ s ∈ S, 0 < s.1) (n : ℕ) (ω : Ω) : (n : ℤ) ≤ walkX ξ n ω := by
  induction n with
  | zero => simp [walkX]
  | succ n ih =>
    rw [X_succ]
    have h := step_pos ξ hpos n ω
    push_cast
    omega

lemma X_mono (hpos : ∀ s ∈ S, 0 < s.1) (ω : Ω) {k l : ℕ} (h : k ≤ l) :
    walkX ξ k ω ≤ walkX ξ l ω := by
  induction l, h using Nat.le_induction with
  | base => exact le_rfl
  | succ l _ ih =>
    rw [X_succ]
    have h := step_pos ξ hpos l ω
    omega

lemma hit_spec (hpos : ∀ s ∈ S, 0 < s.1) (M : ℕ) (ω : Ω) :
    (M : ℤ) ≤ walkX ξ (hit ξ M ω) ω :=
  Nat.sInf_mem (s := {n : ℕ | (M : ℤ) ≤ walkX ξ n ω}) ⟨M, X_ge ξ hpos M ω⟩

lemma hit_le (hpos : ∀ s ∈ S, 0 < s.1) (M : ℕ) (ω : Ω) : hit ξ M ω ≤ M :=
  Nat.sInf_le (s := {n : ℕ | (M : ℤ) ≤ walkX ξ n ω}) (X_ge ξ hpos M ω)

lemma lt_hit_iff (hpos : ∀ s ∈ S, 0 < s.1) (M k : ℕ) (ω : Ω) :
    k < hit ξ M ω ↔ walkX ξ k ω < M := by
  constructor
  · intro h
    by_contra h'
    exact (Nat.notMem_of_lt_sInf (s := {n : ℕ | (M : ℤ) ≤ walkX ξ n ω}) h) (not_lt.mp h')
  · intro h
    by_contra h'
    have h1 := X_mono ξ hpos ω (not_lt.mp h')
    have h2 := hit_spec ξ hpos M ω
    omega

lemma hit_over (hpos : ∀ s ∈ S, 0 < s.1) (C : ℤ) (hC : ∀ s ∈ S, s.1 ≤ C) (M : ℕ) (ω : Ω) :
    walkX ξ (hit ξ M ω) ω ≤ M + C := by
  have hC0 : 0 < C := lt_of_lt_of_le (hpos _ (ξ 0 ω).2) (hC _ (ξ 0 ω).2)
  rcases Nat.eq_zero_or_pos (hit ξ M ω) with h | h
  · rw [h]
    simp only [walkX, Finset.range_zero, Finset.sum_empty]
    omega
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have h1 := (lt_hit_iff ξ hpos M t ω).mp (by omega)
    rw [ht, X_succ]
    have h2 := hC _ (ξ t ω).2
    omega

end walk

section meas
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {S : Finset (ℤ × ℤ)} (ξ : ℕ → Ω → S)

/-- The past before step `k`. -/
abbrev Fk (k : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ {i : ℕ | i < k}, MeasurableSpace.comap (ξ i) inferInstance

/-- The sigma-algebra of step `k`. -/
abbrev Gk (k : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (ξ i) inferInstance

lemma comap_le_Fk (i k : ℕ) (h : i < k) :
    MeasurableSpace.comap (ξ i) inferInstance ≤ Fk ξ k :=
  le_iSup₂_of_le i h le_rfl

lemma comap_le_Gk (k : ℕ) : MeasurableSpace.comap (ξ k) inferInstance ≤ Gk ξ k :=
  le_iSup₂_of_le k (Set.mem_singleton k) le_rfl

lemma Fk_mono : Monotone (Fk ξ) := fun _ _ h =>
  iSup₂_le fun i hi => comap_le_Fk ξ i _ (lt_of_lt_of_le hi h)

lemma Fk_le (hξ : ∀ n, Measurable (ξ n)) (k : ℕ) : Fk ξ k ≤ mΩ :=
  iSup₂_le fun i _ => (hξ i).comap_le

lemma Gk_le_F (k : ℕ) : Gk ξ k ≤ Fk ξ (k + 1) :=
  iSup₂_le fun i hi => by
    rw [Set.mem_singleton_iff] at hi
    rw [hi]
    exact comap_le_Fk ξ k (k + 1) (Nat.lt_succ_self k)

lemma FG_indep {P : Measure Ω} (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P) (k : ℕ) :
    Indep (Fk ξ k) (Gk ξ k) P :=
  indep_iSup_of_disjoint (fun i => (hξ i).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp hind)
    (Set.disjoint_left.mpr (fun i hi hi' => by
      rw [Set.mem_singleton_iff] at hi'
      have hi2 : i < k := hi
      omega))

lemma Bm_step (φ : S → ℝ) (k : ℕ) : Bm (Gk ξ k) (fun ω => φ (ξ k ω)) := by
  refine ⟨?_, ∑ s : S, |φ s|, fun ω =>
    Finset.single_le_sum (f := fun s => |φ s|) (fun s _ => abs_nonneg _) (Finset.mem_univ (ξ k ω))⟩
  have h : Measurable[MeasurableSpace.comap (ξ k) inferInstance] (fun ω => φ (ξ k ω)) :=
    (Measurable.of_discrete (f := φ)).comp (comap_measurable (ξ k))
  exact h.mono (comap_le_Gk ξ k) le_rfl

lemma meas_X (k : ℕ) : Measurable[Fk ξ k] (fun ω => walkX ξ k ω) := by
  unfold walkX
  refine Finset.measurable_fun_sum _ (fun i hi => ?_)
  have h : Measurable[MeasurableSpace.comap (ξ i) inferInstance] (fun ω => (ξ i ω).1.1) :=
    (Measurable.of_discrete (f := fun s : S => s.1.1)).comp (comap_measurable (ξ i))
  exact h.mono (comap_le_Fk ξ i k (Finset.mem_range.mp hi)) le_rfl

lemma Bm_pred (h : ℤ → ℝ) (C : ℝ) (hC : ∀ x, |h x| ≤ C) (k : ℕ) :
    Bm (Fk ξ k) (fun ω => h (walkX ξ k ω)) :=
  ⟨(Measurable.of_discrete (f := h)).comp (meas_X ξ k), C, fun _ => hC _⟩

lemma E_eq {P : Measure Ω} (μ : PMF S) (hξ : ∀ n, Measurable (ξ n))
    (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) (φ : S → ℝ) (k : ℕ) :
    ∫ ω, φ (ξ k ω) ∂P = ∑ s : S, (μ s).toReal * φ s := by
  rw [← integral_map (hξ k).aemeasurable (Measurable.of_discrete (f := φ)).aestronglyMeasurable,
    hlaw k, PMF.integral_eq_sum]
  simp [smul_eq_mul]

end meas

section reals

lemma abs_bound (t nn x m C Ub r : ℝ) (hU : 1 ≤ Ub) (hr : 0 < r) (_hrm : r ^ 2 = m)
    (h1 : m ≤ x) (h2 : x ≤ m + C) (h3 : nn ≤ Ub⁻¹ * m) (h4 : Ub⁻¹ * m < nn + 1) :
    |t - nn| ≤ (1 + (C + r / 2) / Ub) + (1 / (2 * Ub * r)) * (x - Ub * t) ^ 2 := by
  have hU0 : 0 < Ub := lt_of_lt_of_le one_pos hU
  obtain ⟨q, hq⟩ : ∃ q, q = x - Ub * t := ⟨_, rfl⟩
  rw [← hq]
  have hq1 : |q| ≤ r / 2 + q ^ 2 / (2 * r) := by
    have h : 2 * |q| * r ≤ r ^ 2 + q ^ 2 := by nlinarith [sq_nonneg (|q| - r), sq_abs q]
    have e : r / 2 + q ^ 2 / (2 * r) = (r ^ 2 + q ^ 2) / (2 * r) := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hq2 : |Ub * t - m| ≤ C + |q| := by
    have e : Ub * t - m = (x - m) - q := by rw [hq]; ring
    have a1 := le_abs_self q
    have a2 := neg_abs_le q
    rw [abs_le, e]
    constructor <;> linarith
  have hq3 : |t - Ub⁻¹ * m| = |Ub * t - m| / Ub := by
    have e : t - Ub⁻¹ * m = (Ub * t - m) / Ub := by field_simp
    rw [e, abs_div, abs_of_pos hU0]
  have hq4 : |Ub⁻¹ * m - nn| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hq5 : |t - nn| ≤ |t - Ub⁻¹ * m| + |Ub⁻¹ * m - nn| := by
    have h := abs_add_le (t - Ub⁻¹ * m) (Ub⁻¹ * m - nn)
    rwa [sub_add_sub_cancel] at h
  have hq6 : |Ub * t - m| / Ub ≤ (C + (r / 2 + q ^ 2 / (2 * r))) / Ub :=
    div_le_div_of_nonneg_right (by linarith) hU0.le
  have e : (1 + (C + r / 2) / Ub) + (1 / (2 * Ub * r)) * q ^ 2
      = (C + (r / 2 + q ^ 2 / (2 * r))) / Ub + 1 := by
    field_simp
    ring
  rw [e]
  rw [hq3] at hq5
  linarith

lemma fin_bound (C Ub r V m : ℝ) (hU : 1 ≤ Ub) (hr : 1 ≤ r) (hrm : r ^ 2 = m) (hC : 0 ≤ C)
    (hV : 0 ≤ V) :
    (1 + (C + r / 2) / Ub) + (1 / (2 * Ub * r)) * (V * m) ≤ (2 + C + V) * r := by
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hU0 : 0 < Ub := lt_of_lt_of_le one_pos hU
  have e1 : (C + r / 2) / Ub ≤ C + r / 2 := div_le_self (by positivity) hU
  have e2 : (1 / (2 * Ub * r)) * (V * m) = (V * r / 2) / Ub := by
    rw [← hrm]
    field_simp
  have e3 : (V * r / 2) / Ub ≤ V * r / 2 := div_le_self (by positivity) hU
  rw [e2]
  nlinarith [mul_nonneg hC (sub_nonneg.mpr hr), mul_nonneg hV hr0.le]

end reals

section mainsec
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Finset (ℤ × ℤ)} (μ : PMF S) (ξ : ℕ → Ω → S)

/-- The horizontal step as a real number. -/
def uu (s : S) : ℝ := (s.1.1 : ℝ)

/-- The centred combination `V - U * Vbar / Ubar`. -/
noncomputable def ww (s : S) : ℝ := (s.1.2 : ℝ) - (s.1.1 : ℝ) * (meanV μ / meanU μ)

/-- The centred horizontal step `U - Ubar`. -/
noncomputable def uc (s : S) : ℝ := (s.1.1 : ℝ) - meanU μ

noncomputable def varU : ℝ := ∑ s : S, (μ s).toReal * (uc μ s) ^ 2

/-- Indicator of `X_k < M`, that is of `k < T`. -/
noncomputable def bb (M k : ℕ) (ω : Ω) : ℝ := if walkX ξ k ω < (M : ℤ) then 1 else 0

/-- Indicator of `k < n`. -/
noncomputable def cc (n k : ℕ) : ℝ := if k < n then 1 else 0

/-- The deterministic comparison time `floor (M / Ubar)`. -/
noncomputable def nM (M : ℕ) : ℕ := ⌊(meanU μ)⁻¹ * (M : ℝ)⌋₊

noncomputable def Dfun (M : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (M + nM μ M), ww μ (ξ k ω) * (bb ξ M k ω - cc (nM μ M) k)

noncomputable def Qfun (M : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (M + nM μ M), uc μ (ξ k ω) * bb ξ M k ω

noncomputable def Afun (M : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (M : ℝ))⁻¹ * ∑ k ∈ Finset.range (nM μ M), ww μ (ξ k ω)

noncomputable def Rfun (ρ : ℝ) (M : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt (M : ℝ))⁻¹ * (Dfun μ ξ M ω + ρ * ((walkX ξ (hit ξ M ω) ω : ℝ) - (M : ℝ)))

lemma sum_one (hξ : ∀ n, Measurable (ξ n)) (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) :
    ∑ s : S, (μ s).toReal = 1 := by
  have h := E_eq ξ μ hξ hlaw (fun _ => (1 : ℝ)) 0
  rw [integral_const] at h
  simpa using h.symm

lemma meanU_ge (hpos : ∀ s ∈ S, 0 < s.1) (hξ : ∀ n, Measurable (ξ n))
    (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) : 1 ≤ meanU μ := by
  have h : ∑ s : S, (μ s).toReal ≤ ∑ s : S, (μ s).toReal * (s.1.1 : ℝ) := by
    refine Finset.sum_le_sum (fun s _ => ?_)
    have h1 : (1 : ℤ) ≤ s.1.1 := by
      have := hpos _ s.2
      omega
    have h2 : (1 : ℝ) ≤ (s.1.1 : ℝ) := by exact_mod_cast h1
    have h3 : 0 ≤ (μ s).toReal := ENNReal.toReal_nonneg
    nlinarith
  rw [sum_one μ ξ hξ hlaw] at h
  exact h

lemma ww_mean (hpos : ∀ s ∈ S, 0 < s.1) (hξ : ∀ n, Measurable (ξ n))
    (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) : ∑ s : S, (μ s).toReal * ww μ s = 0 := by
  have hU : meanU μ ≠ 0 := (lt_of_lt_of_le one_pos (meanU_ge μ ξ hpos hξ hlaw)).ne'
  have e : ∀ ρ : ℝ, ∑ s : S, (μ s).toReal * ((s.1.2 : ℝ) - (s.1.1 : ℝ) * ρ)
      = meanV μ - meanU μ * ρ := by
    intro ρ
    unfold meanV meanU
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  have e2 : meanU μ * (meanV μ / meanU μ) = meanV μ := by field_simp
  have e3 := e (meanV μ / meanU μ)
  rw [e2, sub_self] at e3
  exact e3

lemma uc_mean (hξ : ∀ n, Measurable (ξ n)) (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) :
    ∑ s : S, (μ s).toReal * uc μ s = 0 := by
  have e : ∑ s : S, (μ s).toReal * uc μ s
      = meanU μ - (∑ s : S, (μ s).toReal) * meanU μ := by
    unfold uc
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rfl
  rw [e, sum_one μ ξ hξ hlaw, one_mul, sub_self]

lemma waldS (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) (φ : S → ℝ)
    (hφ : ∑ s : S, (μ s).toReal * φ s = 0) (a : ℕ → Ω → ℝ) (ha : ∀ k, Bm (Fk ξ k) (a k))
    (N : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range N, φ (ξ k ω) * a k ω) ^ 2 ∂P
      = (∑ s : S, (μ s).toReal * φ s ^ 2) * ∑ k ∈ Finset.range N, ∫ ω, (a k ω) ^ 2 ∂P :=
  wald (Fk ξ) (Gk ξ) (Fk_mono ξ) (Fk_le ξ hξ) (Gk_le_F ξ) (FG_indep ξ hξ hind)
    (fun k ω => φ (ξ k ω)) a (fun k => Bm_step ξ φ k) ha _
    (fun k => (E_eq ξ μ hξ hlaw φ k).trans hφ) (fun k => E_eq ξ μ hξ hlaw (fun s => φ s ^ 2) k) N

lemma bb_eq (hpos : ∀ s ∈ S, 0 < s.1) (M k : ℕ) (ω : Ω) :
    bb ξ M k ω = if k < hit ξ M ω then 1 else 0 := by
  unfold bb
  by_cases h : k < hit ξ M ω
  · rw [if_pos h, if_pos ((lt_hit_iff ξ hpos M k ω).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((lt_hit_iff ξ hpos M k ω).mpr h'))]

lemma Bm_bb (M k : ℕ) : Bm (Fk ξ k) (bb ξ M k) :=
  Bm_pred ξ (fun x => if x < (M : ℤ) then (1 : ℝ) else 0) 1
    (fun x => by split_ifs <;> simp) k

lemma Qfun_eq (hpos : ∀ s ∈ S, 0 < s.1) (M : ℕ) (ω : Ω) :
    Qfun μ ξ M ω = (walkX ξ (hit ξ M ω) ω : ℝ) - meanU μ * (hit ξ M ω : ℝ) := by
  unfold Qfun
  simp_rw [bb_eq ξ hpos]
  rw [sum_ind _ _ _ ((hit_le ξ hpos M ω).trans (Nat.le_add_right _ _))]
  unfold uc walkX
  rw [Finset.sum_sub_distrib]
  simp [mul_comm]

lemma XT_eq (hpos : ∀ s ∈ S, 0 < s.1) (M : ℕ) (ω : Ω) :
    (walkX ξ (hit ξ M ω) ω : ℝ)
      = ∑ k ∈ Finset.range (M + nM μ M), uu (ξ k ω) * bb ξ M k ω := by
  simp_rw [bb_eq ξ hpos]
  rw [sum_ind _ _ _ ((hit_le ξ hpos M ω).trans (Nat.le_add_right _ _))]
  unfold uu walkX
  simp

lemma sum_bb_sq (hpos : ∀ s ∈ S, 0 < s.1) (M N : ℕ) (hN : M ≤ N) (ω : Ω) :
    ∑ k ∈ Finset.range N, (bb ξ M k ω) ^ 2 = (hit ξ M ω : ℝ) := by
  simp_rw [bb_eq ξ hpos]
  have e : ∀ k, (if k < hit ξ M ω then (1 : ℝ) else 0) ^ 2
      = 1 * (if k < hit ξ M ω then (1 : ℝ) else 0) := by
    intro k
    split_ifs <;> simp
  simp_rw [e]
  rw [sum_ind _ _ _ ((hit_le ξ hpos M ω).trans hN)]
  simp

lemma Q_sq (hpos : ∀ s ∈ S, 0 < s.1) (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) (M : ℕ) :
    ∫ ω, (Qfun μ ξ M ω) ^ 2 ∂P ≤ varU μ * (M : ℝ) := by
  unfold Qfun varU
  rw [waldS μ ξ hξ hind hlaw (uc μ) (uc_mean μ ξ hξ hlaw) (fun k => bb ξ M k)
    (fun k => Bm_bb ξ M k)]
  have hv : 0 ≤ ∑ s : S, (μ s).toReal * uc μ s ^ 2 :=
    Finset.sum_nonneg (fun s _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  refine mul_le_mul_of_nonneg_left ?_ hv
  rw [← integral_finsetSum _ (fun k _ => ((Bm_bb ξ M k).sq.integrable (Fk_le ξ hξ k)))]
  calc ∫ ω, ∑ k ∈ Finset.range (M + nM μ M), (bb ξ M k ω) ^ 2 ∂P
      = ∫ ω, (hit ξ M ω : ℝ) ∂P := by
        congr 1
        funext ω
        exact sum_bb_sq ξ hpos M _ (Nat.le_add_right _ _) ω
    _ ≤ ∫ _, (M : ℝ) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ (fun ω => Nat.cast_nonneg _)) (integrable_const _)
          (ae_of_all _ (fun ω => by
            show (hit ξ M ω : ℝ) ≤ (M : ℝ)
            exact_mod_cast hit_le ξ hpos M ω))
    _ = (M : ℝ) := by simp

lemma Bm_D (hξ : ∀ n, Measurable (ξ n)) (M : ℕ) : Bm mΩ (Dfun μ ξ M) :=
  Bm.sum _ (fun k _ =>
    ((Bm_step ξ (ww μ) k).mono ((Gk_le_F ξ k).trans (Fk_le ξ hξ (k + 1)))).mul
      (((Bm_bb ξ M k).mono (Fk_le ξ hξ k)).sub (Bm.const _ _)))

lemma Bm_Q (hξ : ∀ n, Measurable (ξ n)) (M : ℕ) : Bm mΩ (Qfun μ ξ M) :=
  Bm.sum _ (fun k _ =>
    ((Bm_step ξ (uc μ) k).mono ((Gk_le_F ξ k).trans (Fk_le ξ hξ (k + 1)))).mul
      ((Bm_bb ξ M k).mono (Fk_le ξ hξ k)))

lemma D_sq (hpos : ∀ s ∈ S, 0 < s.1) (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) (C : ℤ) (hC0 : 0 ≤ C) (hC : ∀ s ∈ S, s.1 ≤ C)
    (M : ℕ) (hM : 1 ≤ M) :
    ∫ ω, (Dfun μ ξ M ω) ^ 2 ∂P
      ≤ sigma2 μ * ((2 + (C : ℝ) + varU μ) * Real.sqrt (M : ℝ)) := by
  have hs : 0 ≤ sigma2 μ :=
    Finset.sum_nonneg (fun s _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have hv : 0 ≤ varU μ :=
    Finset.sum_nonneg (fun s _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have hU := meanU_ge μ ξ hpos hξ hlaw
  have hU0 : 0 < meanU μ := lt_of_lt_of_le one_pos hU
  have hr1 : 1 ≤ Real.sqrt (M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  have hr0 : 0 < Real.sqrt (M : ℝ) := lt_of_lt_of_le one_pos hr1
  have hrm : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
  have hW := waldS μ ξ hξ hind hlaw (ww μ) (ww_mean μ ξ hpos hξ hlaw)
    (fun k ω => bb ξ M k ω - cc (nM μ M) k)
    (fun k => (Bm_bb ξ M k).sub (Bm.const _ _)) (M + nM μ M)
  have hWl : ∫ ω, (Dfun μ ξ M ω) ^ 2 ∂P = sigma2 μ *
      ∑ k ∈ Finset.range (M + nM μ M), ∫ ω, (bb ξ M k ω - cc (nM μ M) k) ^ 2 ∂P := hW
  rw [hWl]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [← integral_finsetSum _ (fun k _ =>
    (((Bm_bb ξ M k).sub (Bm.const _ (cc (nM μ M) k))).sq.integrable (Fk_le ξ hξ k)))]
  have hpt : ∀ ω, ∑ k ∈ Finset.range (M + nM μ M), (bb ξ M k ω - cc (nM μ M) k) ^ 2
      ≤ (1 + ((C : ℝ) + Real.sqrt (M : ℝ) / 2) / meanU μ)
        + (1 / (2 * meanU μ * Real.sqrt (M : ℝ))) * (Qfun μ ξ M ω) ^ 2 := by
    intro ω
    simp_rw [bb_eq ξ hpos]
    unfold cc
    rw [sum_ind_sq _ _ _ ((hit_le ξ hpos M ω).trans (Nat.le_add_right _ _))
      (Nat.le_add_left _ _), Qfun_eq μ ξ hpos]
    refine abs_bound _ _ _ (M : ℝ) C (meanU μ) _ hU hr0 hrm ?_ ?_ ?_ ?_
    · exact_mod_cast hit_spec ξ hpos M ω
    · exact_mod_cast hit_over ξ hpos C hC M ω
    · exact Nat.floor_le (mul_nonneg (inv_nonneg.mpr hU0.le) (Nat.cast_nonneg M))
    · exact Nat.lt_floor_add_one _
  have hQi : Integrable (fun ω => (Qfun μ ξ M ω) ^ 2) P := (Bm_Q μ ξ hξ M).sq.integrable le_rfl
  have hB : 0 ≤ 1 / (2 * meanU μ * Real.sqrt (M : ℝ)) := by positivity
  calc ∫ ω, ∑ k ∈ Finset.range (M + nM μ M), (bb ξ M k ω - cc (nM μ M) k) ^ 2 ∂P
      ≤ ∫ ω, ((1 + ((C : ℝ) + Real.sqrt (M : ℝ) / 2) / meanU μ)
          + (1 / (2 * meanU μ * Real.sqrt (M : ℝ))) * (Qfun μ ξ M ω) ^ 2) ∂P :=
        integral_mono_of_nonneg
          (ae_of_all _ (fun ω => Finset.sum_nonneg (fun k _ => sq_nonneg _)))
          ((integrable_const _).add (hQi.const_mul _)) (ae_of_all _ hpt)
    _ = (1 + ((C : ℝ) + Real.sqrt (M : ℝ) / 2) / meanU μ)
          + (1 / (2 * meanU μ * Real.sqrt (M : ℝ))) * ∫ ω, (Qfun μ ξ M ω) ^ 2 ∂P := by
        rw [integral_add (integrable_const _) (hQi.const_mul _), integral_const_mul]
        simp
    _ ≤ (1 + ((C : ℝ) + Real.sqrt (M : ℝ) / 2) / meanU μ)
          + (1 / (2 * meanU μ * Real.sqrt (M : ℝ))) * (varU μ * (M : ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (Q_sq μ ξ hpos hξ hind hlaw M) hB) _
    _ ≤ (2 + (C : ℝ) + varU μ) * Real.sqrt (M : ℝ) :=
        fin_bound _ _ _ _ _ hU hr1 hrm (by exact_mod_cast hC0) hv

lemma R_tendsto (hpos : ∀ s ∈ S, 0 < s.1) (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) (C : ℤ) (hC0 : 0 ≤ C) (hC : ∀ s ∈ S, s.1 ≤ C)
    (ρ : ℝ) : TendstoInMeasure P (Rfun μ ξ ρ) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K, K = sigma2 μ * (2 + (C : ℝ) + varU μ) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = |ρ| * (C : ℝ) := ⟨_, rfl⟩
  have hlim : Tendsto (fun M : ℕ => ENNReal.ofReal (4 * K / ε ^ 2 * (Real.sqrt (M : ℝ))⁻¹)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => (Real.sqrt (M : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 := h1.const_mul (4 * K / ε ^ 2)
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_zero] at h3
  have hev : ∀ᶠ M : ℕ in atTop, 1 ≤ M ∧ 2 * L / ε ≤ Real.sqrt (M : ℝ) :=
    (eventually_ge_atTop 1).and
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * L / ε))
  have hbound : ∀ᶠ M : ℕ in atTop,
      P {ω | ε ≤ ‖Rfun μ ξ ρ M ω - (0 : Ω → ℝ) ω‖}
        ≤ ENNReal.ofReal (4 * K / ε ^ 2 * (Real.sqrt (M : ℝ))⁻¹) := by
    filter_upwards [hev] with M hM
    obtain ⟨hM1, hM2⟩ := hM
    have hr1 : 1 ≤ Real.sqrt (M : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hM1)
    have hr0 : 0 < Real.sqrt (M : ℝ) := lt_of_lt_of_le one_pos hr1
    have hrm : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hsub : {ω | ε ≤ ‖Rfun μ ξ ρ M ω - (0 : Ω → ℝ) ω‖}
        ⊆ {ω | ε ^ 2 * (M : ℝ) / 4 ≤ (Dfun μ ξ M ω) ^ 2} := by
      intro ω hω
      have hω' : ε ≤ |(Real.sqrt (M : ℝ))⁻¹ *
          (Dfun μ ξ M ω + ρ * ((walkX ξ (hit ξ M ω) ω : ℝ) - (M : ℝ)))| := by
        have h := hω
        simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h
        exact h
      show ε ^ 2 * (M : ℝ) / 4 ≤ (Dfun μ ξ M ω) ^ 2
      have hx1 : (0 : ℝ) ≤ (walkX ξ (hit ξ M ω) ω : ℝ) - (M : ℝ) := by
        have h : ((M : ℤ) : ℝ) ≤ (walkX ξ (hit ξ M ω) ω : ℝ) := by
          exact_mod_cast hit_spec ξ hpos M ω
        simpa using h
      have hx2 : (walkX ξ (hit ξ M ω) ω : ℝ) - (M : ℝ) ≤ (C : ℝ) := by
        have h : (walkX ξ (hit ξ M ω) ω : ℝ) ≤ ((M : ℤ) : ℝ) + (C : ℝ) := by
          exact_mod_cast hit_over ξ hpos C hC M ω
        simp only [Int.cast_natCast] at h
        linarith
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr0)] at hω'
      have h1 : ε * Real.sqrt (M : ℝ)
          ≤ |Dfun μ ξ M ω + ρ * ((walkX ξ (hit ξ M ω) ω : ℝ) - (M : ℝ))| := by
        have h := mul_le_mul_of_nonneg_right hω' hr0.le
        rwa [mul_comm (Real.sqrt (M : ℝ))⁻¹, mul_assoc, inv_mul_cancel₀ hr0.ne', mul_one] at h
      have h2 : |Dfun μ ξ M ω + ρ * ((walkX ξ (hit ξ M ω) ω : ℝ) - (M : ℝ))|
          ≤ |Dfun μ ξ M ω| + L := by
        refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
        rw [abs_mul, abs_of_nonneg hx1, hL]
        exact mul_le_mul_of_nonneg_left hx2 (abs_nonneg _)
      have h3 : ε * Real.sqrt (M : ℝ) / 2 ≤ |Dfun μ ξ M ω| := by
        have h := (div_le_iff₀ hε).mp hM2
        linarith
      have h4 : (ε * Real.sqrt (M : ℝ) / 2) ^ 2 ≤ (Dfun μ ξ M ω) ^ 2 := by
        rw [← sq_abs (Dfun μ ξ M ω)]
        exact pow_le_pow_left₀ (by positivity) h3 2
      calc ε ^ 2 * (M : ℝ) / 4 = (ε * Real.sqrt (M : ℝ) / 2) ^ 2 := by
            rw [div_pow, mul_pow, hrm]
            norm_num
        _ ≤ _ := h4
    have hDi : Integrable (fun ω => (Dfun μ ξ M ω) ^ 2) P :=
      (Bm_D μ ξ hξ M).sq.integrable le_rfl
    have hch := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => (Dfun μ ξ M ω) ^ 2)
      (ae_of_all _ (fun ω => sq_nonneg _)) hDi (ε ^ 2 * (M : ℝ) / 4)
    have hD := D_sq μ ξ hpos hξ hind hlaw C hC0 hC M hM1
    have hpos' : 0 < ε ^ 2 * (M : ℝ) / 4 := by positivity
    have hreal : P.real {ω | ε ^ 2 * (M : ℝ) / 4 ≤ (Dfun μ ξ M ω) ^ 2}
        ≤ 4 * K / ε ^ 2 * (Real.sqrt (M : ℝ))⁻¹ := by
      have h1 : P.real {ω | ε ^ 2 * (M : ℝ) / 4 ≤ (Dfun μ ξ M ω) ^ 2}
          ≤ (sigma2 μ * ((2 + (C : ℝ) + varU μ) * Real.sqrt (M : ℝ))) / (ε ^ 2 * (M : ℝ) / 4) := by
        rw [le_div_iff₀ hpos', mul_comm]
        exact hch.trans hD
      refine h1.trans (le_of_eq ?_)
      have key : ∀ r m s c : ℝ, 0 < r → r ^ 2 = m →
          s * (c * r) / (ε ^ 2 * m / 4) = 4 * (s * c) / ε ^ 2 * r⁻¹ := by
        intro r m s c hr hm
        subst hm
        field_simp
      rw [hK]
      exact key _ _ _ _ hr0 hrm
    calc P {ω | ε ≤ ‖Rfun μ ξ ρ M ω - (0 : Ω → ℝ) ω‖}
        ≤ P {ω | ε ^ 2 * (M : ℝ) / 4 ≤ (Dfun μ ξ M ω) ^ 2} := measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω | ε ^ 2 * (M : ℝ) / 4 ≤ (Dfun μ ξ M ω) ^ 2}) :=
          (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (4 * K / ε ^ 2 * (Real.sqrt (M : ℝ))⁻¹) := ENNReal.ofReal_le_ofReal hreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le)) hbound

lemma decomp (hpos : ∀ s ∈ S, 0 < s.1) (M : ℕ) (ω : Ω) :
    ((walkY ξ (hit ξ M ω) ω : ℝ) - (M : ℝ) * (meanV μ / meanU μ)) / Real.sqrt (M : ℝ)
      = Afun μ ξ M ω + Rfun μ ξ (meanV μ / meanU μ) M ω := by
  have hD : Dfun μ ξ M ω = ∑ k ∈ Finset.range (hit ξ M ω), ww μ (ξ k ω)
      - ∑ k ∈ Finset.range (nM μ M), ww μ (ξ k ω) := by
    unfold Dfun cc
    simp_rw [mul_sub, Finset.sum_sub_distrib, bb_eq ξ hpos]
    rw [sum_ind _ _ _ ((hit_le ξ hpos M ω).trans (Nat.le_add_right _ _)),
      sum_ind _ _ _ (Nat.le_add_left _ _)]
  have hW : ∑ k ∈ Finset.range (hit ξ M ω), ww μ (ξ k ω)
      = (walkY ξ (hit ξ M ω) ω : ℝ) - (walkX ξ (hit ξ M ω) ω : ℝ) * (meanV μ / meanU μ) := by
    unfold ww walkY walkX
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    push_cast
    rfl
  unfold Afun Rfun
  rw [hD, hW, div_eq_inv_mul]
  ring

lemma meas_tot (hpos : ∀ s ∈ S, 0 < s.1) (hξ : ∀ n, Measurable (ξ n)) (ρ : ℝ) (M : ℕ) :
    Measurable (fun ω => Afun μ ξ M ω + Rfun μ ξ ρ M ω) := by
  have hstep : ∀ (φ : S → ℝ) (k : ℕ), Bm mΩ (fun ω => φ (ξ k ω)) := fun φ k =>
    (Bm_step ξ φ k).mono ((Gk_le_F ξ k).trans (Fk_le ξ hξ (k + 1)))
  have hb : ∀ k, Bm mΩ (bb ξ M k) := fun k => (Bm_bb ξ M k).mono (Fk_le ξ hξ k)
  have hA : Bm mΩ (Afun μ ξ M) :=
    (Bm.const _ _).mul (Bm.sum _ (fun k _ => hstep (ww μ) k))
  have hX : Bm mΩ (fun ω => (walkX ξ (hit ξ M ω) ω : ℝ)) := by
    have e : (fun ω => (walkX ξ (hit ξ M ω) ω : ℝ))
        = fun ω => ∑ k ∈ Finset.range (M + nM μ M), uu (ξ k ω) * bb ξ M k ω :=
      funext (XT_eq μ ξ hpos M)
    rw [e]
    exact Bm.sum _ (fun k _ => (hstep uu k).mul (hb k))
  have hR : Bm mΩ (Rfun μ ξ ρ M) :=
    (Bm.const _ _).mul ((Bm_D μ ξ hξ M).add ((Bm.const _ ρ).mul (hX.sub (Bm.const _ _))))
  exact (hA.add hR).1

/-- The centred steps as real random variables. -/
noncomputable def Wk (k : ℕ) (ω : Ω) : ℝ := ww μ (ξ k ω)

lemma A_tendsto (hpos : ∀ s ∈ S, 0 < s.1) (hξ : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hlaw : ∀ n, P.map (ξ n) = μ.toMeasure) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (Z : Ω' → ℝ)
    (hZ : HasLaw Z (gaussianReal 0 (sigma2 μ / meanU μ).toNNReal) P') :
    TendstoInDistribution (Afun μ ξ) atTop Z (fun _ => P) P' := by
  have hU := meanU_ge μ ξ hpos hξ hlaw
  have hU0 : 0 < meanU μ := lt_of_lt_of_le one_pos hU
  have hsU : 0 < Real.sqrt (meanU μ) := Real.sqrt_pos.mpr hU0
  have hs : 0 ≤ sigma2 μ :=
    Finset.sum_nonneg (fun s _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  have hWind : iIndepFun (Wk μ ξ) P := hind.comp (fun _ => ww μ) (fun _ => Measurable.of_discrete)
  have hWid : ∀ i, IdentDistrib (Wk μ ξ i) (Wk μ ξ 0) P P := fun i =>
    (IdentDistrib.mk (hξ i).aemeasurable (hξ 0).aemeasurable
      ((hlaw i).trans (hlaw 0).symm)).comp (u := ww μ) Measurable.of_discrete
  have hWm : Measurable (Wk μ ξ 0) := (Measurable.of_discrete (f := ww μ)).comp (hξ 0)
  have hWmem : MemLp (Wk μ ξ 0) 2 P :=
    MemLp.of_bound hWm.aestronglyMeasurable (∑ s : S, |ww μ s|) (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun s => |ww μ s|) (fun s _ => abs_nonneg _)
        (Finset.mem_univ (ξ 0 ω))))
  have hW0 : ∫ ω, Wk μ ξ 0 ω ∂P = 0 :=
    (E_eq ξ μ hξ hlaw (ww μ) 0).trans (ww_mean μ ξ hpos hξ hlaw)
  have hWvar : Var[Wk μ ξ 0; P] = sigma2 μ := by
    rw [variance_of_integral_eq_zero hWm.aemeasurable hW0]
    exact E_eq ξ μ hξ hlaw (fun s => ww μ s ^ 2) 0
  have hY : HasLaw (fun ω' => Real.sqrt (meanU μ) * Z ω')
      (gaussianReal 0 Var[Wk μ ξ 0; P].toNNReal) P' := by
    refine ⟨hZ.aemeasurable.const_mul _, ?_⟩
    have h := AEMeasurable.map_map_of_aemeasurable (μ := P')
      (g := fun x : ℝ => Real.sqrt (meanU μ) * x) (f := Z) (by fun_prop) hZ.aemeasurable
    have e : (fun ω' => Real.sqrt (meanU μ) * Z ω')
        = (fun x : ℝ => Real.sqrt (meanU μ) * x) ∘ Z := rfl
    rw [e, ← h, hZ.map_eq, gaussianReal_map_const_mul, mul_zero, hWvar]
    congr 1
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (div_nonneg hs hU0.le), Real.coe_toNNReal _ hs,
      Real.sq_sqrt hU0.le]
    field_simp
  have h0 := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hWmem hWind hWid
  have hn : Tendsto (nM μ) atTop atTop :=
    tendsto_nat_floor_atTop.comp
      (Tendsto.const_mul_atTop (inv_pos.mpr hU0) tendsto_natCast_atTop_atTop)
  have h1 : TendstoInDistribution
      (fun (M : ℕ) ω => (Real.sqrt ((nM μ M : ℕ) : ℝ))⁻¹ *
        (∑ k ∈ Finset.range (nM μ M), Wk μ ξ k ω - ((nM μ M : ℕ) : ℝ) * ∫ x, Wk μ ξ 0 x ∂P))
      atTop (fun ω' => Real.sqrt (meanU μ) * Z ω') (fun _ => P) P' :=
    ⟨fun M => h0.forall_aemeasurable (nM μ M), h0.aemeasurable_limit, h0.tendsto.comp hn⟩
  have hc : Tendsto (fun M : ℕ => Real.sqrt (((nM μ M : ℕ) : ℝ) / (M : ℝ))) atTop
      (𝓝 (Real.sqrt (meanU μ))⁻¹) := by
    have h := (Real.continuous_sqrt.tendsto _).comp
      ((tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr hU0.le)).comp
        tendsto_natCast_atTop_atTop)
    rw [Real.sqrt_inv] at h
    exact h
  have hcm : TendstoInMeasure P
      (fun (M : ℕ) (_ : Ω) => Real.sqrt (((nM μ M : ℕ) : ℝ) / (M : ℝ))) atTop
      (fun _ => (Real.sqrt (meanU μ))⁻¹) :=
    tendstoInMeasure_of_tendsto_ae (fun M => aestronglyMeasurable_const)
      (ae_of_all _ (fun _ => hc))
  have h2 : TendstoInDistribution
      (fun (M : ℕ) ω => Real.sqrt (((nM μ M : ℕ) : ℝ) / (M : ℝ)) *
        ((Real.sqrt ((nM μ M : ℕ) : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (nM μ M), Wk μ ξ k ω - ((nM μ M : ℕ) : ℝ) * ∫ x, Wk μ ξ 0 x ∂P)))
      atTop (fun ω' => (Real.sqrt (meanU μ))⁻¹ * (Real.sqrt (meanU μ) * Z ω'))
      (fun _ => P) P' :=
    h1.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : ℝ × ℝ => p.2 * p.1)
      (by fun_prop) hcm (fun M => aemeasurable_const)
  have eZ : (fun ω' => (Real.sqrt (meanU μ))⁻¹ * (Real.sqrt (meanU μ) * Z ω')) = Z := by
    funext ω'
    rw [← mul_assoc, inv_mul_cancel₀ hsU.ne', one_mul]
  have eA : (fun (M : ℕ) (ω : Ω) => Real.sqrt (((nM μ M : ℕ) : ℝ) / (M : ℝ)) *
        ((Real.sqrt ((nM μ M : ℕ) : ℝ))⁻¹ *
          (∑ k ∈ Finset.range (nM μ M), Wk μ ξ k ω - ((nM μ M : ℕ) : ℝ) * ∫ x, Wk μ ξ 0 x ∂P)))
      = Afun μ ξ := by
    funext M ω
    unfold Afun
    rw [hW0, mul_zero, sub_zero]
    rcases Nat.eq_zero_or_pos (nM μ M) with h | h
    · simp [h]
    · have hn0 : (0 : ℝ) < Real.sqrt ((nM μ M : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h)
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_eq_mul_inv]
      calc Real.sqrt ((nM μ M : ℕ) : ℝ) * (Real.sqrt (M : ℝ))⁻¹ *
            ((Real.sqrt ((nM μ M : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (nM μ M), Wk μ ξ k ω)
          = (Real.sqrt ((nM μ M : ℕ) : ℝ) * (Real.sqrt ((nM μ M : ℕ) : ℝ))⁻¹) *
            ((Real.sqrt (M : ℝ))⁻¹ * ∑ k ∈ Finset.range (nM μ M), Wk μ ξ k ω) := by ring
        _ = (Real.sqrt (M : ℝ))⁻¹ * ∑ k ∈ Finset.range (nM μ M), ww μ (ξ k ω) := by
            rw [mul_inv_cancel₀ hn0.ne', one_mul]
            rfl
  rw [eZ, eA] at h2
  exact h2

end mainsec

end OMA_H_rw

open OMA_H_rw MeasureTheory ProbabilityTheory Filter OMA.S_mo_100903_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_100903_c2.main := by
  intro S μ hpos Ω mΩ P hP ξ hξ hind hlaw Ω' mΩ' P' hP' Z hZ
  have hC : ∀ s ∈ S, s.1 ≤ ∑ t ∈ S, t.1 := fun s hs =>
    Finset.single_le_sum (f := fun t : ℤ × ℤ => t.1) (fun t ht => (hpos t ht).le) hs
  have hC0 : (0 : ℤ) ≤ ∑ t ∈ S, t.1 := Finset.sum_nonneg (fun t ht => (hpos t ht).le)
  have hA := A_tendsto μ ξ hpos hξ hind hlaw Z hZ
  have hR := R_tendsto μ ξ hpos hξ hind hlaw _ hC0 hC (meanV μ / meanU μ)
  have hdec : (fun (M : ℕ) (ω : Ω) =>
      ((walkY ξ (hit ξ M ω) ω : ℝ) - (M : ℝ) * (meanV μ / meanU μ)) / Real.sqrt (M : ℝ))
      = fun M ω => Afun μ ξ M ω + Rfun μ ξ (meanV μ / meanU μ) M ω := by
    funext M ω
    exact decomp μ ξ hpos M ω
  rw [hdec]
  refine tendstoInDistribution_of_tendstoInMeasure_sub (X := Afun μ ξ) _ Z hA ?_
    (fun M => (meas_tot μ ξ hpos hξ _ M).aemeasurable)
  have e : ((fun M ω => Afun μ ξ M ω + Rfun μ ξ (meanV μ / meanU μ) M ω) - Afun μ ξ)
      = Rfun μ ξ (meanV μ / meanU μ) := by
    funext M ω
    simp
  rw [e]
  exact hR
