import OMAStatements.S_mo_379289_c2
import Mathlib

/-! On the trace vector, `T U_h Ω = R_{h⁻¹} T Ω` for `T` in the bicommutant, where `R` is right translation in the
group variable. So centrality is `U_{h n} ξ - R_{(h n)⁻¹} ξ → 0` on `L²(G × X)`, checked on indicators of boxes. -/

namespace McDuffPf

open MeasureTheory Filter Topology OMA.S_mo_379289_c2
open scoped ENNReal symmDiff Pointwise

variable {G X : Type} [Group G] [Countable G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X]
  [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]

lemma mpU (g : G) : MeasurePreserving (fun p : G × X => (g⁻¹ * p.1, g⁻¹ • p.2))
    ((Measure.count : Measure G).prod μ) ((Measure.count : Measure G).prod μ) :=
  (measurePreserving_mul_left Measure.count g⁻¹).prod (measurePreserving_smul g⁻¹ μ)

omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] in
lemma mpR (k : G) : MeasurePreserving (fun p : G × X => (p.1 * k, p.2))
    ((Measure.count : Measure G).prod μ) ((Measure.count : Measure G).prod μ) :=
  (measurePreserving_mul_right Measure.count k).prod (MeasurePreserving.id μ)

/-- Right translation in the group variable. -/
noncomputable def R (k : G) : Hil G X μ →L[ℂ] Hil G X μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ (mpR μ k)).toContinuousLinearMap

lemma U_apply (g : G) (ξ : Hil G X μ) : U μ g ξ = Lp.compMeasurePreserving _ (mpU μ g) ξ := rfl
omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] in
lemma R_apply (g : G) (ξ : Hil G X μ) : R μ g ξ = Lp.compMeasurePreserving _ (mpR μ g) ξ := rfl

lemma U_norm (g : G) (ξ : Hil G X μ) : ‖U μ g ξ‖ = ‖ξ‖ := Lp.norm_compMeasurePreserving _ _
omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] in
lemma R_norm (g : G) (ξ : Hil G X μ) : ‖R μ g ξ‖ = ‖ξ‖ := Lp.norm_compMeasurePreserving _ _

lemma UR (g k : G) (ξ : Hil G X μ) : U μ g (R μ k ξ) = R μ k (U μ g ξ) := by
  rw [U_apply, R_apply, R_apply, U_apply, ← Lp.compMeasurePreserving_comp_apply,
    ← Lp.compMeasurePreserving_comp_apply]
  congr 1
  have : (fun p : G × X => (p.1 * k, p.2)) ∘ (fun p : G × X => (g⁻¹ * p.1, g⁻¹ • p.2)) =
      (fun p : G × X => (g⁻¹ * p.1, g⁻¹ • p.2)) ∘ (fun p : G × X => (p.1 * k, p.2)) := by
    funext p; simp [mul_assoc]
  congr 1

lemma R_cent (k : G) : R μ k ∈ Set.centralizer (Set.range (U μ) ∪ multipliers G X μ) := by
  rintro T (⟨g, rfl⟩ | ⟨a, -, -, ha⟩)
  · ext1 ξ; exact UR μ g k ξ
  · ext1 ξ
    change T (R μ k ξ) = R μ k (T ξ)
    apply Lp.ext
    have h1 := ha (R μ k ξ)
    have h2 := Lp.coeFn_compMeasurePreserving (T ξ) (mpR μ k)
    have h3 := Lp.coeFn_compMeasurePreserving ξ (mpR μ k)
    have h4 := (mpR μ k).quasiMeasurePreserving.ae_eq_comp (ha ξ)
    rw [← R_apply] at h2 h3
    filter_upwards [h1, h2, h3, h4] with p e1 e2 e3 e4
    rw [e1, e2, e3, e4]; rfl

/-- The box `{g} × A`. -/
noncomputable def box (g : G) (A : Set X) (hA : MeasurableSet A) (c : ℂ) : Hil G X μ :=
  indicatorConstLp 2 ((MeasurableSet.of_discrete (s := ({g} : Set G))).prod hA)
    (by simp [Measure.prod_prod]) c

omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] in
lemma ind_congr {S S' : Set (G × X)} (h : S = S') (hS : MeasurableSet S)
    (hS' : MeasurableSet S') (h1 : ((Measure.count : Measure G).prod μ) S ≠ ∞)
    (h2 : ((Measure.count : Measure G).prod μ) S' ≠ ∞) (c : ℂ) :
    (indicatorConstLp 2 hS h1 c : Hil G X μ) = indicatorConstLp 2 hS' h2 c := by
  subst h; rfl

lemma U_box (h g : G) (A : Set X) (hA : MeasurableSet A) (c : ℂ) :
    U μ h (box μ g A hA c) = box μ (h * g) (h • A) (hA.const_smul h) c := by
  rw [U_apply, box, Lp.indicatorConstLp_compMeasurePreserving]
  apply ind_congr
  ext ⟨s, x⟩
  simp [Set.mem_smul_set_iff_inv_smul_mem, inv_mul_eq_iff_eq_mul]

omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] in
lemma R_box (h g : G) (A : Set X) (hA : MeasurableSet A) (c : ℂ) :
    R μ h⁻¹ (box μ g A hA c) = box μ (g * h) A hA c := by
  rw [R_apply, box, Lp.indicatorConstLp_compMeasurePreserving]
  apply ind_congr
  ext ⟨s, x⟩
  simp [mul_inv_eq_iff_eq_mul]

omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] in
lemma box_dist (g : G) (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) (c : ℂ) :
    ‖box μ g A hA c - box μ g B hB c‖ = ‖c‖ * (μ (A ∆ B)).toReal ^ (1 / 2 : ℝ) := by
  rw [← dist_eq_norm, box, box, dist_indicatorConstLp_eq_norm,
    norm_indicatorConstLp (by simp) (by simp), measureReal_def]
  have : (({g} : Set G) ×ˢ A) ∆ ({g} ×ˢ B) = {g} ×ˢ (A ∆ B) := by
    ext ⟨s, x⟩; simp [Set.mem_symmDiff]; tauto
  rw [this, Measure.prod_prod]
  simp

omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] in
lemma box_dist_ne {g g' : G} (hg : g ≠ g') :
    ‖box μ g Set.univ .univ 1 - box μ g' Set.univ .univ 1‖ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← dist_eq_norm, box, box, dist_indicatorConstLp_eq_norm,
    norm_indicatorConstLp (by simp) (by simp), measureReal_def]
  have : (({g} : Set G) ×ˢ (Set.univ : Set X)) ∆ ({g'} ×ˢ Set.univ) = {g, g'} ×ˢ Set.univ := by
    ext ⟨s, x⟩
    simp only [Set.mem_symmDiff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      Set.mem_insert_iff]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, hg⟩
      · exact Or.inr ⟨rfl, hg.symm⟩
  rw [this, Measure.prod_prod, Measure.count_apply .of_discrete, Set.encard_pair hg]
  simp

omit [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] in
lemma Ω_eq : Ω G X μ = box μ 1 Set.univ .univ 1 := rfl

lemma U_Ω (h : G) : U μ h (Ω G X μ) = box μ h Set.univ .univ 1 := by
  rw [Ω_eq, U_box]
  apply ind_congr
  simp

lemma R_Ω (h : G) : R μ h⁻¹ (Ω G X μ) = box μ h Set.univ .univ 1 := by
  rw [Ω_eq, R_box]
  apply ind_congr
  simp

lemma comm_eq {T : Hil G X μ →L[ℂ] Hil G X μ} (hT : T ∈ crossed G X μ) (h : G) :
    (U μ h * T - T * U μ h) (Ω G X μ) = U μ h (T (Ω G X μ)) - R μ h⁻¹ (T (Ω G X μ)) := by
  have e : R μ h⁻¹ * T = T * R μ h⁻¹ := hT _ (R_cent μ h⁻¹)
  have e' := congrArg (fun F => F (Ω G X μ)) e
  change R μ h⁻¹ (T (Ω G X μ)) = T (R μ h⁻¹ (Ω G X μ)) at e'
  change U μ h (T (Ω G X μ)) - T (U μ h (Ω G X μ)) = _
  rw [e', U_Ω, R_Ω]

lemma comm_UU [DecidableEq G] (h k : G) : ‖(U μ h * U μ k - U μ k * U μ h) (Ω G X μ)‖ =
    if h * k = k * h then 0 else (2 : ℝ) ^ (1 / 2 : ℝ) := by
  have e : (U μ h * U μ k - U μ k * U μ h) (Ω G X μ) =
      box μ (h * k) Set.univ .univ 1 - box μ (k * h) Set.univ .univ 1 := by
    change U μ h (U μ k (Ω G X μ)) - U μ k (U μ h (Ω G X μ)) = _
    rw [U_Ω, U_Ω, U_box, U_box]
    congr 1 <;> (apply ind_congr; simp)
  rw [e]
  split_ifs with hk
  · simp [hk]
  · exact box_dist_ne μ hk

lemma tendsto_ite {P : ℕ → Prop} [DecidablePred P] :
    Tendsto (fun n => if P n then (0 : ℝ) else (2 : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) ↔
      ∀ᶠ n in atTop, P n := by
  have h2 : (0 : ℝ) < 2 ^ (1 / 2 : ℝ) := by positivity
  constructor
  · intro h
    filter_upwards [h.eventually (gt_mem_nhds h2)] with n hn
    by_contra hP
    simp [hP] at hn
  · intro h
    exact tendsto_const_nhds.congr' (h.mono fun n hn => by simp [hn])

lemma U_mem (g : G) : U μ g ∈ crossed G X μ :=
  Set.subset_centralizer_centralizer (Or.inl ⟨g, rfl⟩)

/-- Multiplication by the indicator function of `A`. -/
lemma exists_proj (A : Set X) (hA : MeasurableSet A) :
    ∃ T ∈ crossed G X μ, T (Ω G X μ) = box μ 1 A hA 1 := by
  let a : X → ℂ := A.indicator fun _ => 1
  have hm : Measurable a := measurable_const.indicator hA
  have hb : ∀ x, ‖a x‖ ≤ 1 := fun x => by
    by_cases h : x ∈ A <;> simp [a, h]
  have hL : MemLp (fun p : G × X => a p.2) ∞ ((Measure.count : Measure G).prod μ) :=
    memLp_top_of_bound (hm.comp measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun p => hb _)
  let T : Hil G X μ →L[ℂ] Hil G X μ :=
    (ContinuousLinearMap.mul ℂ ℂ).holderL ((Measure.count : Measure G).prod μ) ∞ 2 2 (hL.toLp _)
  have hT : ∀ ξ : Hil G X μ, T ξ =ᵐ[(Measure.count : Measure G).prod μ] fun p => a p.2 * ξ p := by
    intro ξ
    have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hL.toLp _) ξ
    filter_upwards [h1, hL.coeFn_toLp] with p e1 e2
    change (ContinuousLinearMap.holder 2 (ContinuousLinearMap.mul ℂ ℂ) (hL.toLp _) ξ) p = _
    rw [e1, e2]; rfl
  refine ⟨T, Set.subset_centralizer_centralizer (Or.inr ⟨a, hm, ⟨1, hb⟩, hT⟩), ?_⟩
  apply Lp.ext
  rw [Ω_eq]
  have h2 := hT (box μ 1 Set.univ .univ 1)
  have h3 : (box μ (1 : G) (Set.univ : Set X) .univ 1 : G × X → ℂ) =ᵐ[_] _ :=
    indicatorConstLp_coeFn
  have h4 : (box μ (1 : G) A hA 1 : G × X → ℂ) =ᵐ[_] _ := indicatorConstLp_coeFn
  filter_upwards [h2, h3, h4] with p e2 e3 e4
  rw [e2, e3, e4]
  by_cases h : p.1 = 1 <;> by_cases h' : p.2 ∈ A <;> simp [a, h, h', Set.indicator]

/-- The vectors on which `U_{h n} - R_{(h n)⁻¹}` tends to zero. -/
def Good (h : ℕ → G) (ξ : Hil G X μ) : Prop :=
  Tendsto (fun n => U μ (h n) ξ - R μ (h n)⁻¹ ξ) atTop (𝓝 0)

lemma good_add {h : ℕ → G} {ξ η : Hil G X μ} (h1 : Good μ h ξ) (h2 : Good μ h η) :
    Good μ h (ξ + η) := by
  have := Tendsto.add h1 h2
  rw [add_zero] at this
  refine this.congr fun n => ?_
  rw [map_add, map_add]; abel

lemma good_closed (h : ℕ → G) : IsClosed {ξ : Hil G X μ | Good μ h ξ} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u ξ hu hl
  change Tendsto _ _ _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.1 hl (ε / 4) (by linarith))
  have hm := hm m le_rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hu m) (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [dist_zero_right] at h1 ⊢
  rw [dist_eq_norm] at hm
  have e : U μ (h n) ξ - R μ (h n)⁻¹ ξ = (U μ (h n) (u m) - R μ (h n)⁻¹ (u m))
      - U μ (h n) (u m - ξ) + R μ (h n)⁻¹ (u m - ξ) := by
    rw [map_sub, map_sub]; abel
  rw [e]
  have h2 := U_norm μ (h n) (u m - ξ)
  have h3 := R_norm μ (h n)⁻¹ (u m - ξ)
  have h4 := norm_add_le ((U μ (h n) (u m) - R μ (h n)⁻¹ (u m))
      - U μ (h n) (u m - ξ)) (R μ (h n)⁻¹ (u m - ξ))
  have h5 := norm_sub_le (U μ (h n) (u m) - R μ (h n)⁻¹ (u m)) (U μ (h n) (u m - ξ))
  linarith

lemma good_box {h : ℕ → G} (h1 : ∀ g, ∀ᶠ n in atTop, h n * g = g * h n)
    (h2 : ∀ A : Set X, MeasurableSet A → Tendsto (fun n => μ ((h n • A) ∆ A)) atTop (𝓝 0))
    (g : G) (A : Set X) (hA : MeasurableSet A) (c : ℂ) : Good μ h (box μ g A hA c) := by
  rw [Good, tendsto_zero_iff_norm_tendsto_zero]
  have l1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h2 A hA)).rpow_const
    (p := (1 / 2 : ℝ)) (Or.inr (by norm_num)) |>.const_mul ‖c‖
  have l2 : ‖c‖ * (0 : ℝ≥0∞).toReal ^ (1 / 2 : ℝ) = 0 := by simp
  rw [l2] at l1
  refine l1.congr' ((h1 g).mono fun n hn => ?_)
  change _ = ‖U μ (h n) (box μ g A hA c) - R μ (h n)⁻¹ (box μ g A hA c)‖
  rw [U_box, R_box, hn, box_dist]
  rfl

lemma good_all {h : ℕ → G} (h1 : ∀ g, ∀ᶠ n in atTop, h n * g = g * h n)
    (h2 : ∀ A : Set X, MeasurableSet A → Tendsto (fun n => μ ((h n • A) ∆ A)) atTop (𝓝 0))
    (ξ : Hil G X μ) : Good μ h ξ := by
  classical
  refine Lp.induction (by simp) (Good μ h) ?_ (fun f g hf hg _ => good_add μ) (good_closed μ h) ξ
  intro c S hS hνS
  rw [Lp.simpleFunc.coe_indicatorConst]
  let t : Finset G → Set (G × X) := fun F => S ∩ ((F : Set G) ×ˢ Set.univ)
  have ht : ∀ F, MeasurableSet (t F) := fun F =>
    hS.inter (MeasurableSet.of_discrete.prod MeasurableSet.univ)
  have hνt : ∀ F, ((Measure.count : Measure G).prod μ) (t F) ≠ ∞ := fun F =>
    ((measure_mono Set.inter_subset_left).trans_lt hνS).ne
  have hfin : ∀ F, Good μ h (indicatorConstLp 2 (ht F) (hνt F) c) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have : (indicatorConstLp 2 (ht ∅) (hνt ∅) c : Hil G X μ) = 0 := by
        rw [ind_congr μ (S' := ∅) (by simp [t]) _ .empty _ (by simp), indicatorConstLp_empty]
      rw [this]
      simp [Good]
    | insert g F hg ih =>
      have hA : MeasurableSet {x | (g, x) ∈ S} := measurable_prodMk_left hS
      have hd : Disjoint (({g} : Set G) ×ˢ {x | (g, x) ∈ S}) (t F) := by
        rw [Set.disjoint_left]
        rintro ⟨s, x⟩ ⟨h1, -⟩ ⟨-, h2, -⟩
        obtain rfl : s = g := h1
        exact hg h2
      have hgA : MeasurableSet (({g} : Set G) ×ˢ {x | (g, x) ∈ S}) :=
        MeasurableSet.of_discrete.prod hA
      have hfA : ((Measure.count : Measure G).prod μ) (({g} : Set G) ×ˢ {x | (g, x) ∈ S}) ≠ ∞ := by
        simp [Measure.prod_prod]
      have e : (indicatorConstLp 2 (ht (insert g F)) (hνt (insert g F)) c : Hil G X μ) =
          box μ g _ hA c + indicatorConstLp 2 (ht F) (hνt F) c := by
        rw [box, ← indicatorConstLp_disjoint_union hgA (ht F) hfA (hνt F) hd]
        apply ind_congr
        ext ⟨s, x⟩
        simp only [t, Set.mem_inter_iff, Set.mem_prod, Finset.coe_insert, Set.mem_insert_iff,
          Set.mem_univ, and_true, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hs, rfl | h⟩
          · exact Or.inl ⟨rfl, hs⟩
          · exact Or.inr ⟨hs, h⟩
        · rintro (⟨rfl, hs⟩ | ⟨hs, h⟩)
          · exact ⟨hs, Or.inl rfl⟩
          · exact ⟨hs, Or.inr h⟩
      rw [e]
      exact good_add μ (good_box μ h1 h2 g _ hA c) ih
  have hlim : Tendsto (fun F => ((Measure.count : Measure G).prod μ) (t F ∆ S)) atTop (𝓝 0) := by
    have hanti : Antitone fun F : Finset G => S \ t F := by
      intro F F' hF
      apply Set.sdiff_subset_sdiff_right
      apply Set.inter_subset_inter_right
      exact Set.prod_mono (by exact_mod_cast hF) subset_rfl
    have h3 := tendsto_measure_iInter_atTop (μ := (Measure.count : Measure G).prod μ)
      (s := fun F : Finset G => S \ t F) (fun F => (hS.diff (ht F)).nullMeasurableSet) hanti
      ⟨∅, ((measure_mono Set.sdiff_subset).trans_lt hνS).ne⟩
    have h4 : ⋂ F : Finset G, S \ t F = ∅ := by
      ext ⟨s, x⟩
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨{s}, fun h => h.2 ⟨h.1, by simp⟩⟩
    rw [h4, measure_empty] at h3
    refine h3.congr fun F => ?_
    have : t F ∆ S = S \ t F := by
      ext p
      simp only [t, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [this]; rfl
  exact (good_closed μ h).mem_of_tendsto
    (tendsto_indicatorConstLp_set (hs := hS) (hμs := hνS.ne) (ht := ht) (hμt := hνt)
      (by simp) hlim) (Eventually.of_forall hfin)

lemma central_iff (h : ℕ → G) : Central X μ h ↔ (∀ g, ∀ᶠ n in atTop, h n * g = g * h n) ∧
      ∀ A : Set X, MeasurableSet A → Tendsto (fun n => μ ((h n • A) ∆ A)) atTop (𝓝 0) := by
  classical
  constructor
  · intro hc
    refine ⟨fun g => ?_, fun A hA => ?_⟩
    · have := hc _ (U_mem μ g)
      simp only [comm_UU] at this
      exact tendsto_ite.1 this
    · obtain ⟨T, hT, hTΩ⟩ := exists_proj (G := G) μ A hA
      have h1 := hc T hT
      have h2 : ∀ n, ‖(U μ (h n) * T - T * U μ (h n)) (Ω G X μ)‖ =
          (μ ((h n • A) ∆ A)).toReal ^ (1 / 2 : ℝ) := by
        intro n
        rw [comm_eq μ hT, hTΩ, U_box, R_box, mul_one, one_mul, box_dist]
        simp
      simp only [h2] at h1
      have h3 := h1.rpow_const (p := (2 : ℝ)) (Or.inr (by norm_num))
      have h4 : Tendsto (fun n => (μ ((h n • A) ∆ A)).toReal) atTop (𝓝 0) := by
        rw [Real.zero_rpow (by norm_num)] at h3
        refine h3.congr fun n => ?_
        rw [← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
      have h5 := (ENNReal.tendsto_toReal_iff (fun n => measure_ne_top μ _) ENNReal.zero_ne_top).1
        (by simpa using h4)
      exact h5
  · rintro ⟨h1, h2⟩ T hT
    simp only [comm_eq μ hT]
    exact tendsto_zero_iff_norm_tendsto_zero.1 (good_all μ h1 h2 _)

lemma central_unit (h : ℕ → G) : Central Unit (Measure.dirac ()) h ↔
    ∀ g, ∀ᶠ n in atTop, h n * g = g * h n := by
  rw [central_iff]
  refine and_iff_left fun A _ => ?_
  have : ∀ g : G, (g • A) ∆ A = ∅ := by
    intro g
    have : g • A = A := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem]
    rw [this, symmDiff_self]; rfl
  simp [this]

lemma witness_iff (h k : ℕ → G) : Witness X μ h k ↔ Witness Unit (Measure.dirac ()) h k ∧
      (∀ A : Set X, MeasurableSet A → Tendsto (fun n => μ ((h n • A) ∆ A)) atTop (𝓝 0)) ∧
      ∀ A : Set X, MeasurableSet A → Tendsto (fun n => μ ((k n • A) ∆ A)) atTop (𝓝 0) := by
  classical
  simp only [Witness, central_unit, comm_UU]
  rw [central_iff, central_iff]
  tauto

end McDuffPf

theorem OMA.solution : type_of% @OMA.S_mo_379289_c2.main := by
  intro G X _ _ _ _ _ μ _ _ _ _
  exact ⟨McDuffPf.central_iff μ, McDuffPf.central_unit, McDuffPf.witness_iff μ⟩
