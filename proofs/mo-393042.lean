import OMAStatements.S_mo_393042
import Mathlib

open MeasureTheory Set TopologicalSpace Filter in
open scoped ENNReal in
theorem OMA.W250.aux2.{u} :
    ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (x₀ : X) (μ : Measure X) [IsProbabilityMeasure μ],
      ((∫⁻ x, edist x x₀ ∂μ) < ∞) →
      ((∀ ε : ℝ≥0∞, 0 < ε → ∃ (F : Finset X) (π : Measure (X × X)),
        π.map Prod.fst = μ ∧ (∀ᵐ p ∂π, p.2 ∈ F) ∧
          (∫⁻ p, edist p.1 p.2 ∂π) < ε) ↔
      ∃ S : Set X, IsClosed S ∧ IsSeparable S ∧ (∀ᵐ x ∂μ, x ∈ S)) := by
  intro X _ _ _ x₀ μ _ hmom
  constructor
  · intro h
    choose F π hπ1 hπ2 hπ3 using fun n : ℕ =>
      h ((n : ℝ≥0∞)⁻¹) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
    refine ⟨closure (⋃ n, (F n : Set X)), isClosed_closure, ?_, ?_⟩
    · exact (Set.Countable.isSeparable
        (Set.countable_iUnion fun n => (F n).finite_toSet.countable)).closure
    · let g : X → ℝ≥0∞ := fun x => Metric.infEDist x (⋃ n, (F n : Set X))
      have hg : Measurable g := Metric.continuous_infEDist.measurable
      have hbound : ∀ n : ℕ, ∫⁻ x, g x ∂μ ≤ (n : ℝ≥0∞)⁻¹ := by
        intro n
        rw [← hπ1 n, lintegral_map hg measurable_fst]
        refine le_trans (lintegral_mono_ae ?_) (hπ3 n).le
        filter_upwards [hπ2 n] with p hp
        exact Metric.infEDist_le_edist_of_mem (Set.mem_iUnion.2 ⟨n, hp⟩)
      have h0 : ∫⁻ x, g x ∂μ = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
        exact absurd (hbound n) (not_le.2 hn)
      rw [lintegral_eq_zero_iff hg] at h0
      filter_upwards [h0] with x hx
      exact Metric.mem_closure_iff_infEDist_zero.2 (by simpa only [g, Pi.zero_apply] using hx)
  · rintro ⟨S, -, hSsep, hSae⟩ ε hε
    obtain ⟨t, -, htc, hSt⟩ := hSsep.exists_countable_dense_subset
    have hSne : S.Nonempty := by
      by_contra hS
      rw [Set.not_nonempty_iff_eq_empty] at hS
      subst hS
      have : μ Set.univ = 0 := by simpa [ae_iff] using hSae
      simp at this
    obtain ⟨d, rfl⟩ : ∃ d : ℕ → X, t = range d := htc.exists_eq_range (by
      obtain ⟨x, hx⟩ := hSne
      by_contra ht
      rw [Set.not_nonempty_iff_eq_empty] at ht
      have := hSt hx
      rw [ht, closure_empty] at this
      exact this)
    set ε' := min ε 1 with hε'def
    have hε' : 0 < ε' := lt_min hε one_pos
    have hε'top : ε' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    set δ := ε' / 3 with hδdef
    have hδ : 0 < δ := ENNReal.div_pos hε'.ne' (by norm_num)
    have hδtop : δ ≠ ⊤ := ENNReal.div_ne_top hε'top (by norm_num)
    have hmeas_edist : ∀ c : X, Measurable fun x : X => edist x c :=
      fun c => (continuous_id.edist continuous_const).measurable
    let B : ℕ → Set X := fun N => ⋂ i ∈ Finset.range (N + 1), {x | δ ≤ edist x (d i)}
    have hBm : ∀ N, MeasurableSet (B N) := fun N =>
      Finset.measurableSet_biInter _ fun i _ => measurableSet_le measurable_const (hmeas_edist _)
    have hBanti : Antitone B := by
      intro N M hNM x hx
      simp only [B, Set.mem_iInter, Finset.mem_range] at hx ⊢
      intro i hi
      exact hx i (by omega)
    let ν := μ.withDensity (fun x => edist x x₀)
    have hfin : ν (B 0) ≠ ∞ := by
      refine ne_top_of_le_ne_top hmom.ne ?_
      rw [withDensity_apply _ (hBm 0)]
      exact setLIntegral_le_lintegral _ _
    have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun N => (hBm N).nullMeasurableSet)
      hBanti ⟨0, hfin⟩
    have hI : ν (⋂ N, B N) = 0 := by
      apply withDensity_absolutelyContinuous
      apply measure_mono_null _ (ae_iff.1 hSae)
      intro x hx hxS
      obtain ⟨y, ⟨i, rfl⟩, hy⟩ := EMetric.mem_closure_iff.1 (hSt hxS) δ hδ
      have := Set.mem_iInter.1 hx i
      simp only [B, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at this
      exact absurd (this i (by omega)) (not_le.2 hy)
    rw [hI] at hlim
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
    classical
    let p : X → ℕ → Prop := fun x i => N < i ∨ edist x (d i) < δ
    have hp : ∀ x, ∃ i, p x i := fun x => ⟨N + 1, Or.inl (by omega)⟩
    let idx : X → ℕ := fun x => Nat.find (hp x)
    have hidx : Measurable idx := by
      refine measurable_find hp (fun k => ?_)
      by_cases hk : N < k
      · simp [p, hk]
      · simp only [p, hk, false_or]
        exact measurableSet_lt (hmeas_edist _) measurable_const
    let e : ℕ → X := fun i => if i ≤ N then d i else x₀
    let T : X → X := fun x => e (idx x)
    have hT : Measurable T := (measurable_from_nat (f := e)).comp hidx
    have hpair : Measurable fun x => (x, T x) := measurable_id.prodMk hT
    let Fs : Finset X := insert x₀ ((Finset.range (N + 1)).image d)
    refine ⟨Fs, μ.map (fun x => (x, T x)), ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hpair]
      exact Measure.map_id
    · have hmset : MeasurableSet {q : X × X | q.2 ∈ Fs} :=
        (Fs.finite_toSet.measurableSet).preimage measurable_snd
      rw [ae_map_iff hpair.aemeasurable hmset]
      refine Eventually.of_forall fun x => ?_
      show T x ∈ Fs
      simp only [T, e]
      split_ifs with h
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_range.2 (by omega)))
      · exact Finset.mem_insert_self _ _
    · have hpt : ∀ x, edist x (T x) ≤ δ + (B N).indicator (fun x => edist x x₀) x := by
        intro x
        by_cases hx : idx x ≤ N
        · have hspec : p x (idx x) := Nat.find_spec (hp x)
          have h1 : edist x (d (idx x)) < δ := hspec.resolve_left (by omega)
          have hTx : T x = d (idx x) := if_pos hx
          rw [hTx]
          exact le_trans h1.le le_self_add
        · have hTx : T x = x₀ := if_neg hx
          have hxB : x ∈ B N := by
            simp only [B, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
            intro i hi
            have := Nat.find_min (hp x) (show i < idx x by omega)
            simp only [p, not_or, not_lt] at this
            exact this.2
          rw [hTx, Set.indicator_of_mem hxB]
          exact le_add_self
      calc ∫⁻ q, edist q.1 q.2 ∂(μ.map fun x => (x, T x))
          ≤ ∫⁻ x, edist x (T x) ∂μ := lintegral_map_le _ _
        _ ≤ ∫⁻ x, (δ + (B N).indicator (fun x => edist x x₀) x) ∂μ := lintegral_mono hpt
        _ = δ + ν (B N) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator (hBm N), withDensity_apply _ (hBm N)]
        _ < δ + δ := ENNReal.add_lt_add_left hδtop hN
        _ ≤ δ + δ + δ := le_self_add
        _ = ε' := ENNReal.add_thirds ε'
        _ ≤ ε := min_le_left _ _

theorem OMA.solution : type_of% @OMA.S_mo_393042.main := OMA.W250.aux2
