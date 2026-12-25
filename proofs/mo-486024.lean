import OMAStatements.S_mo_486024
import Mathlib

namespace OMA_H_S
open OMA.S_mo_486024 MeasureTheory

theorem cont {X : Type} [TopologicalSpace X] (r : X → X → Prop) [IsStrictTotalOrder X r] :
    (∃ m, Continuous m ∧ RealizesTotal r m) ↔ DiscreteTopology X := by
  constructor
  · rintro ⟨m, hm, h⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro a
    have key : ∀ x y, x ≠ y → (m (x, y) = true ↔ r x y) := by
      intro x y hxy
      constructor
      · intro ht
        exact ((h x y).1 ht).resolve_right hxy
      · intro hr
        cases hb : m (x, y)
        · rcases (h x y).2 hb with h' | h'
          · exact absurd (_root_.trans hr h') (irrefl x)
          · exact absurd h' hxy
        · rfl
    have h1 : IsOpen {x | m (x, a) = m (a, a)} :=
      (isOpen_discrete {m (a, a)}).preimage (hm.comp (continuous_id.prodMk continuous_const))
    have h2 : IsOpen {x | m (a, x) = m (a, a)} :=
      (isOpen_discrete {m (a, a)}).preimage (hm.comp (continuous_const.prodMk continuous_id))
    have : ({a} : Set X) = {x | m (x, a) = m (a, a)} ∩ {x | m (a, x) = m (a, a)} := by
      ext x
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨e1, e2⟩
        by_contra hx
        have hx' : x ≠ a := hx
        have e : m (x, a) = m (a, x) := e1.trans e2.symm
        rcases trichotomous_of r x a with h3 | h3 | h3
        · have t := (key x a hx').2 h3
          rw [e] at t
          have := (key a x hx'.symm).1 t
          exact irrefl x (_root_.trans h3 this)
        · exact hx' h3
        · have t := (key a x hx'.symm).2 h3
          rw [← e] at t
          have := (key x a hx').1 t
          exact irrefl a (_root_.trans h3 this)
    rw [this]
    exact h1.inter h2
  · intro hd
    classical
    refine ⟨fun p => decide (r p.1 p.2), continuous_of_discreteTopology, fun x y => ⟨?_, ?_⟩⟩
    · intro ht
      exact Or.inl (of_decide_eq_true ht)
    · intro hf
      have hn := of_decide_eq_false hf
      rcases trichotomous_of r x y with h3 | h3 | h3
      · exact absurd h3 hn
      · exact Or.inr h3
      · exact Or.inl h3

theorem nodisc : ¬ DiscreteTopology (ℕ → ℕ) := by
  intro h
  have : Countable (ℕ → ℕ) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℕ)
  obtain ⟨n, hn⟩ := hf (fun n => f n n + 1)
  have := congrFun hn n
  omega

theorem noTotal {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (hX : ¬ Countable X)
    (r : X → X → Prop) [IsWellOrder X r] : ¬ ∃ m, Measurable m ∧ RealizesTotal r m := by
  rintro ⟨m, hm, h⟩
  classical
  have e : (ℕ → Bool) ≃ᵐ X := by
    apply PolishSpace.measurableEquivOfNotCountable
    · intro hc
      obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
      obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
      have := congrFun hn n
      revert this
      cases f n n <;> simp
    · exact hX
  let μ0 : Measure (ℕ → Bool) :=
    Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)
  have hb : ∀ b : Bool, (PMF.uniformOfFintype Bool).toMeasure {b} < 1 := by
    intro b
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp
  have na : NullSingletonClass μ0 := by
    constructor
    intro x
    have hle : ∀ n : ℕ, μ0 {x} ≤ (2⁻¹ : ENNReal) ^ n := by
      intro n
      have hsub : ({x} : Set (ℕ → Bool)) ⊆ Set.pi (Finset.range n) (fun i => {x i}) := by
        intro y hy i _
        rw [Set.mem_singleton_iff] at hy
        simp [hy]
      refine (measure_mono hsub).trans ?_
      rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
      have : ∀ i, (PMF.uniformOfFintype Bool).toMeasure {x i} = 2⁻¹ := by
        intro i
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        simp
      simp [this]
    have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)
    exact le_antisymm (ge_of_tendsto' ht hle) zero_le
  let μ : Measure X := μ0.map e
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  have : NullSingletonClass μ := by
    constructor
    intro x
    show μ0.map e {x} = 0
    rw [e.map_apply]
    have : e ⁻¹' {x} = {e.symm x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h; rw [← h, e.symm_apply_apply]
      · intro h; rw [h, e.apply_symm_apply]
    rw [this]
    exact measure_singleton _
  have : MeasurableSingletonClass X := inferInstance
  let R : Set (X × X) := {p | m p = true ∧ p.1 ≠ p.2}
  have hR : MeasurableSet R :=
    (hm (measurableSet_singleton true)).inter measurableSet_diagonal.compl
  have hRr : ∀ x y, (x, y) ∈ R ↔ r x y := by
    intro x y
    constructor
    · rintro ⟨ht, hne⟩
      exact ((h x y).1 ht).resolve_right hne
    · intro hr
      have hne : x ≠ y := by
        rintro rfl; exact irrefl x hr
      refine ⟨?_, hne⟩
      cases hb : m (x, y)
      · rcases (h x y).2 hb with h' | h'
        · exact absurd (_root_.trans hr h') (irrefl x)
        · exact absurd h' hne
      · rfl
  have wf : WellFounded r := IsWellFounded.wf
  -- initial segments
  have hseg : ∀ y, MeasurableSet {x | r x y} := by
    intro y
    have : {x | r x y} = (fun x => (x, y)) ⁻¹' R := by
      ext x; exact (hRr x y).symm
    rw [this]
    exact measurable_prodMk_right hR
  have main : ∀ S : Set X, MeasurableSet S → (∀ y ∈ S, μ {x | x ∈ S ∧ r x y} = 0) → μ S = 0 := by
    intro S hS h0
    let T : Set (X × X) := R ∩ S ×ˢ S
    have hT : MeasurableSet T := hR.inter (hS.prod hS)
    have h1 : (μ.prod μ) T = 0 := by
      rw [Measure.prod_apply_symm hT]
      apply lintegral_eq_zero_of_ae_eq_zero
      apply Filter.Eventually.of_forall
      intro y
      by_cases hy : y ∈ S
      · refine measure_mono_null ?_ (h0 y hy)
        intro x hx
        exact ⟨hx.2.1, (hRr x y).1 hx.1⟩
      · have : (fun x => (x, y)) ⁻¹' T = ∅ := by
          ext x
          simp [T, hy]
        simp [this]
    have h2 : (μ.prod μ) (Prod.swap ⁻¹' T) = 0 := by
      rw [← Measure.map_apply measurable_swap hT, Measure.prod_swap]
      exact h1
    have h3 : (μ.prod μ) (Set.diagonal X) = 0 := by
      rw [Measure.prod_apply measurableSet_diagonal]
      apply lintegral_eq_zero_of_ae_eq_zero
      apply Filter.Eventually.of_forall
      intro x
      have : Prod.mk x ⁻¹' Set.diagonal X = {x} := by
        ext y; simp [eq_comm]
      simp [this]
    have hsub : S ×ˢ S ⊆ T ∪ Prod.swap ⁻¹' T ∪ Set.diagonal X := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      rcases trichotomous_of r x y with h4 | h4 | h4
      · exact Or.inl (Or.inl ⟨(hRr x y).2 h4, hx, hy⟩)
      · exact Or.inr h4
      · exact Or.inl (Or.inr ⟨(hRr y x).2 h4, hy, hx⟩)
    have h5 : (μ.prod μ) (S ×ˢ S) = 0 :=
      measure_mono_null hsub (measure_union_null (measure_union_null h1 h2) h3)
    rw [Measure.prod_prod] at h5
    simpa using h5
  by_cases hex : ∃ y, μ {x | r x y} ≠ 0
  · obtain ⟨y, hy, hmin⟩ := wf.has_min {y | μ {x | r x y} ≠ 0} hex
    apply hy
    apply main _ (hseg y)
    intro z hz
    have : μ {x | r x z} = 0 := by
      by_contra hc
      exact hmin z hc hz
    exact measure_mono_null (fun x hx => hx.2) this
  · push Not at hex
    have := main Set.univ MeasurableSet.univ (fun y _ => by simpa using hex y)
    simp at this

end OMA_H_S

open OMA.S_mo_486024 in
theorem OMA.solution : type_of% @OMA.S_mo_486024.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _ r _
    exact OMA_H_S.cont r
  · intro r _ h
    exact OMA_H_S.nodisc ((OMA_H_S.cont r).1 h)
  · intro X _ _ hX r _
    refine ⟨OMA_H_S.noTotal hX r, ?_⟩
    rintro ⟨F, hF, h⟩
    apply OMA_H_S.noTotal hX r
    classical
    let s : X × X → ℕ → X := fun p n => if n = 0 then p.1 else p.2
    have hs : Measurable s := by
      refine measurable_pi_lambda _ (fun n => ?_)
      by_cases hn : n = 0
      · simp only [s, if_pos hn]; exact measurable_fst
      · simp only [s, if_neg hn]; exact measurable_snd
    refine ⟨fun p => decide (F (s p) = 0), ?_, fun x y => ⟨?_, ?_⟩⟩
    · exact (measurable_of_countable (fun n : ℕ => decide (n = 0))).comp (hF.comp hs)
    · intro ht
      have h0 : F (s (x, y)) = 0 := of_decide_eq_true ht
      have := h (s (x, y)) 1
      rw [h0] at this
      simpa [s] using this
    · intro hf
      have h0 : F (s (x, y)) ≠ 0 := of_decide_eq_false hf
      have := h (s (x, y)) 0
      have e : s (x, y) (F (s (x, y))) = y := by simp [s, h0]
      rw [e] at this
      have e0 : s (x, y) 0 = x := by simp [s]
      rw [e0] at this
      exact this.imp id Eq.symm
  · classical
    refine ⟨fun p => decide (p.1 < p.2), ?_, fun x y => ⟨?_, ?_⟩⟩
    · refine measurable_to_bool ?_
      have : (fun p : ℝ × ℝ => decide (p.1 < p.2)) ⁻¹' {true} = {p | p.1 < p.2} := by
        ext p; simp
      rw [this]
      exact measurableSet_lt measurable_fst measurable_snd
    · intro ht; exact Or.inl (of_decide_eq_true ht)
    · intro hf
      have := of_decide_eq_false hf
      rcases lt_trichotomy x y with h | h | h
      · exact absurd h this
      · exact Or.inr h
      · exact Or.inl h
