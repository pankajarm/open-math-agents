import OMAStatements.S_mo_90464
import Mathlib

namespace OMA.W229
open Set MeasureTheory OMA.S_mo_90464

noncomputable def c2 (p : ℝ × ℝ) : ℝ := if p.1 + p.2 < 1 then max p.1 p.2 else min p.1 p.2

lemma thr_true (s : ℝ) : threshold s = true ↔ 1 / 2 < s := by
  unfold threshold; split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by simp), fun h' => absurd h' h⟩

lemma thr_false (s : ℝ) : threshold s = false ↔ s ≤ 1 / 2 := by
  unfold threshold; split_ifs with h
  · simp only [false_iff, not_le]; exact h
  · simp only [true_iff]; exact not_lt.mp h

lemma c2_fst (p : ℝ × ℝ) : c2 p = p.1 ↔
    (p.1 + p.2 < 1 ∧ p.2 ≤ p.1) ∨ (1 ≤ p.1 + p.2 ∧ p.1 ≤ p.2) := by
  unfold c2; split_ifs with h
  · rw [max_eq_left_iff]; constructor
    · intro h'; exact Or.inl ⟨h, h'⟩
    · rintro (⟨_, h'⟩ | ⟨h', _⟩)
      · exact h'
      · linarith
  · rw [min_eq_left_iff]; constructor
    · intro h'; exact Or.inr ⟨not_lt.mp h, h'⟩
    · rintro (⟨h', _⟩ | ⟨_, h'⟩)
      · exact absurd h' h
      · exact h'

lemma c2_snd (p : ℝ × ℝ) : c2 p = p.2 ↔
    (p.1 + p.2 < 1 ∧ p.1 ≤ p.2) ∨ (1 ≤ p.1 + p.2 ∧ p.2 ≤ p.1) := by
  unfold c2; split_ifs with h
  · rw [max_eq_right_iff]; constructor
    · intro h'; exact Or.inl ⟨h, h'⟩
    · rintro (⟨_, h'⟩ | ⟨h', _⟩)
      · exact h'
      · linarith
  · rw [min_eq_right_iff]; constructor
    · intro h'; exact Or.inr ⟨not_lt.mp h, h'⟩
    · rintro (⟨h', _⟩ | ⟨_, h'⟩)
      · exact absurd h' h
      · exact h'

lemma c2_swap (p : ℝ × ℝ) : c2 p.swap = c2 p := by
  unfold c2; simp [add_comm, max_comm, min_comm]

lemma c2_meas : Measurable c2 := by
  unfold c2
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

lemma c2_valid : ValidSelector c2 :=
  ⟨c2_meas, fun p => by
    unfold c2; split_ifs
    · exact max_choice _ _
    · exact min_choice _ _, c2_swap⟩

lemma thr_meas : Measurable threshold := by
  unfold threshold
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    measurable_const

lemma alice (p : ℝ × ℝ)
    (h : (c2 p = p.1 ∧ CorrectGuess threshold p.1 p.2) ∨
      (c2 p = p.2 ∧ CorrectGuess threshold p.2 p.1)) :
    CorrectGuess threshold p.1 p.2 ∧ CorrectGuess threshold p.2 p.1 := by
  simp only [CorrectGuess, c2_fst, c2_snd, thr_true, thr_false] at h ⊢
  rcases h with ⟨(⟨a1, a2⟩ | ⟨a1, a2⟩), (⟨b1, b2⟩ | ⟨b1, b2⟩)⟩ |
      ⟨(⟨a1, a2⟩ | ⟨a1, a2⟩), (⟨b1, b2⟩ | ⟨b1, b2⟩)⟩ <;> refine ⟨?_, ?_⟩ <;>
    first
    | (left; exact ⟨by linarith, by linarith⟩)
    | (right; exact ⟨by linarith, by linarith⟩)

instance draw_sfin : SFinite draw := by unfold draw; infer_instance

lemma R_meas : Measurable (Prod.map (id : ℝ → ℝ) (fun y : ℝ => 1 - y)) :=
  measurable_id.prodMap (measurable_const.sub measurable_id)

def S1 (b : ℝ → Bool) : Set (ℝ × ℝ) := {p | c2 p = p.1 ∧ CorrectGuess b p.1 p.2}

lemma winset (b : ℝ → Bool) :
    {p : ℝ × ℝ | (c2 p = p.1 ∧ CorrectGuess b p.1 p.2) ∨ (c2 p = p.2 ∧ CorrectGuess b p.2 p.1)}
      = S1 b ∪ Prod.swap ⁻¹' S1 b := by
  ext p
  simp only [S1, mem_setOf_eq, mem_union, mem_preimage, Prod.fst_swap, Prod.snd_swap, c2_swap]

lemma reflect_mp : MeasurePreserving (fun y : ℝ => 1 - y) draw draw := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))
  have e : (fun y : ℝ => 1 - y) ⁻¹' Icc 0 1 = Icc 0 1 := by
    ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [e] at h
  exact h

lemma R_mp : MeasurePreserving (Prod.map id (fun y : ℝ => 1 - y))
    (draw.prod draw) (draw.prod draw) :=
  (MeasurePreserving.id draw).prod reflect_mp

lemma pre_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) (s : Set β) :
    μ (f ⁻¹' s) ≤ ν s :=
  calc μ (f ⁻¹' s) ≤ μ (f ⁻¹' toMeasurable ν s) :=
        measure_mono (preimage_mono (subset_toMeasurable _ _))
    _ = ν (toMeasurable ν s) := hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet
    _ = ν s := measure_toMeasurable s

def L : Set (ℝ × ℝ) := {p | p.2 ≤ p.1 ∧ p.2 ≤ 1 - p.1}
def T : Set (ℝ × ℝ) := {p | 1 / 2 < p.1}
def N : Set (ℝ × ℝ) := {p | p.1 + p.2 = 1}

lemma L_meas : MeasurableSet L :=
  ((isClosed_le continuous_snd continuous_fst).inter
    (isClosed_le continuous_snd (continuous_const.sub continuous_fst))).measurableSet

lemma T_meas : MeasurableSet T :=
  (isOpen_lt continuous_const continuous_fst).measurableSet

lemma N_meas : MeasurableSet N :=
  (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet

lemma N_null : (draw.prod draw) N = 0 := by
  rw [Measure.measure_prod_null N_meas]
  refine Filter.Eventually.of_forall (fun x => ?_)
  have e : Prod.mk x ⁻¹' N = {1 - x} := by
    ext y; simp only [N, mem_preimage, mem_setOf_eq, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  simp only [Pi.zero_apply, e]
  unfold draw
  rw [Measure.restrict_apply' measurableSet_Icc]
  exact measure_mono_null inter_subset_left (by simp)

lemma upper (b : ℝ → Bool) (hb : Measurable b) : (draw.prod draw) (S1 b) ≤ (draw.prod draw) L := by
  set s : Set (ℝ × ℝ) := {p | b p.1 = true} with hs_def
  have hs : MeasurableSet s := measurable_fst (hb (measurableSet_singleton true))
  have sub : S1 b ⊆ (L ∩ s) ∪ Prod.map id (fun y : ℝ => 1 - y) ⁻¹' (L \ s) := by
    rintro ⟨x, y⟩ ⟨hc, hg⟩
    rw [c2_fst] at hc
    simp only [CorrectGuess] at hg
    rcases hg with ⟨hb1, hlt⟩ | ⟨hb1, hlt⟩
    · left
      refine ⟨?_, hb1⟩
      simp only at hc hlt
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by simp only; linarith, by simp only; linarith⟩
      · exfalso; linarith
    · right
      simp only at hc hlt
      simp only [mem_preimage, Prod.map_apply, id_eq, mem_diff, L, T, hs_def, mem_setOf_eq]
      refine ⟨?_, by simp [hb1]⟩
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; linarith
      · exact ⟨by linarith, by linarith⟩
  calc (draw.prod draw) (S1 b) ≤ (draw.prod draw) ((L ∩ s) ∪ Prod.map id (fun y : ℝ => 1 - y) ⁻¹' (L \ s)) :=
        measure_mono sub
    _ ≤ (draw.prod draw) (L ∩ s) + (draw.prod draw) (Prod.map id (fun y : ℝ => 1 - y) ⁻¹' (L \ s)) :=
        measure_union_le _ _
    _ ≤ (draw.prod draw) (L ∩ s) + (draw.prod draw) (L \ s) := by
        exact add_le_add le_rfl (pre_le R_mp _)
    _ = (draw.prod draw) L := measure_inter_add_diff L hs

def E1 : Set (ℝ × ℝ) := ((L ∩ T) ∪ Prod.map id (fun y : ℝ => 1 - y) ⁻¹' (L \ T)) \ N

lemma E1_meas : MeasurableSet E1 :=
  ((L_meas.inter T_meas).union (R_meas (L_meas.diff T_meas))).diff N_meas

lemma E1_sub : E1 ⊆ S1 threshold := by
  rintro ⟨x, y⟩ ⟨hE, hN⟩
  simp only [N, mem_setOf_eq] at hN
  simp only [S1, mem_setOf_eq, c2_fst, CorrectGuess, thr_true, thr_false]
  rcases hE with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · simp only [T, mem_setOf_eq] at h1 h2 h3
    have : x + y < 1 := lt_of_le_of_ne (by linarith) hN
    exact ⟨Or.inl ⟨this, h1⟩, Or.inl ⟨h3, by linarith⟩⟩
  · simp only [Prod.map_apply, id_eq, T, mem_setOf_eq, not_lt] at h1 h2 h3
    have : 1 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hN)
    exact ⟨Or.inr ⟨this.le, by linarith⟩, Or.inr ⟨h3, by linarith⟩⟩

lemma E1_measure : (draw.prod draw) E1 = (draw.prod draw) L := by
  unfold E1
  rw [measure_diff_null N_null, measure_union _ (R_meas (L_meas.diff T_meas)),
    R_mp.measure_preimage (L_meas.diff T_meas).nullMeasurableSet, measure_inter_add_diff L T_meas]
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨_, h1⟩ ⟨_, h2⟩
  exact h2 h1

lemma S1_disj (b : ℝ → Bool) : Disjoint (S1 b) (Prod.swap ⁻¹' S1 b) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
  simp only [Prod.fst_swap, Prod.snd_swap, c2_swap] at h1 h2 h3 h4
  rw [h1] at h3
  subst h3
  simp only [CorrectGuess, lt_self_iff_false, and_false, or_self] at h2

lemma bob (b : ℝ → Bool) (hb : Measurable b) :
    winningProbability c2 b ≤ winningProbability c2 threshold := by
  unfold winningProbability
  rw [winset, winset]
  have hsw := (Measure.measurePreserving_swap (μ := draw) (ν := draw))
  calc (draw.prod draw) (S1 b ∪ Prod.swap ⁻¹' S1 b)
        ≤ (draw.prod draw) (S1 b) + (draw.prod draw) (Prod.swap ⁻¹' S1 b) := measure_union_le _ _
    _ ≤ (draw.prod draw) L + (draw.prod draw) L := by
        exact add_le_add (upper b hb) ((pre_le hsw _).trans (upper b hb))
    _ = (draw.prod draw) E1 + (draw.prod draw) (Prod.swap ⁻¹' E1) := by
        rw [hsw.measure_preimage E1_meas.nullMeasurableSet, E1_measure]
    _ = (draw.prod draw) (E1 ∪ Prod.swap ⁻¹' E1) := by
        rw [measure_union _ (measurable_swap E1_meas)]
        exact (S1_disj threshold).mono E1_sub (preimage_mono E1_sub)
    _ ≤ (draw.prod draw) (S1 threshold ∪ Prod.swap ⁻¹' S1 threshold) :=
        measure_mono (union_subset_union E1_sub (preimage_mono E1_sub))

end OMA.W229

open Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_90464.main := by
  refine ⟨OMA.W229.c2, OMA.S_mo_90464.threshold, ⟨OMA.W229.c2_valid, OMA.W229.thr_meas, ?_, ?_⟩, ?_⟩
  · intro a' ha'
    unfold OMA.S_mo_90464.winningProbability
    apply measure_mono
    intro p hp
    have h := OMA.W229.alice p hp
    rcases ha'.2.1 p with e | e
    · exact Or.inl ⟨e, h.1⟩
    · exact Or.inr ⟨e, h.2⟩
  · intro b' hb'
    exact OMA.W229.bob b' hb'
  · left
    refine ⟨((0 : ℝ), (1 : ℝ)), ⟨⟨le_refl _, zero_le_one⟩, ⟨zero_le_one, le_refl _⟩⟩, ?_⟩
    unfold OMA.W229.c2 OMA.S_mo_90464.closer
    norm_num

