import OMAStatements.S_arxiv_2107_04542_c2
import Mathlib

namespace P2107
open OMA.S_arxiv_2107_04542_c2 MeasureTheory Cardinal

def Pts (X : Space) : Prop := ∀ x, @MeasurableSet X.carrier X.events {x}

lemma prob_le {X : Space} (P : Prob X) (E : Set X.carrier) : 0 ≤ prob P E ∧ prob P E ≤ 1 := by
  letI := X.events
  haveI := P.2
  exact ⟨ENNReal.toReal_nonneg, measureReal_le_one (μ := P.1)⟩

lemma le_tv {X : Space} (P Q : Prob X) {E : Set X.carrier} (hE : @MeasurableSet X.carrier X.events E) :
    |prob P E - prob Q E| ≤ tv P Q := by
  refine le_ciSup (f := fun E : {E : Set X.carrier // @MeasurableSet X.carrier X.events E} =>
    |prob P E.1 - prob Q E.1|) ⟨1, ?_⟩ ⟨E, hE⟩
  rintro _ ⟨F, rfl⟩
  have h1 := prob_le P F.1
  have h2 := prob_le Q F.1
  simp only
  rw [abs_le]
  constructor <;> linarith

lemma sep {X : Space} {P Q : Prob X} (h : P ≠ Q) :
    ∃ E, @MeasurableSet X.carrier X.events E ∧ 0 < |prob P E - prob Q E| := by
  by_contra hc
  push Not at hc
  apply h
  letI := X.events
  haveI := P.2
  haveI := Q.2
  apply Subtype.ext
  refine Measure.ext fun E hE => ?_
  have h1 := abs_eq_zero.1 (le_antisymm (hc E hE) (abs_nonneg _))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P.1 E) (measure_ne_top Q.1 E)).1 (sub_eq_zero.1 h1)

lemma closed_meas {Y : Type} (d : Y → Y → ℝ) (A : Set Y)
    (h : ∀ P, P ∉ A → ∃ ε : ℝ, 0 < ε ∧ ∀ Q : Y, d P Q < ε → Q ∉ A) : @MeasurableSet Y (borelOf d) A := by
  letI := borelOf d
  have : MeasurableSet Aᶜ := MeasurableSpace.measurableSet_generateFrom h
  simpa using this.compl

lemma pts_all (X : Space) : Pts (allProb X) := by
  intro P
  refine closed_meas _ _ fun Q hQ => ?_
  obtain ⟨E, hE, hpos⟩ := sep hQ
  refine ⟨_, hpos, fun R hR hRP => ?_⟩
  rw [Set.mem_singleton_iff] at hRP
  subst hRP
  exact absurd (le_tv Q R hE) (not_le.2 hR)

lemma pts_credal {X : Space} (C : Set (Prob X)) : Pts (credal C) := by
  intro P
  refine closed_meas _ _ fun Q hQ => ?_
  obtain ⟨E, hE, hpos⟩ := sep (fun h => hQ (Subtype.ext h) : Q.1 ≠ P.1)
  refine ⟨_, hpos, fun R hR hRP => ?_⟩
  rw [Set.mem_singleton_iff] at hRP
  subst hRP
  exact absurd (le_tv Q.1 R.1 hE) (not_le.2 hR)

noncomputable def dir {X : Space} (x : X.carrier) : Prob X :=
  ⟨@Measure.dirac X.carrier X.events x, by letI := X.events; infer_instance⟩

lemma dir_self {X : Space} (hX : Pts X) (x : X.carrier) : prob (dir x) {x} = 1 := by
  letI := X.events
  have : (Measure.dirac x) ({x} : Set X.carrier) = 1 := by
    rw [Measure.dirac_apply' _ (hX x)]; simp
  change ((Measure.dirac x) ({x} : Set X.carrier)).toReal = 1
  rw [this]; simp

lemma dir_ne {X : Space} (hX : Pts X) {x y : X.carrier} (h : x ≠ y) : prob (dir x) {y} = 0 := by
  letI := X.events
  have : (Measure.dirac x) ({y} : Set X.carrier) = 0 := by
    rw [Measure.dirac_apply' _ (hX y)]; simp [h]
  change ((Measure.dirac x) ({y} : Set X.carrier)).toReal = 0
  rw [this]; simp

lemma dir_inj {X : Space} (hX : Pts X) : Function.Injective (dir (X := X)) := by
  intro x y h
  by_contra hne
  have h1 := dir_ne hX hne
  rw [h, dir_self hX] at h1
  exact one_ne_zero h1

lemma two_points {X : Space} (hX : Pts X) (Q : Prob X) {x y : X.carrier} (h : x ≠ y) :
    prob Q {x} + prob Q {y} ≤ 1 := by
  letI := X.events
  haveI := Q.2
  have h1 : Q.1.real ({x} ∪ {y}) = Q.1.real {x} + Q.1.real {y} :=
    measureReal_union (by simpa using h) (hX y)
  have h2 := measureReal_le_one (μ := Q.1) (s := {x} ∪ {y})
  change Q.1.real {x} + Q.1.real {y} ≤ 1
  linarith

lemma dir_closed {X : Space} (hX : Pts X) (A : Set X.carrier) :
    @MeasurableSet (Prob X) (borelOf tv) (dir '' A) := by
  refine closed_meas _ _ fun Q hQ => ?_
  have near : ∀ x, tv Q (dir x) < 1 / 2 → 1 / 2 < prob Q {x} := by
    intro x hx
    have h1 := (le_tv Q (dir x) (hX x)).trans_lt hx
    rw [dir_self hX, abs_lt] at h1
    linarith
  by_cases hc : ∃ x ∈ A, tv Q (dir x) < 1 / 2
  · obtain ⟨x, hxA, hx⟩ := hc
    have hne : Q ≠ dir x := fun h => hQ ⟨x, hxA, h.symm⟩
    obtain ⟨E, hE, hpos⟩ := sep hne
    refine ⟨min (1 / 2) |prob Q E - prob (dir x) E|, lt_min (by norm_num) hpos, ?_⟩
    rintro R hR ⟨y, hyA, rfl⟩
    have hy := near y (hR.trans_le (min_le_left _ _))
    have hxx := near x hx
    have hyx : x = y := by
      by_contra hxy
      linarith [two_points hX Q hxy]
    subst hyx
    exact absurd (le_tv Q (dir x) hE) (not_le.2 (hR.trans_le (min_le_right _ _)))
  · push Not at hc
    refine ⟨1 / 2, by norm_num, ?_⟩
    rintro R hR ⟨y, hyA, rfl⟩
    exact absurd (hc y hyA) (not_le.2 hR)

lemma noparam {X : Space} (hX : Pts X) (hc : 𝔠 ≤ #X.carrier) : ¬ SimplyParametrizable (allProb X) := by
  rintro ⟨n, a, b, p, hp, hs⟩
  have hp' : ∀ A : Set X.carrier, MeasurableSet (p ⁻¹' (dir '' A)) := fun A => hp (dir_closed hX A)
  have hcard : #{t : Set (Set.Icc a b) | MeasurableSet t} ≤ 𝔠 := by
    obtain ⟨s, hsc, hse⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := Set.Icc a b)
    rw [hse]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum (hsc.le_aleph0.trans aleph0_le_continuum)
  have hinj : Function.Injective
      (fun A : Set X.carrier => (⟨p ⁻¹' (dir '' A), hp' A⟩ : {t : Set (Set.Icc a b) | MeasurableSet t})) := by
    intro A B h
    have h1 : p ⁻¹' (dir '' A) = p ⁻¹' (dir '' B) := congrArg Subtype.val h
    exact (dir_inj hX).image_injective (hs.preimage_injective h1)
  have h1 := mk_le_of_injective hinj
  rw [mk_set] at h1
  exact absurd ((cantor _).trans_le (h1.trans hcard)) (not_lt.2 hc)

noncomputable def mix {X : Space} (x y : X.carrier) (t : Set.Icc (0 : ℝ) 1) : Prob X :=
  letI := X.events
  ⟨ENNReal.ofReal t.1 • Measure.dirac x + ENNReal.ofReal (1 - t.1) • Measure.dirac y, by
    constructor
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add t.2.1 (sub_nonneg.2 t.2.2)]
    simp⟩

lemma card_all {X : Space} (hX : Pts X) (hn : Nontrivial X.carrier) : 𝔠 ≤ #(Prob X) := by
  obtain ⟨x, y, hxy⟩ := hn
  rw [← mk_Icc_real (zero_lt_one (α := ℝ))]
  refine mk_le_of_injective (f := mix x y) fun s t h => ?_
  have key : ∀ t : Set.Icc (0 : ℝ) 1, prob (mix x y t) {x} = t.1 := by
    intro t
    letI := X.events
    have h1 : (Measure.dirac x) ({x} : Set X.carrier) = 1 := by
      rw [Measure.dirac_apply' _ (hX x)]; simp
    have h2 : (Measure.dirac y) ({x} : Set X.carrier) = 0 := by
      rw [Measure.dirac_apply' _ (hX x)]; simp [hxy.symm]
    change ((ENNReal.ofReal t.1 • Measure.dirac x + ENNReal.ofReal (1 - t.1) • Measure.dirac y)
      ({x} : Set X.carrier)).toReal = t.1
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, h1, h2, smul_eq_mul, mul_one,
      mul_zero, add_zero]
    exact ENNReal.toReal_ofReal t.2.1
  apply Subtype.ext
  rw [← key s, ← key t, h]

lemma inf_of_card {Y : Type} (h : 𝔠 ≤ #Y) : Infinite Y := infinite_iff.2 (aleph0_le_continuum.trans h)

lemma pts_order {X : Space} (C : Set (Prob X)) : ∀ i, Pts (order C i)
  | 0 => pts_credal C
  | i + 1 => pts_all _

lemma card_order {X : Space} (C : Set (Prob X)) (hC : C.Nontrivial) : ∀ i, 𝔠 ≤ #(order C (i + 1)).carrier
  | 0 => card_all (pts_order C 0) (Set.nontrivial_coe_sort.2 hC)
  | i + 1 => card_all (pts_order C (i + 1)) (by
      haveI := inf_of_card (card_order C hC i)
      infer_instance)

end P2107

open OMA.S_arxiv_2107_04542_c2 P2107 MeasureTheory Cardinal

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_04542_c2.main := by
  refine ⟨⟨⟨1, 0, 1, fun x => ⟨x.1 0, x.2.1 0, x.2.2 0⟩, ?_, ?_⟩, ?_⟩, fun X C hC i hi => ?_, fun X C hC => ?_, fun X hX hc => noparam hX hc⟩
  · exact Measurable.subtype_mk ((measurable_pi_apply 0).comp measurable_subtype_coe)
  · exact fun y => ⟨⟨fun _ => y.1, fun _ => y.2.1, fun _ => y.2.2⟩, rfl⟩
  · refine noparam (fun x => MeasurableSet.singleton (α := Set.Icc (0 : ℝ) 1) x) ?_
    exact (mk_Icc_real (zero_lt_one (α := ℝ))).ge
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have e : 3 + j - 1 = (j + 1) + 1 := by omega
    rw [e]
    exact ⟨inf_of_card (card_order C hC (j + 1)), noparam (pts_order C (j + 1)) (card_order C hC j)⟩
  · haveI := inf_of_card hC
    have hn : Nontrivial C := inferInstance
    exact ⟨inf_of_card (card_all (pts_order C 0) hn), noparam (pts_order C 0) hC⟩
