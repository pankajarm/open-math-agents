import OMAStatements.S_mo_474963
import Mathlib

open MeasureTheory Topology Set
open scoped ContDiff
open OMA.S_mo_474963

namespace OMA_H_S

theorem p_false (t : ℝ) : param false t = Line.ordinary t := by simp [param]
theorem p_true0 : param true 0 = Line.extra := by simp [param]
theorem p_true {t : ℝ} (h : t ≠ 0) : param true t = Line.ordinary t := by simp [param, h]
theorem coord_p (i : Bool) (t : ℝ) : coord (param i t) = t := by
  unfold param
  split_ifs with h
  · simp [coord, h.2]
  · simp [coord]

theorem open_iff (s : Set Line) : IsOpen s ↔ ∀ i, IsOpen (param i ⁻¹' s) := by
  rw [Bool.forall_bool]
  exact Iff.rfl

theorem cont_p (i : Bool) : Continuous (param i) :=
  continuous_def.2 fun s hs => (open_iff s).1 hs i

theorem cont_coord : Continuous coord := by
  refine continuous_def.2 fun s hs => (open_iff _).2 fun i => ?_
  have : param i ⁻¹' (coord ⁻¹' s) = s := by
    ext t; simp [coord_p]
  rw [this]; exact hs

theorem inj_p (i : Bool) : Function.Injective (param i) :=
  Function.LeftInverse.injective (coord_p i)

theorem pre_image (i j : Bool) (s : Set ℝ) (hs : IsOpen s) : IsOpen (param j ⁻¹' (param i '' s)) := by
  by_cases hij : j = i
  · subst hij; rwa [(inj_p j).preimage_image]
  have : param j ⁻¹' (param i '' s) = s ∩ {0}ᶜ := by
    ext t
    constructor
    · rintro ⟨u, hu, he⟩
      have hut : u = t := by
        have := congrArg coord he
        rwa [coord_p, coord_p] at this
      subst hut
      refine ⟨hu, fun h0 => ?_⟩
      have h0' : u = 0 := h0
      subst h0'
      cases i <;> cases j <;> simp [param] at he hij
    · rintro ⟨ht, h0⟩
      have h0' : t ≠ 0 := h0
      refine ⟨t, ht, ?_⟩
      cases i <;> cases j <;> simp [param, h0']
  rw [this]; exact hs.inter isOpen_compl_singleton

theorem emb (i : Bool) : IsOpenEmbedding (param i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap (cont_p i) (inj_p i)
    (fun s hs => (open_iff _).2 fun j => pre_image i j s hs)

theorem rng (i : Bool) : range (param i) = {param (!i) 0}ᶜ := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩ h
    have h' : param i t = param (!i) 0 := h
    have ht : t = 0 := by
      have := congrArg coord h'
      rwa [coord_p, coord_p] at this
    subst ht
    cases i <;> simp [param] at h'
  · intro h
    cases p with
    | ordinary x =>
      by_cases hx : x = 0
      · subst hx
        cases i
        · exact ⟨0, p_false 0⟩
        · exact absurd (by simp [p_false] : Line.ordinary 0 ∈ ({param (!true) 0} : Set Line)) h
      · refine ⟨x, ?_⟩
        cases i <;> simp [param, hx]
    | extra =>
      cases i
      · exact absurd (by simp [param] : Line.extra ∈ ({param (!false) 0} : Set Line)) h
      · exact ⟨0, p_true0⟩

theorem agree {f : Line → ℝ} (h : ∀ i, Continuous (f ∘ param i)) : f ∘ param false = f ∘ param true := by
  refine Continuous.ext_on (dense_compl_singleton (0:ℝ)) (h false) (h true) ?_
  intro t ht
  have ht' : t ≠ 0 := ht
  simp [p_false, p_true ht']

theorem factor {f : Line → ℝ} (h : ∀ i, Continuous (f ∘ param i)) : f = (f ∘ param false) ∘ coord := by
  funext p
  cases p with
  | ordinary x => simp [coord, p_false]
  | extra =>
    have := congrFun (agree h) 0
    simp only [Function.comp_apply, p_true0] at this
    simp [coord, this]

theorem comp_eq {f : Line → ℝ} (h : ∀ i, Continuous (f ∘ param i)) (i : Bool) :
    f ∘ param i = f ∘ param false := by
  cases i
  · rfl
  · exact (agree h).symm

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_474963.main := by
  have hm : ∀ i, Measurable (param i) := fun i => (cont_p i).measurable
  have hc : Measurable coord := cont_coord.measurable
  refine ⟨?_, ?_, cont_coord, fun i => ⟨emb i, funext (coord_p i), rng i⟩, ?_, ?_, ?_⟩
  · refine ⟨fun x => ⟨(open_iff _).2 fun i => ?_⟩⟩
    have : param i ⁻¹' {x}ᶜ = (param i ⁻¹' {x})ᶜ := rfl
    rw [this]
    exact (Set.Subsingleton.finite (fun a ha b hb => inj_p i (ha.trans hb.symm))).isClosed.isOpen_compl
  · intro h
    have hne : param false 0 ≠ param true 0 := by simp [param]
    obtain ⟨U, V, hU, hV, h0, h1, hd⟩ := t2_separation hne
    have hW : IsOpen (param false ⁻¹' U ∩ param true ⁻¹' V) :=
      (hU.preimage (cont_p false)).inter (hV.preimage (cont_p true))
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hW 0 ⟨h0, h1⟩
    have hmem : ε / 2 ∈ Metric.ball (0:ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have := hb hmem
    have e : param true (ε/2) = param false (ε/2) := by
      rw [p_false, p_true (half_pos hε).ne']
    exact Set.disjoint_left.1 hd this.1 (e ▸ this.2)
  · intro μ
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h
        have hs : MeasurableSet ({param false 0} : Set Line) := by
          have : IsClosed ({param false 0} : Set Line) := by
            refine ⟨(open_iff _).2 fun i => ?_⟩
            have e : param i ⁻¹' {param false 0}ᶜ = (param i ⁻¹' {param false 0})ᶜ := rfl
            rw [e]
            exact (Set.Subsingleton.finite (fun a ha b hb => inj_p i (ha.trans hb.symm))).isClosed.isOpen_compl
          exact this.measurableSet
        have := congrArg (fun ν : Measure Line => ν {param false 0}) h
        simp only [Measure.map_apply (hm _) hs] at this
        have e1 : param false ⁻¹' {param false 0} = {0} := by
          ext t; simp [(inj_p false).eq_iff]
        have e2 : param true ⁻¹' {param false 0} = ∅ := by
          ext t
          simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
          intro he
          have ht : t = 0 := by
            have := congrArg coord he
            rwa [coord_p, coord_p] at this
          subst ht
          simp [param] at he
        rw [e1, e2] at this
        simpa using this
      · intro h
        refine Measure.map_congr ?_
        have : ∀ᵐ t ∂μ, t ≠ 0 := by
          rw [ae_iff]; simpa using h
        filter_upwards [this] with t ht
        rw [p_false, p_true ht]
    · intro i
      refine ⟨?_, fun f hf => ⟨?_, ?_⟩⟩
      · rw [Measure.map_map hc (hm i), show coord ∘ param i = id from funext (coord_p i), Measure.map_id]
      · exact integrable_map_measure hf.aestronglyMeasurable (hm i).aemeasurable
      · exact integral_map (hm i).aemeasurable hf.aestronglyMeasurable
    · intro f hf
      rw [integral_map (hm _).aemeasurable hf.aestronglyMeasurable,
        integral_map (hm _).aemeasurable hf.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall
        (congrFun (agree fun i => hf.comp (cont_p i))))
  · intro f n
    constructor
    · intro h
      have hcont : ∀ i, Continuous (f ∘ param i) := fun i => (h i).continuous
      refine ⟨f ∘ param false, ⟨h false, factor hcont⟩, ?_⟩
      rintro g ⟨_, hg⟩
      funext t
      simp [hg, coord_p]
    · rintro ⟨g, ⟨hg, rfl⟩, _⟩ i
      have : (g ∘ coord) ∘ param i = g := by
        funext t; simp [coord_p]
      rw [this]; exact hg
  · intro f h
    have hcont : ∀ i, Continuous (f ∘ param i) := fun i => (h i).continuous
    have hd : ∀ (i : Bool) (t : ℝ), lineDeriv f (param i t) = deriv (f ∘ param i) t := by
      intro i t
      rw [comp_eq hcont i]
      simp [OMA.S_mo_474963.lineDeriv, coord_p]
    refine ⟨hd, fun a b hab i => ?_⟩
    have hf : f = (f ∘ param false) ∘ coord := factor hcont
    have hl : lineDeriv f = (deriv (f ∘ param false)) ∘ coord := rfl
    have hmeas : Measurable (lineDeriv f) := by
      rw [hl]; exact (measurable_deriv _).comp hc
    rw [integral_map (hm i).aemeasurable hmeas.aestronglyMeasurable]
    simp only [hl, Function.comp_apply, coord_p]
    rw [← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ => ((h false).differentiable one_ne_zero).differentiableAt)
        (((h false).continuous_deriv le_rfl).intervalIntegrable _ _)]
    conv_rhs => rw [hf]
    rfl
