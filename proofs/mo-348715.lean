import OMAStatements.S_mo_348715
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Set BoundedContinuousFunction
open scoped NNReal ENNReal

namespace OMA.S_mo_348715

universe v

section
variable {E : Type v} [MetricSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def gq (q : E) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min 1 (dist x q), by fun_prop⟩ 1 (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 := dist_nonneg (x := x) (y := q)
    have h2 := dist_nonneg (x := y) (y := q)
    have a1 := min_le_left 1 (dist x q)
    have a2 := min_le_left 1 (dist y q)
    have a3 := le_min (zero_le_one' ℝ) h1
    have a4 := le_min (zero_le_one' ℝ) h2
    rw [abs_le]; constructor <;> linarith)

theorem gq_apply (q x : E) : gq q x = min 1 (dist x q) := rfl

theorem exists_sep : ∃ h : ℕ → (E →ᵇ ℝ), ∀ μ ν : ProbabilityMeasure E,
    (∀ k, ∫ x, h k x ∂(μ : Measure E) = ∫ x, h k x ∂(ν : Measure E)) → μ = ν := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense E
  haveI := hsc.to_subtype
  let g : s → E →ᵇ ℝ := fun q => gq (q : E)
  let Fam : Set (E →ᵇ ℝ) := Set.range (fun l : List s => (l.map g).prod)
  have hFc : Fam.Countable := Set.countable_range _
  obtain ⟨h, hh⟩ := hFc.exists_eq_range ⟨1, [], by simp⟩
  refine ⟨h, fun μ ν hk => ?_⟩
  have hF : ∀ f ∈ Fam, ∫ x, f x ∂(μ : Measure E) = ∫ x, f x ∂(ν : Measure E) := by
    rw [hh]; rintro _ ⟨k, rfl⟩; exact hk k
  have hcl : ∀ m ∈ Submonoid.closure (Set.range g ∪ star (Set.range g)), m ∈ Fam := by
    intro m hm
    induction hm using Submonoid.closure_induction with
    | mem x hx =>
      have : x ∈ Set.range g := by
        rcases hx with hx | hx
        · exact hx
        · have e : star x = x := by ext y; simp
          rw [Set.mem_star, e] at hx; exact hx
      obtain ⟨q, rfl⟩ := this
      exact ⟨[q], by simp⟩
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨l1, rfl⟩ := hx
      obtain ⟨l2, rfl⟩ := hy
      exact ⟨l1 ++ l2, by simp [List.prod_append]⟩
  let A := StarAlgebra.adjoin ℝ (Set.range g)
  have hA : ∀ f ∈ A, ∫ x, f x ∂(μ : Measure E) = ∫ x, f x ∂(ν : Measure E) := by
    intro f hf
    have : f ∈ Subalgebra.toSubmodule A.toSubalgebra := hf
    clear hf
    rw [StarAlgebra.adjoin_eq_span] at this
    induction this using Submodule.span_induction with
    | mem x hx => exact hF x (hcl x hx)
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (x.integrable _) (y.integrable _),
        integral_add (x.integrable _) (y.integrable _), hx, hy]
    | smul c x _ hx =>
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, hx]
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
    (𝕜 := ℝ) (A := A) ?_ hA
  intro x y hxy
  have hd : 0 < dist x y := dist_pos.2 hxy
  set r := min 1 (dist x y) with hr
  have hr0 : 0 < r := lt_min one_pos hd
  obtain ⟨q, hq, hxq⟩ := Metric.mem_closure_iff.1 (hsd.closure_eq ▸ Set.mem_univ x) (r / 2)
    (by linarith)
  refine ⟨_, ⟨(g ⟨q, hq⟩ : E →ᵇ ℝ).toContinuousMap,
    ⟨g ⟨q, hq⟩, StarAlgebra.subset_adjoin ℝ _ ⟨⟨q, hq⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  simp only [g, BoundedContinuousFunction.coe_toContinuousMap, gq_apply]
  have t1 := dist_triangle x q y
  rw [dist_comm q y] at t1
  have : r ≤ 1 := min_le_left _ _
  have : r ≤ dist x y := min_le_right _ _
  intro he
  have a1 : min 1 (dist x q) < r / 2 := lt_of_le_of_lt (min_le_right _ _) hxq
  have a2 : r / 2 < min 1 (dist y q) := lt_min (by linarith) (by linarith)
  linarith

end

theorem hilb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x y z : H)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖y - z‖ ≤ ‖y + t • (x - y) - z‖) :
    ‖y - z‖ ^ 2 + ‖x - y‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  set v := x - y with hv
  set w := y - z with hw
  have e1 : x - z = v + w := by rw [hv, hw]; abel
  have e2 : ∀ t : ℝ, y + t • v - z = w + t • v := fun t => by rw [hw]; abel
  have key : 0 ≤ inner ℝ w v := by
    by_contra hneg
    push_neg at hneg
    set ip := inner ℝ w v with hip
    have hV : 0 < ‖v‖ ^ 2 := by
      have : v ≠ 0 := by
        intro hv0; rw [hv0, inner_zero_right] at hip; linarith
      positivity
    set t := min 1 (-ip / ‖v‖ ^ 2) with ht
    have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) hV)
    have ht1 : t ≤ 1 := min_le_left _ _
    have htV : t * ‖v‖ ^ 2 ≤ -ip := by
      have := min_le_right 1 (-ip / ‖v‖ ^ 2)
      rw [← ht, le_div_iff₀ hV] at this; exact this
    have h1 := h t ht0 ht1
    rw [e2] at h1
    have h2 : ‖w‖ ^ 2 ≤ ‖w + t • v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h2
    have : 0 ≤ t * (2 * ip + t * ‖v‖ ^ 2) := by nlinarith
    have : 0 ≤ 2 * ip + t * ‖v‖ ^ 2 := (mul_nonneg_iff_of_pos_left ht0).1 this
    linarith
  rw [e1, norm_add_sq_real, real_inner_comm]
  nlinarith

section
variable {E : Type v} [MetricSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

noncomputable def hseq : ℕ → E →ᵇ ℝ := Classical.choose (exists_sep (E := E))

theorem hseq_spec (μ ν : ProbabilityMeasure E)
    (h : ∀ k, ∫ x, hseq k x ∂(μ : Measure E) = ∫ x, hseq k x ∂(ν : Measure E)) : μ = ν :=
  Classical.choose_spec (exists_sep (E := E)) μ ν h

noncomputable def coord (μ : ProbabilityMeasure E) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ k / (‖hseq (E := E) k‖ + 1) * ∫ x, hseq k x ∂(μ : Measure E)

theorem coord_bound (μ : ProbabilityMeasure E) (k : ℕ) : |coord μ k| ≤ (1 / 2 : ℝ) ^ k := by
  have hi : ‖∫ x, hseq (E := E) k x ∂(μ : Measure E)‖ ≤ ‖hseq (E := E) k‖ := by
    have := norm_integral_le_of_norm_le_const (μ := (μ : Measure E)) (C := ‖hseq (E := E) k‖)
      (Filter.Eventually.of_forall (fun x => (hseq k).norm_coe_le_norm x))
    simpa using this
  rw [coord, abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < (1/2) ^ k),
    abs_of_pos (by positivity : (0:ℝ) < ‖hseq (E := E) k‖ + 1)]
  rw [Real.norm_eq_abs] at hi
  have hn := norm_nonneg (hseq (E := E) k)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : (0:ℝ) < (1/2) ^ k := by positivity
  nlinarith

theorem sq_summable_of_bound (a : ℕ → ℝ) (C : ℝ) (h : ∀ k, |a k| ≤ C * (1 / 2 : ℝ) ^ k) :
    Summable (fun k => |a k| ^ (2 : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 4) (by norm_num)).mul_left (C ^ 2))
  rw [Real.rpow_two]
  have := h k
  have h0 := abs_nonneg (a k)
  calc |a k| ^ 2 ≤ (C * (1 / 2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ h0 this 2
    _ = C ^ 2 * (1 / 4) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num

noncomputable def Phi (μ : ProbabilityMeasure E) : lp (fun _ : ℕ => ℝ) 2 :=
  ⟨coord μ, memℓp_gen (by
    simpa [Real.norm_eq_abs] using sq_summable_of_bound (coord μ) 1 (fun k => by
      simpa using coord_bound μ k))⟩

theorem Phi_apply (μ : ProbabilityMeasure E) (k : ℕ) : Phi μ k = coord μ k := rfl

theorem Phi_inj : Function.Injective (Phi (E := E)) := by
  intro μ ν h
  apply hseq_spec
  intro k
  have := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => f k) h
  simp only [Phi_apply, coord] at this
  have hpos : (0:ℝ) < (1 / 2 : ℝ) ^ k / (‖hseq (E := E) k‖ + 1) := by positivity
  exact mul_left_cancel₀ hpos.ne' this

theorem norm_Phi_sub (μ ν : ProbabilityMeasure E) :
    ‖Phi μ - Phi ν‖ = (∑' k, |coord μ k - coord ν k| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]
  simp [Phi_apply, Real.norm_eq_abs]

theorem cont_dist : Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E =>
    ‖Phi p.1 - Phi p.2‖) := by
  simp only [norm_Phi_sub]
  apply Continuous.rpow_const _ (fun _ => Or.inr (by norm_num))
  refine continuous_tsum (u := fun k => 2 ^ 2 * (1 / 4 : ℝ) ^ k) (fun k => ?_) ?_ (fun k p => ?_)
  · have hc : Continuous (fun μ : ProbabilityMeasure E => coord μ k) := by
      unfold coord
      exact continuous_const.mul (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _)
    exact ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs.rpow_const
      (fun _ => Or.inr (by norm_num))
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two]
    have h1 := coord_bound p.1 k
    have h2 := coord_bound p.2 k
    have : |coord p.1 k - coord p.2 k| ≤ 2 * (1 / 2 : ℝ) ^ k := by
      calc _ ≤ |coord p.1 k| + |coord p.2 k| := abs_sub _ _
        _ ≤ _ := by linarith
    calc |coord p.1 k - coord p.2 k| ^ 2 ≤ (2 * (1 / 2 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = 2 ^ 2 * (1 / 4) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num

theorem Phi_mix (a b : ℝ≥0) (hab : a + b = 1) (μ ν : ProbabilityMeasure E) :
    Phi (mixture a b hab μ ν) = (a : ℝ) • Phi μ + (b : ℝ) • Phi ν := by
  ext k
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Phi_apply,
    coord]
  have e : ((mixture a b hab μ ν : ProbabilityMeasure E) : Measure E) =
      (a : ℝ≥0∞) • (μ : Measure E) + (b : ℝ≥0∞) • (ν : Measure E) := rfl
  rw [e, integral_add_measure (((hseq k).integrable _).smul_measure ENNReal.coe_ne_top)
    (((hseq k).integrable _).smul_measure ENNReal.coe_ne_top),
    integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.coe_toReal, smul_eq_mul]
  ring

theorem exists_proj (Q : Set (ProbabilityMeasure E)) (θ : ProbabilityMeasure E)
    (hQne : Q.Nonempty) (hQc : IsCompact Q) (hconv : isConvex Q) :
    ∃ p ∈ Q, ∀ μ ∈ Q, ‖Phi p - Phi θ‖ ^ 2 + ‖Phi μ - Phi p‖ ^ 2 ≤ ‖Phi μ - Phi θ‖ ^ 2 := by
  have h2 : Continuous (fun μ : ProbabilityMeasure E => (μ, θ)) :=
    Continuous.prodMk continuous_id continuous_const
  have hg0 := (cont_dist (E := E)).comp h2
  have hg : Continuous (fun μ : ProbabilityMeasure E => ‖Phi μ - Phi θ‖) := by
    simpa only [Function.comp_def] using hg0
  obtain ⟨p, hpQ, hpmin⟩ := hQc.exists_isMinOn hQne hg.continuousOn
  refine ⟨p, hpQ, fun μ hμ => ?_⟩
  apply hilb
  intro t ht0 ht1
  let a : ℝ≥0 := ⟨t, ht0.le⟩
  let b : ℝ≥0 := ⟨1 - t, by linarith⟩
  have hab : a + b = 1 := by
    apply NNReal.eq; change t + (1 - t) = (1 : ℝ); ring
  have hm := hconv hμ hpQ a b hab
  have this : ‖Phi p - Phi θ‖ ≤ ‖Phi (mixture a b hab μ p) - Phi θ‖ := hpmin hm
  rw [Phi_mix] at this
  have eq : Phi p + t • (Phi μ - Phi p) - Phi θ = (a : ℝ) • Phi μ + (b : ℝ) • Phi p - Phi θ := by
    have ea : (a : ℝ) = t := rfl
    have eb : (b : ℝ) = 1 - t := rfl
    rw [ea, eb, smul_sub, sub_smul, one_smul]
    abel
  rw [eq]; exact this

theorem solution_aux : ∃ metric : MetricSpace (ProbabilityMeasure E),
        let d := @dist (ProbabilityMeasure E) metric.toDist
        Continuous (fun p : ProbabilityMeasure E × ProbabilityMeasure E => d p.1 p.2) ∧
        ∀ (Q : Set (ProbabilityMeasure E)) (θ : ProbabilityMeasure E),
          Q.Nonempty → IsCompact Q → isConvex Q →
          ∃ p ∈ Q, ∀ μ ∈ Q, d p θ ^ 2 + d μ p ^ 2 ≤ d μ θ ^ 2 := by
  have hd : ∀ μ ν, @dist (ProbabilityMeasure E)
      (MetricSpace.induced Phi Phi_inj inferInstance).toDist μ ν = ‖Phi μ - Phi ν‖ :=
    fun μ ν => dist_eq_norm (Phi μ) (Phi ν)
  refine ⟨MetricSpace.induced Phi Phi_inj inferInstance, ?_⟩
  intro d
  have hd' : ∀ μ ν, d μ ν = ‖Phi μ - Phi ν‖ := hd
  refine ⟨?_, fun Q θ hQne hQc hconv => ?_⟩
  · have : (fun p : ProbabilityMeasure E × ProbabilityMeasure E => d p.1 p.2) =
        (fun p => ‖Phi p.1 - Phi p.2‖) := funext fun p => hd' _ _
    rw [this]; exact cont_dist
  obtain ⟨p, hpQ, hp⟩ := exists_proj Q θ hQne hQc hconv
  refine ⟨p, hpQ, fun μ hμ => ?_⟩
  rw [hd', hd', hd']
  exact hp μ hμ

end

theorem solution' : type_of% @OMA.S_mo_348715.main := by
  intro E _ _ _ _ _
  exact solution_aux

end OMA.S_mo_348715

theorem OMA.solution : type_of% @OMA.S_mo_348715.main := OMA.S_mo_348715.solution'
