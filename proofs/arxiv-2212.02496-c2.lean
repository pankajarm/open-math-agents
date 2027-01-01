import OMAStatements.S_arxiv_2212_02496_c2
import Mathlib

namespace P221202496
open OMA.S_arxiv_2212_02496_c2 MeasureTheory Real

abbrev T := AddCircle (2 * π)

instance : Fact (0 < 2 * π) := ⟨by positivity⟩

noncomputable def co (z : T) : ℝ := Real.Angle.cos z
noncomputable def si (z : T) : ℝ := Real.Angle.sin z

lemma co_cont : Continuous co := Real.Angle.continuous_cos
lemma si_cont : Continuous si := Real.Angle.continuous_sin
lemma co_coe (a : ℕ) (x : ℝ) : co (a • (x : T)) = Real.cos (a * x) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]; rfl
lemma co_diff (u v : T) : co u = co (u + v) * co v + si (u + v) * si v := by
  have h1 : co (u + v) = co u * co v - si u * si v := Real.Angle.cos_add u v
  have h2 : si (u + v) = si u * co v + co u * si v := Real.Angle.sin_add u v
  have h3 : co v ^ 2 + si v ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq v
  rw [h1, h2]; linear_combination (-co u) * h3
lemma nz (v : T) : co v ≠ 0 ∨ si v ≠ 0 := by
  have h3 : co v ^ 2 + si v ^ 2 = 1 := Real.Angle.cos_sq_add_sin_sq v
  by_contra h
  push Not at h
  rw [h.1, h.2] at h3; norm_num at h3

open Classical in
/-- the quadrant of a point, encoded by two booleans -/
noncomputable def col (z : T) : Bool × Bool :=
  (decide (0 < co z ∨ (co z = 0 ∧ si z < 0)), decide (0 < si z ∨ (si z = 0 ∧ 0 < co z)))

def opp (b : Bool × Bool) : Bool × Bool := (!b.1, !b.2)

lemma alg {c s c' s' : ℝ} (h : c ≠ 0 ∨ s ≠ 0) (h' : c' ≠ 0 ∨ s' ≠ 0)
    (e1 : (0 < c ∨ (c = 0 ∧ s < 0)) ↔ (0 < c' ∨ (c' = 0 ∧ s' < 0)))
    (e2 : (0 < s ∨ (s = 0 ∧ 0 < c)) ↔ (0 < s' ∨ (s' = 0 ∧ 0 < c'))) : 0 < c * c' + s * s' := by
  rcases lt_trichotomy c 0 with a | a | a <;> rcases lt_trichotomy s 0 with b | b | b <;>
  rcases lt_trichotomy c' 0 with a' | a' | a' <;> rcases lt_trichotomy s' 0 with b' | b' | b' <;>
  simp_all [not_lt_of_gt, ne_of_gt, ne_of_lt] <;>
  first
  | nlinarith [mul_pos_of_neg_of_neg a a', mul_pos_of_neg_of_neg b b']
  | nlinarith [mul_pos_of_neg_of_neg a a', mul_pos b b']
  | nlinarith [mul_pos a a', mul_pos b b']
  | nlinarith [mul_pos a a', mul_pos_of_neg_of_neg b b']
  | nlinarith [mul_pos a a']
  | nlinarith [mul_pos b b']
  | nlinarith [mul_pos_of_neg_of_neg a a']
  | nlinarith [mul_pos_of_neg_of_neg b b']

lemma alg' {c s c' s' : ℝ} (h : c ≠ 0 ∨ s ≠ 0) (h' : c' ≠ 0 ∨ s' ≠ 0)
    (e1 : (0 < c ∨ (c = 0 ∧ s < 0)) ↔ ¬ (0 < c' ∨ (c' = 0 ∧ s' < 0)))
    (e2 : (0 < s ∨ (s = 0 ∧ 0 < c)) ↔ ¬ (0 < s' ∨ (s' = 0 ∧ 0 < c'))) : c * c' + s * s' < 0 := by
  have := alg (c' := -c') (s' := -s') h (by simpa using h')
    (by
      rw [e1]
      rcases lt_trichotomy c' 0 with a' | a' | a' <;> rcases lt_trichotomy s' 0 with b' | b' | b' <;>
        simp_all [not_lt_of_gt, ne_of_gt, ne_of_lt, le_of_lt])
    (by
      rw [e2]
      rcases lt_trichotomy c' 0 with a' | a' | a' <;> rcases lt_trichotomy s' 0 with b' | b' | b' <;>
        simp_all [not_lt_of_gt, ne_of_gt, ne_of_lt, le_of_lt])
  linarith

lemma col_same {u v : T} (h : col (u + v) = col v) : 0 < co u := by
  rw [co_diff u v]
  simp only [col, Prod.mk.injEq, decide_eq_decide] at h
  exact alg (nz _) (nz _) h.1 h.2

lemma col_opp {u v : T} (h : col (u + v) = opp (col v)) : co u < 0 := by
  rw [co_diff u v]
  simp only [col, opp, Prod.mk.injEq, ← decide_not, decide_eq_decide] at h
  exact alg' (nz _) (nz _) h.1 h.2

lemma col_meas : Measurable col := by
  have h1 := co_cont.measurable
  have h2 := si_cont.measurable
  refine Measurable.prodMk ?_ ?_ <;> refine measurable_to_bool ?_
  · simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (measurableSet_lt measurable_const h1).union
      ((measurableSet_eq_fun h1 measurable_const).inter (measurableSet_lt h2 measurable_const))
  · simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact (measurableSet_lt measurable_const h2).union
      ((measurableSet_eq_fun h2 measurable_const).inter (measurableSet_lt measurable_const h1))

def good (A : Finset ℕ) : Set T := {z | (∀ a ∈ A, 0 < co (a • z)) ∨ (∀ a ∈ A, co (a • z) < 0)}

lemma good_meas (A : Finset ℕ) : MeasurableSet (good A) := by
  have h : ∀ a : ℕ, Measurable fun z : T => co (a • z) := fun a =>
    (co_cont.comp (continuous_nsmul a)).measurable
  have e : good A = (⋂ a ∈ A, {z | 0 < co (a • z)}) ∪ ⋂ a ∈ A, {z | co (a • z) < 0} := by
    ext z; simp [good]
  rw [e]
  exact (Finset.measurableSet_biInter _ fun a _ => measurableSet_lt measurable_const (h a)).union
    (Finset.measurableSet_biInter _ fun a _ => measurableSet_lt (h a) measurable_const)

lemma P_ge (A : Finset ℕ) : (volume (good A)).toReal / (2 * π) ≤ P A := by
  unfold P
  gcongr
  · refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := Set.Icc 0 (2 * π)) fun x hx => hx.1) ?_)
    exact measure_Icc_lt_top
  · rw [← (AddCircle.measurePreserving_mk (2 * π) 0).measure_preimage (good_meas A).nullMeasurableSet,
      Measure.restrict_apply' measurableSet_Ioc]
    refine measure_mono ?_
    rintro x ⟨hx, hx'⟩
    refine ⟨⟨hx'.1.le, by simpa using hx'.2⟩, ?_⟩
    simpa only [good, Set.mem_preimage, Set.mem_ofPred_eq, co_coe] using hx

lemma good_ge (A : Finset ℕ) (hA : A.Nonempty) :
    2 * (2 * π) / 4 ^ A.card ≤ (volume (good A)).toReal := by
  let W := A → Bool × Bool
  let φ : T → W := fun z a => col ((a : ℕ) • z)
  have hφ : Measurable φ := measurable_pi_lambda _ fun a =>
    col_meas.comp (continuous_nsmul (a : ℕ)).measurable
  let o : W → W := fun c a => opp (c a)
  have oo : Function.Involutive o := fun c => by funext a; simp [o, opp]
  have sum1 : ∑ c : W, volume.real (φ ⁻¹' {c}) = 2 * π := by
    rw [sum_measureReal_preimage_singleton _ fun c _ => hφ (measurableSet_singleton c)]
    simp [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le,
      Real.pi_pos.le]
  have sum2 : ∑ c : W, volume.real (φ ⁻¹' {o c}) = 2 * π := by
    refine Eq.trans ?_ sum1
    exact Equiv.sum_comp oo.toPerm fun c => volume.real (φ ⁻¹' {c})
  have card : (Fintype.card W : ℝ) = 4 ^ A.card := by
    simp [W]
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le (s := (Finset.univ : Finset W))
    (f := fun _ => 2 * (2 * π) / 4 ^ A.card)
    (g := fun c => volume.real (φ ⁻¹' {c}) + volume.real (φ ⁻¹' {o c})) Finset.univ_nonempty (by
      rw [Finset.sum_add_distrib, sum1, sum2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]
      apply le_of_eq; field_simp; ring)
  have dis : Disjoint (φ ⁻¹' {c}) (φ ⁻¹' {o c}) := by
    refine Disjoint.preimage _ (Set.disjoint_singleton.2 fun h => ?_)
    obtain ⟨a, ha⟩ := hA
    have := congrArg Prod.fst (congrFun h ⟨a, ha⟩)
    simp [o, opp] at this
  rw [← measureReal_union dis (hφ (measurableSet_singleton _))] at hc
  have pos : 0 < 2 * (2 * π) / 4 ^ A.card := by positivity
  obtain ⟨z0, h0⟩ : (φ ⁻¹' {c} ∪ φ ⁻¹' {o c}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measureReal_empty] at hc
    linarith
  refine hc.trans ?_
  rw [measureReal_def, ← measure_preimage_add_right volume z0]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
  intro z hz
  have same : φ (z + z0) = φ z0 → z ∈ good A := fun h => Or.inl fun a ha => by
    have := congrFun h ⟨a, ha⟩
    simp only [φ, smul_add] at this
    exact col_same this
  have opps : φ (z + z0) = o (φ z0) → z ∈ good A := fun h => Or.inr fun a ha => by
    have := congrFun h ⟨a, ha⟩
    simp only [φ, smul_add, o] at this
    exact col_opp this
  rcases hz with hz | hz <;> rcases h0 with h0 | h0 <;>
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz h0
  · exact same (hz.trans h0.symm)
  · exact opps (by rw [hz, h0, oo])
  · exact opps (by rw [hz, h0])
  · exact same (hz.trans h0.symm)

lemma bound (A : Finset ℕ) (hA : A.Nonempty) : 2 / 4 ^ A.card ≤ P A := by
  refine le_trans ?_ (P_ge A)
  rw [le_div_iff₀ Real.two_pi_pos]
  refine le_trans (le_of_eq ?_) (good_ge A hA)
  ring

lemma bound' (n : ℕ) (hn : 1 ≤ n) : 2 / 4 ^ n ≤ pInf n := by
  refine le_csInf ⟨_, Finset.Icc 1 n, ⟨by simp, fun a ha => (Finset.mem_Icc.1 ha).1⟩, rfl⟩ ?_
  rintro _ ⟨A, ⟨h1, -⟩, rfl⟩
  rw [← h1]
  exact bound A (Finset.card_pos.1 (by omega))

end P221202496

open P221202496 OMA.S_arxiv_2212_02496_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_02496_c2.main := by
  refine ⟨bound, fun n hn => ⟨bound' n hn, lt_of_lt_of_le (by positivity) (bound' n hn)⟩, ?_⟩
  intro A h1 h2
  refine ⟨le_trans (by norm_num) (bound' 4 (by norm_num)), csInf_le ⟨0, ?_⟩ ⟨A, ⟨h1, h2⟩, rfl⟩⟩
  rintro _ ⟨B, -, rfl⟩
  unfold P; positivity
