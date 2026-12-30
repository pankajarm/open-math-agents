import OMAStatements.S_mo_198338_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_198338_c2

namespace OMA.S_mo_198338_c2_Proof

/-! ### Section 1: Rademacher sign helpers, Part 1, and Part 2 -/

private def radSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

private lemma radSign_abs (b : Bool) : |radSign b| = 1 := by
  cases b <;> norm_num [radSign]

private lemma sum_radSign_eq_zero (m : ℕ) (i : Fin m) :
    ∑ σ : Fin m → Bool, radSign (σ i) = 0 := by
  let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun σ => Function.update σ i (!(σ i))
      invFun := fun σ => Function.update σ i (!(σ i))
      left_inv := fun σ => by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun σ => by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h] }
  have hcomp :
      ∑ σ : Fin m → Bool, radSign (flip σ i) = ∑ σ : Fin m → Bool, radSign (σ i) :=
    Equiv.sum_comp flip (fun σ => radSign (σ i))
  have hneg : ∀ σ : Fin m → Bool, radSign (flip σ i) = -radSign (σ i) := by
    intro σ
    simp only [flip, Equiv.coe_fn_mk, Function.update_self]
    cases σ i <;> norm_num [radSign]
  simp_rw [hneg, Finset.sum_neg_distrib] at hcomp
  linarith

private lemma sum_radSign_weighted_eq_zero (m : ℕ) (v : Fin m → ℝ) :
    ∑ σ : Fin m → Bool, (m : ℝ)⁻¹ * ∑ i : Fin m, radSign (σ i) * v i = 0 := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ i : Fin m, ∑ σ : Fin m → Bool, radSign (σ i) * v i = 0 := by
    intro i
    rw [← Finset.sum_mul, sum_radSign_eq_zero, zero_mul]
  simp [hinner]

private lemma rademacherEmpirical_unit_eq_zero (m : ℕ) (z : Fin m → ℝ) :
    rademacherEmpirical m (fun (_ : Unit) (x : ℝ) => x) z = 0 := by
  unfold rademacherEmpirical
  have hsum :
      ∑ σ : Fin m → Bool,
        Finset.univ.sup' Finset.univ_nonempty (fun (_ : Unit) =>
          (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * z i) = 0 := by
    have hpt : ∀ σ : Fin m → Bool,
        Finset.univ.sup' Finset.univ_nonempty (fun (_ : Unit) =>
          (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * z i) =
        (m : ℝ)⁻¹ * ∑ i : Fin m, radSign (σ i) * z i := by
      intro σ
      simp [radSign]
    simp_rw [hpt]
    exact sum_radSign_weighted_eq_zero m z
  rw [hsum, mul_zero]

private lemma rademacherEmpirical_nonneg {α ι : Type} [Fintype ι] [Nonempty ι]
    (m : ℕ) (g : ι → α → ℝ) (z : Fin m → α) :
    0 ≤ rademacherEmpirical m g z := by
  unfold rademacherEmpirical
  refine mul_nonneg (by positivity) ?_
  obtain ⟨j0⟩ := ‹Nonempty ι›
  have hle :
      ∑ σ : Fin m → Bool, (m : ℝ)⁻¹ * ∑ i : Fin m, radSign (σ i) * g j0 (z i) ≤
      ∑ σ : Fin m → Bool,
        Finset.univ.sup' Finset.univ_nonempty (fun j : ι =>
          (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (z i)) := by
    refine Finset.sum_le_sum fun σ _ => ?_
    have hmem : j0 ∈ (Finset.univ : Finset ι) := Finset.mem_univ j0
    change (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j0 (z i) ≤ _
    exact Finset.le_sup' (f := fun j : ι =>
      (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g j (z i)) hmem
  rw [sum_radSign_weighted_eq_zero] at hle
  exact hle

private lemma part1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) (m : ℕ)
    (_hab : a < b) (_hm : 0 < m) (_hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    rademacherAverage μ m (fun (_ : Unit) (x : ℝ) => x) = 0 ∧
    ∀ ε : ℝ, 0 ≤ ε →
      rademacherAverage μ m (fun (_ : Unit) (x : ℝ) => x) ≤ ε ∧
      rademacherBound m a b (rademacherAverage μ m (fun (_ : Unit) (x : ℝ) => x)) ε =
        hoeffdingOneSided m a b ε := by
  have havg : rademacherAverage μ m (fun (_ : Unit) (x : ℝ) => x) = 0 := by
    unfold rademacherAverage
    simp_rw [rademacherEmpirical_unit_eq_zero]
    simp
  refine ⟨havg, fun ε hε => ?_⟩
  rw [havg]
  refine ⟨hε, ?_⟩
  simp [rademacherBound, hoeffdingOneSided]

private lemma part2 (α ι : Type) [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (m : ℕ) (g : ι → α → ℝ) (a b : ℝ)
    (hm : 0 < m) (hab : a < b) (_hg : ∀ j, Measurable (g j) ∧ ∀ x, g j x ∈ Set.Icc a b) :
    0 ≤ rademacherAverage μ m g ∧
    (∀ ε : ℝ, 2 * rademacherAverage μ m g ≤ ε →
      hoeffdingOneSided m a b ε ≤ rademacherBound m a b (rademacherAverage μ m g) ε ∧
      (0 < rademacherAverage μ m g → 0 < ε →
        hoeffdingOneSided m a b ε < rademacherBound m a b (rademacherAverage μ m g) ε)) := by
  have hR0 : 0 ≤ rademacherAverage μ m g := by
    unfold rademacherAverage
    exact integral_nonneg fun z => rademacherEmpirical_nonneg m g z
  refine ⟨hR0, fun ε hε => ?_⟩
  set R := rademacherAverage μ m g
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hba_pos : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  refine ⟨?_, fun hRpos hεpos => ?_⟩
  · unfold hoeffdingOneSided rademacherBound
    apply Real.exp_le_exp.mpr
    have hsq : (ε - 2 * R) ^ 2 ≤ ε ^ 2 := by nlinarith
    have hnum : -(2 * (m : ℝ) * ε ^ 2) ≤ -(2 * (m : ℝ) * (ε - 2 * R) ^ 2) := by nlinarith
    exact div_le_div_of_nonneg_right hnum (le_of_lt hba_pos)
  · unfold hoeffdingOneSided rademacherBound
    apply Real.exp_lt_exp.mpr
    have hsq : (ε - 2 * R) ^ 2 < ε ^ 2 := by nlinarith
    have hnum : -(2 * (m : ℝ) * ε ^ 2) < -(2 * (m : ℝ) * (ε - 2 * R) ^ 2) := by nlinarith
    exact div_lt_div_of_pos_right hnum hba_pos

/-! ### Section 2: Uniform two-point model, moment bounds, Part 3, and Part 5 -/

private noncomputable def unifBool : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.count

private lemma unifBool_singleton (b : Bool) : unifBool {b} = (2 : ENNReal)⁻¹ := by
  simp [unifBool]

private lemma unifBool_univ : unifBool Set.univ = 1 := by
  simp only [unifBool, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma isProbabilityMeasure_unifBool : IsProbabilityMeasure unifBool :=
  ⟨unifBool_univ⟩

private noncomputable def unifBoolPi (m : ℕ) : Measure (Fin m → Bool) :=
  Measure.pi (fun _ : Fin m => unifBool)

private lemma isProbabilityMeasure_unifBoolPi (m : ℕ) : IsProbabilityMeasure (unifBoolPi m) := by
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  unfold unifBoolPi
  infer_instance

private lemma unifBoolPi_singleton (m : ℕ) (ω : Fin m → Bool) :
    unifBoolPi m {ω} = ((2 : ENNReal) ^ m)⁻¹ := by
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  unfold unifBoolPi
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp [unifBool_singleton, ENNReal.inv_pow]

private lemma integral_unifBoolPi (m : ℕ) (f : (Fin m → Bool) → ℝ) :
    ∫ ω, f ω ∂unifBoolPi m = ((2 : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Bool, f ω := by
  have : IsProbabilityMeasure (unifBoolPi m) := isProbabilityMeasure_unifBoolPi m
  rw [integral_fintype Integrable.of_finite]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.real, unifBoolPi_singleton, smul_eq_mul]
  congr 1
  simp [ENNReal.toReal_inv, ENNReal.toReal_pow]

private lemma integral_unifBool (f : Bool → ℝ) :
    ∫ x, f x ∂unifBool = (f true + f false) / 2 := by
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, Measure.real, unifBool_singleton, smul_eq_mul]
  have h2 : ((2 : ENNReal)⁻¹).toReal = (2 : ℝ)⁻¹ := by simp
  rw [h2]
  ring

private def twoPt (a b : ℝ) (x : Bool) : ℝ :=
  if x then b else a

private lemma twoPt_mem_Icc {a b : ℝ} (hab : a < b) (x : Bool) :
    twoPt a b x ∈ Set.Icc a b := by
  cases x <;> simp [twoPt, le_of_lt hab]

private lemma twoPt_sub_mid (a b : ℝ) (x : Bool) :
    twoPt a b x - (a + b) / 2 = ((b - a) / 2) * radSign x := by
  cases x <;> simp [twoPt, radSign] <;> ring

private lemma twoPt_negOne_one (x : Bool) : twoPt (-1) 1 x = radSign x := by
  cases x <;> simp [twoPt, radSign]

private lemma integral_id_map_twoPt (a b : ℝ) :
    ∫ x : ℝ, x ∂Measure.map (twoPt a b) unifBool = (a + b) / 2 := by
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  change ∫ x : ℝ, id x ∂Measure.map (twoPt a b) unifBool = (a + b) / 2
  rw [integral_map (measurable_of_countable _).aemeasurable measurable_id.aestronglyMeasurable]
  rw [integral_unifBool]
  simp [twoPt]
  ring

private lemma sum_radSum_sq_and_fourth :
    ∀ m : ℕ,
      (∑ ω : Fin m → Bool, (∑ i : Fin m, radSign (ω i)) ^ 2 = (m : ℝ) * (2 : ℝ) ^ m) ∧
      (∑ ω : Fin m → Bool, (∑ i : Fin m, radSign (ω i)) ^ 4 =
        (3 * (m : ℝ) ^ 2 - 2 * (m : ℝ)) * (2 : ℝ) ^ m) := by
  intro m
  induction m with
  | zero =>
    constructor <;> simp
  | succ k ih =>
    obtain ⟨ih2, ih4⟩ := ih
    let consBool : Bool → (Fin k → Bool) → (Fin (k + 1) → Bool) :=
      fun b ω' => Fin.cons (α := fun _ => Bool) b ω'
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => consBool p.1 p.2
        invFun := fun ω => (ω 0, Fin.tail ω)
        left_inv := fun p => by
          rcases p with ⟨b, ω'⟩
          ext
          · simp [consBool]
          · simp [consBool, Fin.tail]
        right_inv := fun ω => by
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [consBool]
          · intro r; simp [consBool, Fin.tail] }
    have hsplit : ∀ F : (Fin (k + 1) → Bool) → ℝ,
        ∑ ω : Fin (k + 1) → Bool, F ω =
        ∑ ω' : Fin k → Bool, (F (consBool true ω') + F (consBool false ω')) := by
      intro F
      rw [← Equiv.sum_comp e F]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      rw [Fintype.sum_bool]
      rfl
    have hval : ∀ (b : Bool) (ω' : Fin k → Bool),
        ∑ i : Fin (k + 1), radSign (consBool b ω' i) =
        radSign b + ∑ i : Fin k, radSign (ω' i) := by
      intro b ω'
      rw [Fin.sum_univ_succ]
      simp [consBool]
    have hcard : ∑ _ω' : Fin k → Bool, (1 : ℝ) = (2 : ℝ) ^ k := by
      simp
    constructor
    · rw [hsplit]
      have hterm : ∀ ω' : Fin k → Bool,
          (∑ i : Fin (k + 1), radSign (consBool true ω' i)) ^ 2 +
          (∑ i : Fin (k + 1), radSign (consBool false ω' i)) ^ 2 =
          2 * (1 : ℝ) + 2 * (∑ i : Fin k, radSign (ω' i)) ^ 2 := by
        intro ω'
        rw [hval true, hval false]
        simp only [radSign, ite_true, Bool.false_eq_true, ite_false]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcard, ih2]
      push_cast
      ring
    · rw [hsplit]
      have hterm : ∀ ω' : Fin k → Bool,
          (∑ i : Fin (k + 1), radSign (consBool true ω' i)) ^ 4 +
          (∑ i : Fin (k + 1), radSign (consBool false ω' i)) ^ 4 =
          2 * (1 : ℝ) + 12 * (∑ i : Fin k, radSign (ω' i)) ^ 2 +
          2 * (∑ i : Fin k, radSign (ω' i)) ^ 4 := by
        intro ω'
        rw [hval true, hval false]
        simp only [radSign, ite_true, Bool.false_eq_true, ite_false]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hcard, ih2, ih4]
      push_cast
      ring

private lemma radSum_abs_lower (m : ℕ) (hm : 0 < m) :
    Real.sqrt ((m : ℝ) / 3) ≤
      ((2 : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Bool, |∑ i : Fin m, radSign (ω i)| := by
  set X : (Fin m → Bool) → ℝ := fun ω => ∑ i : Fin m, radSign (ω i)
  set S1 : ℝ := ∑ ω : Fin m → Bool, |X ω|
  set S2 : ℝ := ∑ ω : Fin m → Bool, (X ω) ^ 2
  set S3 : ℝ := ∑ ω : Fin m → Bool, |X ω| ^ 3
  set S4 : ℝ := ∑ ω : Fin m → Bool, (X ω) ^ 4
  set N : ℝ := (2 : ℝ) ^ m
  have hNpos : 0 < N := by positivity
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hS2, hS4_eq⟩ := sum_radSum_sq_and_fourth m
  have hS2' : S2 = (m : ℝ) * N := hS2
  have hS4_le : S4 ≤ 3 * (m : ℝ) ^ 2 * N := by
    have hsub : 0 ≤ 2 * (m : ℝ) * N := by positivity
    linarith
  have hcs1 : S2 ^ 2 ≤ S1 * S3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
      (fun ω => Real.sqrt |X ω|) (fun ω => |X ω| * Real.sqrt |X ω|)
    have hL : ∑ ω : Fin m → Bool, Real.sqrt |X ω| * (|X ω| * Real.sqrt |X ω|) = S2 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hsq : Real.sqrt |X ω| * Real.sqrt |X ω| = |X ω| := Real.mul_self_sqrt (abs_nonneg _)
      calc Real.sqrt |X ω| * (|X ω| * Real.sqrt |X ω|)
          = |X ω| * (Real.sqrt |X ω| * Real.sqrt |X ω|) := by ring
        _ = |X ω| * |X ω| := by rw [hsq]
        _ = (X ω) ^ 2 := by rw [← sq, sq_abs]
    have hR1 : ∑ ω : Fin m → Bool, Real.sqrt |X ω| ^ 2 = S1 := by
      refine Finset.sum_congr rfl fun ω _ => Real.sq_sqrt (abs_nonneg _)
    have hR2 : ∑ ω : Fin m → Bool, (|X ω| * Real.sqrt |X ω|) ^ 2 = S3 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    rw [hL, hR1, hR2] at h
    exact h
  have hcs2 : S3 ^ 2 ≤ S2 * S4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool))
      (fun ω => |X ω|) (fun ω => (X ω) ^ 2)
    have hL : ∑ ω : Fin m → Bool, |X ω| * (X ω) ^ 2 = S3 := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [← sq_abs (X ω)]
      ring
    have hR1 : ∑ ω : Fin m → Bool, |X ω| ^ 2 = S2 := by
      refine Finset.sum_congr rfl fun ω _ => sq_abs (X ω)
    have hR2 : ∑ ω : Fin m → Bool, ((X ω) ^ 2) ^ 2 = S4 := by
      refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hL, hR1, hR2] at h
    exact h
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS2_pos : 0 < S2 := by rw [hS2']; positivity
  have hS3_nn : 0 ≤ S3 := Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) 3
  have hS2_4 : S2 ^ 4 ≤ S1 ^ 2 * (S2 * S4) := by
    calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
      _ ≤ (S1 * S3) ^ 2 := by nlinarith
      _ = S1 ^ 2 * S3 ^ 2 := by ring
      _ ≤ S1 ^ 2 * (S2 * S4) := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
  have hS2_3 : S2 ^ 3 ≤ S1 ^ 2 * S4 := by
    have h : S2 * S2 ^ 3 ≤ S2 * (S1 ^ 2 * S4) := by linarith
    exact le_of_mul_le_mul_left h hS2_pos
  have hkey : (m : ℝ) / 3 ≤ (N⁻¹ * S1) ^ 2 := by
    have h1 : ((m : ℝ) * N) ^ 3 ≤ S1 ^ 2 * (3 * (m : ℝ) ^ 2 * N) := by
      calc ((m : ℝ) * N) ^ 3 = S2 ^ 3 := by rw [hS2']
        _ ≤ S1 ^ 2 * S4 := hS2_3
        _ ≤ S1 ^ 2 * (3 * (m : ℝ) ^ 2 * N) := mul_le_mul_of_nonneg_left hS4_le (sq_nonneg _)
    have hm2N : 0 < (m : ℝ) ^ 2 * N := by positivity
    have h2 : (m : ℝ) ^ 2 * N * ((m : ℝ) * N ^ 2) ≤ (m : ℝ) ^ 2 * N * (3 * S1 ^ 2) := by
      linarith
    have h3 : (m : ℝ) * N ^ 2 ≤ 3 * S1 ^ 2 := le_of_mul_le_mul_left h2 hm2N
    rw [mul_pow, inv_pow]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have hN2 : 0 < N ^ 2 := sq_pos_of_pos hNpos
    have h4 : (m : ℝ) * N ^ 2 ≤ (N ^ 2) * ((N ^ 2)⁻¹ * S1 ^ 2 * 3) := by
      have hc : N ^ 2 * ((N ^ 2)⁻¹ * S1 ^ 2 * 3) = 3 * S1 ^ 2 := by
        field_simp [ne_of_gt hN2]
      linarith
    exact le_of_mul_le_mul_left (by linarith : N ^ 2 * (m : ℝ) ≤ N ^ 2 * ((N ^ 2)⁻¹ * S1 ^ 2 * 3)) hN2
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by positivity) hS1_nn, hkey⟩

private lemma sup'_bool (f : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f true) (f false) := by
  have h : (Finset.univ : Finset Bool) = insert true {false} := by decide
  simp_rw [h]
  rw [Finset.sup'_insert (Finset.singleton_nonempty false), Finset.sup'_singleton]

private lemma part3 (m : ℕ) (hm : 0 < m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (Z : Fin m → Ω → ℝ),
      (∀ i, Measurable (Z i)) ∧ iIndepFun Z P ∧ (∀ i, Measure.map (Z i) P = μ) ∧
      (∀ i ω, Z i ω ∈ Set.Icc (-1 : ℝ) 1) ∧
      0 < rademacherAverage μ m symIdClass ∧
      (∀ ε : ℝ, 0 ≤ ε → ε < rademacherAverage μ m symIdClass →
        rademacherBound m (-1) 1 (rademacherAverage μ m symIdClass) ε <
          hoeffdingOneSided m (-1) 1 ε) ∧
      rademacherBound m (-1) 1 (rademacherAverage μ m symIdClass) 0 <
        P.real {ω | (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Bool =>
          (∫ x, symIdClass j x ∂μ) - (m : ℝ)⁻¹ * ∑ i : Fin m, symIdClass j (Z i ω))} ∧
      (m = 1 → rademacherAverage μ m symIdClass = 1 ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          rademacherBound m (-1) 1 (rademacherAverage μ m symIdClass) ε <
            P.real {ω | ε ≤ absDev m Z μ ω}) := by
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  have : IsProbabilityMeasure (unifBoolPi m) := isProbabilityMeasure_unifBoolPi m
  let μ : Measure ℝ := Measure.map (twoPt (-1) 1) unifBool
  have hμ_prob : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let Z : Fin m → (Fin m → Bool) → ℝ := fun i ω => twoPt (-1) 1 (ω i)
  have hZ_meas : ∀ i, Measurable (Z i) := fun _ => measurable_of_countable _
  have hZ_indep : iIndepFun Z (unifBoolPi m) := by
    simpa [Z, unifBoolPi] using
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m => unifBool)
        (X := fun _ => twoPt (-1) 1) (fun _ => (measurable_of_countable _).aemeasurable)
  have hZ_map : ∀ i, Measure.map (Z i) (unifBoolPi m) = μ := by
    intro i
    have h1 : Measurable (twoPt (-1) 1) := measurable_of_countable _
    have h2 : Measurable (Function.eval i : (Fin m → Bool) → Bool) := measurable_pi_apply i
    change Measure.map (twoPt (-1) 1 ∘ Function.eval i) (Measure.pi (fun _ : Fin m => unifBool)) = μ
    rw [← Measure.map_map h1 h2]
    rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin m => unifBool) i).map_eq]
  have hZ_bd : ∀ i ω, Z i ω ∈ Set.Icc (-1 : ℝ) 1 := fun i ω =>
    twoPt_mem_Icc (by norm_num) (ω i)
  have hpi_eq : Measure.pi (fun _ : Fin m => μ) =
      Measure.map (fun ω : Fin m → Bool => fun i => Z i ω) (unifBoolPi m) := by
    have h1 := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (hZ_meas i).aemeasurable)).mp hZ_indep
    simp_rw [hZ_map] at h1
    exact h1.symm
  have hemp_meas : Measurable (rademacherEmpirical m symIdClass) := by
    unfold rademacherEmpirical
    refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)
    have hsup : (fun z : Fin m → ℝ =>
        Finset.univ.sup' Finset.univ_nonempty fun j : Bool =>
          (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * symIdClass j (z i)) =
        (fun z : Fin m → ℝ =>
          max ((m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * z i)
              ((m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * (-z i))) := by
      funext z
      rw [sup'_bool]
      rfl
    rw [hsup]
    refine Measurable.max ?_ ?_
    · exact measurable_const.mul
        (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i))
    · exact measurable_const.mul
        (Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i).neg)
  have havg_sum : rademacherAverage μ m symIdClass =
      ((2 : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Bool, rademacherEmpirical m symIdClass (fun i => radSign (ω i)) := by
    unfold rademacherAverage
    rw [hpi_eq, integral_map (measurable_pi_lambda _ hZ_meas).aemeasurable hemp_meas.aestronglyMeasurable]
    rw [integral_unifBoolPi]
    simp only [twoPt_negOne_one]
  have hsup_abs : ∀ (σ ω : Fin m → Bool),
      Finset.univ.sup' Finset.univ_nonempty (fun j : Bool =>
        (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * symIdClass j (radSign (ω i))) =
      |(m : ℝ)⁻¹ * ∑ i : Fin m, radSign (σ i) * radSign (ω i)| := by
    intro σ ω
    rw [sup'_bool]
    simp only [symIdClass, radSign]
    have hneg :
        (m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * -(if ω i then (1 : ℝ) else -1) =
        -((m : ℝ)⁻¹ * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * (if ω i then (1 : ℝ) else -1)) := by
      simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hneg, ← abs_eq_max_neg]
  have hemp_pos : ∀ ω : Fin m → Bool,
      ((2 : ℝ) ^ m)⁻¹ ≤ rademacherEmpirical m symIdClass (fun i => radSign (ω i)) := by
    intro ω
    unfold rademacherEmpirical
    simp_rw [hsup_abs]
    have h1 : (1 : ℝ) ≤ ∑ σ : Fin m → Bool, |(m : ℝ)⁻¹ * ∑ i : Fin m, radSign (σ i) * radSign (ω i)| := by
      have hmem : ω ∈ (Finset.univ : Finset (Fin m → Bool)) := Finset.mem_univ ω
      have hterm : |(m : ℝ)⁻¹ * ∑ i : Fin m, radSign (ω i) * radSign (ω i)| = 1 := by
        have hsq : ∀ i : Fin m, radSign (ω i) * radSign (ω i) = 1 := fun i => by
          rw [← sq, radSign_sq]
        simp_rw [hsq]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
        simp [hm0]
      rw [← hterm]
      exact Finset.single_le_sum
        (f := fun σ : Fin m → Bool => |(m : ℝ)⁻¹ * ∑ i : Fin m, radSign (σ i) * radSign (ω i)|)
        (fun σ _ => abs_nonneg _) hmem
    have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
    simpa using mul_le_mul_of_nonneg_left h1 hinv_nn
  have hRpos : 0 < rademacherAverage μ m symIdClass := by
    rw [havg_sum]
    have hsum_ge : ∑ _ω : Fin m → Bool, ((2 : ℝ) ^ m)⁻¹ ≤
        ∑ ω : Fin m → Bool, rademacherEmpirical m symIdClass (fun i => radSign (ω i)) :=
      Finset.sum_le_sum fun ω _ => hemp_pos ω
    have hconst : ∑ _ω : Fin m → Bool, ((2 : ℝ) ^ m)⁻¹ = 1 := by
      simp
    rw [hconst] at hsum_ge
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
    nlinarith
  have hmean0 : ∫ x : ℝ, x ∂μ = 0 := by
    have h := integral_id_map_twoPt (-1) 1
    simpa [μ] using h
  refine ⟨Fin m → Bool, inferInstance, unifBoolPi m, inferInstance, μ, hμ_prob, Z,
    hZ_meas, hZ_indep, hZ_map, hZ_bd, hRpos, ?_, ?_, ?_⟩
  · intro ε hε0 hεR
    unfold rademacherBound hoeffdingOneSided
    apply Real.exp_lt_exp.mpr
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hden : (0 : ℝ) < (1 - (-1 : ℝ)) ^ 2 := by norm_num
    have hsq : ε ^ 2 < (ε - 2 * rademacherAverage μ m symIdClass) ^ 2 := by nlinarith
    have hnum : -(2 * (m : ℝ) * (ε - 2 * rademacherAverage μ m symIdClass) ^ 2) <
        -(2 * (m : ℝ) * ε ^ 2) := by nlinarith
    exact div_lt_div_of_pos_right hnum hden
  · have hset_univ :
        {ω : Fin m → Bool | (0 : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Bool =>
          (∫ x, symIdClass j x ∂μ) - (m : ℝ)⁻¹ * ∑ i : Fin m, symIdClass j (Z i ω))} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [sup'_bool]
      simp only [symIdClass]
      have hneg_int : ∫ x : ℝ, -x ∂μ = 0 := by rw [integral_neg, hmean0, neg_zero]
      rw [hmean0, hneg_int]
      simp only [zero_sub, Finset.sum_neg_distrib, mul_neg, neg_neg]
      rw [max_comm, ← abs_eq_max_neg]
      exact abs_nonneg _
    rw [hset_univ, probReal_univ]
    unfold rademacherBound
    refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) Real.exp_zero
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hden : (0 : ℝ) < (1 - (-1 : ℝ)) ^ 2 := by norm_num
    have hnum : -(2 * (m : ℝ) * (0 - 2 * rademacherAverage μ m symIdClass) ^ 2) < 0 := by
      nlinarith [sq_pos_of_pos hRpos]
    exact div_neg_of_neg_of_pos hnum hden
  · intro hm1
    subst hm1
    have hR1 : rademacherAverage μ 1 symIdClass = 1 := by
      rw [havg_sum]
      have hemp1 : ∀ ω : Fin 1 → Bool,
          rademacherEmpirical 1 symIdClass (fun i => radSign (ω i)) = 1 := by
        intro ω
        unfold rademacherEmpirical
        simp_rw [hsup_abs]
        have hterm : ∀ σ : Fin 1 → Bool,
            |((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, radSign (σ i) * radSign (ω i)| = 1 := by
          intro σ
          simp [abs_mul, radSign_abs]
        simp_rw [hterm]
        norm_num
      simp_rw [hemp1]
      norm_num
    refine ⟨hR1, fun ε _hε0 hε1 => ?_⟩
    have hset_univ : {ω : Fin 1 → Bool | ε ≤ absDev 1 Z μ ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      unfold absDev
      rw [hmean0]
      simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, sub_zero, Z, twoPt_negOne_one,
        radSign_abs]
      exact le_of_lt hε1
    rw [hset_univ, probReal_univ, hR1]
    unfold rademacherBound
    refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) Real.exp_zero
    have hden : (0 : ℝ) < (1 - (-1 : ℝ)) ^ 2 := by norm_num
    have hsq : 0 < (ε - 2 * 1) ^ 2 := sq_pos_of_neg (by linarith)
    have hnum : -(2 * ((1 : ℕ) : ℝ) * (ε - 2 * 1) ^ 2) < 0 := by
      simp only [Nat.cast_one]
      nlinarith
    exact div_neg_of_neg_of_pos hnum hden

private lemma part5 (a b : ℝ) (m : ℕ) (hab : a < b) (hm : 0 < m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (Z : Fin m → Ω → ℝ),
      (∀ i, Measurable (Z i)) ∧ iIndepFun Z P ∧ (∀ i, Measure.map (Z i) P = μ) ∧
      (∀ i ω, Z i ω ∈ Set.Icc a b) ∧
      (b - a) / (2 * Real.sqrt (3 * (m : ℝ))) ≤ expectedAbsDev P m Z μ ∧
      (m = 1 → expectedAbsDev P m Z μ = (b - a) / 2 ∧
        ∀ ε : ℝ, 0 < ε → ε < (b - a) / 2 →
          mcdiarmidBound m a b (expectedAbsDev P m Z μ) ε <
            P.real {ω | ε ≤ absDev m Z μ ω}) := by
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  have : IsProbabilityMeasure (unifBoolPi m) := isProbabilityMeasure_unifBoolPi m
  let μ : Measure ℝ := Measure.map (twoPt a b) unifBool
  have hμ_prob : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  let Z : Fin m → (Fin m → Bool) → ℝ := fun i ω => twoPt a b (ω i)
  have hZ_meas : ∀ i, Measurable (Z i) := fun _ => measurable_of_countable _
  have hZ_indep : iIndepFun Z (unifBoolPi m) := by
    simpa [Z, unifBoolPi] using
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m => unifBool)
        (X := fun _ => twoPt a b) (fun _ => (measurable_of_countable _).aemeasurable)
  have hZ_map : ∀ i, Measure.map (Z i) (unifBoolPi m) = μ := by
    intro i
    have h1 : Measurable (twoPt a b) := measurable_of_countable _
    have h2 : Measurable (Function.eval i : (Fin m → Bool) → Bool) := measurable_pi_apply i
    change Measure.map (twoPt a b ∘ Function.eval i) (Measure.pi (fun _ : Fin m => unifBool)) = μ
    rw [← Measure.map_map h1 h2]
    rw [(MeasureTheory.measurePreserving_eval (fun _ : Fin m => unifBool) i).map_eq]
  have hZ_bd : ∀ i ω, Z i ω ∈ Set.Icc a b := fun i ω => twoPt_mem_Icc hab (ω i)
  have hmean : ∫ x : ℝ, x ∂μ = (a + b) / 2 := integral_id_map_twoPt a b
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have habsDev_eq : ∀ ω : Fin m → Bool,
      absDev m Z μ ω = ((b - a) / (2 * (m : ℝ))) * |∑ i : Fin m, radSign (ω i)| := by
    intro ω
    unfold absDev
    rw [hmean]
    have h1 : (m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - (a + b) / 2 =
        ((b - a) / (2 * (m : ℝ))) * (∑ i : Fin m, radSign (ω i)) := by
      have hsum : ∑ i : Fin m, (Z i ω - (a + b) / 2) =
          ((b - a) / 2) * ∑ i : Fin m, radSign (ω i) := by
        simp_rw [Z, twoPt_sub_mid, ← Finset.mul_sum]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp [hm0] at hsum ⊢
      linarith
    rw [h1, abs_mul, abs_of_pos (by positivity : 0 < (b - a) / (2 * (m : ℝ)))]
  have hexp_eq : expectedAbsDev (unifBoolPi m) m Z μ =
      ((b - a) / (2 * (m : ℝ))) *
        (((2 : ℝ) ^ m)⁻¹ * ∑ ω : Fin m → Bool, |∑ i : Fin m, radSign (ω i)|) := by
    unfold expectedAbsDev
    rw [integral_unifBoolPi]
    simp_rw [habsDev_eq, ← Finset.mul_sum]
    ring
  refine ⟨Fin m → Bool, inferInstance, unifBoolPi m, inferInstance, μ, hμ_prob, Z,
    hZ_meas, hZ_indep, hZ_map, hZ_bd, ?_, ?_⟩
  · rw [hexp_eq]
    have hlow := radSum_abs_lower m hm
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (b - a) / (2 * (m : ℝ)))
    have halg : (b - a) / (2 * (m : ℝ)) * Real.sqrt ((m : ℝ) / 3) =
        (b - a) / (2 * Real.sqrt (3 * (m : ℝ))) := by
      have hsqrt_eq : Real.sqrt ((m : ℝ) / 3) / (m : ℝ) = (Real.sqrt (3 * (m : ℝ)))⁻¹ := by
        have hpos1 : 0 < Real.sqrt (3 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        rw [div_eq_iff (ne_of_gt hm_pos)]
        rw [eq_comm, mul_comm, ← div_eq_mul_inv, div_eq_iff (ne_of_gt hpos1)]
        rw [← Real.sqrt_mul (by positivity : 0 ≤ (m : ℝ) / 3)]
        have hsimp : (m : ℝ) / 3 * (3 * (m : ℝ)) = (m : ℝ) ^ 2 := by ring
        rw [hsimp, Real.sqrt_sq (le_of_lt hm_pos)]
      calc (b - a) / (2 * (m : ℝ)) * Real.sqrt ((m : ℝ) / 3)
          = ((b - a) / 2) * (Real.sqrt ((m : ℝ) / 3) / (m : ℝ)) := by ring
        _ = ((b - a) / 2) * (Real.sqrt (3 * (m : ℝ)))⁻¹ := by rw [hsqrt_eq]
        _ = (b - a) / (2 * Real.sqrt (3 * (m : ℝ))) := by ring
    linarith
  · intro hm1
    subst hm1
    have hES1 : expectedAbsDev (unifBoolPi 1) 1 Z μ = (b - a) / 2 := by
      rw [hexp_eq]
      have hterm : ∀ ω : Fin 1 → Bool, |∑ i : Fin 1, radSign (ω i)| = 1 := fun ω => by
        simp [radSign_abs]
      simp_rw [hterm]
      norm_num
    refine ⟨hES1, fun ε _hε0 hεlt => ?_⟩
    have hset_univ : {ω : Fin 1 → Bool | ε ≤ absDev 1 Z μ ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [habsDev_eq]
      simp only [Nat.cast_one, mul_one, Fin.sum_univ_one, radSign_abs, mul_one]
      exact le_of_lt hεlt
    rw [hset_univ, probReal_univ, hES1]
    unfold mcdiarmidBound
    refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) Real.exp_zero
    have hden : 0 < (b - a) ^ 2 := sq_pos_of_pos hba_pos
    have hsq : 0 < (ε - (b - a) / 2) ^ 2 := sq_pos_of_neg (by linarith)
    have hnum : -(2 * ((1 : ℕ) : ℝ) * (ε - (b - a) / 2) ^ 2) < 0 := by
      simp only [Nat.cast_one]
      nlinarith
    exact div_neg_of_neg_of_pos hnum hden

/-! ### Section 3: McDiarmid sub-Gaussian MGF bound via induction on dimension -/

private lemma ae_pi_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) (k : ℕ) :
    ∀ᵐ z ∂Measure.pi (fun _ : Fin k => μ), ∀ j : Fin k, z j ∈ Set.Icc a b := by
  rw [ae_all_iff]
  intro j
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin k => μ) j
  have hmap : Measure.map (fun z : Fin k → ℝ => z j) (Measure.pi (fun _ : Fin k => μ)) = μ :=
    hmp.map_eq
  rw [← hmap] at hμ
  exact (ae_map_iff (measurable_pi_apply j).aemeasurable measurableSet_Icc).mp hμ

private lemma bounded_diff_dist_le {a b c : ℝ} (hab : a ≤ b) :
    ∀ (k : ℕ) (f : (Fin k → ℝ) → ℝ),
      (∀ (i : Fin k) (x y : Fin k → ℝ),
        (∀ j, x j ∈ Set.Icc a b) → (∀ j, y j ∈ Set.Icc a b) →
        (∀ j ≠ i, x j = y j) → |f x - f y| ≤ c) →
      ∀ z : Fin k → ℝ, (∀ j, z j ∈ Set.Icc a b) →
        |f z - f (fun _ => a)| ≤ (k : ℝ) * c := by
  intro k
  induction k with
  | zero =>
    intro f _ z _
    have hz : z = fun _ => a := Subsingleton.elim _ _
    simp [hz]
  | succ n ih =>
    intro f hdiff z hz
    let z0 : Fin (n + 1) → ℝ := Function.update z 0 a
    have hz0 : ∀ j, z0 j ∈ Set.Icc a b := by
      intro j
      by_cases hj : j = 0
      · subst hj; simp [z0, hab]
      · simp [z0, hj, hz j]
    have hstep1 : |f z - f z0| ≤ c := by
      refine hdiff 0 z z0 hz hz0 ?_
      intro j hj
      simp [z0, hj]
    let f' : (Fin n → ℝ) → ℝ := fun y => f (Fin.cons a y)
    have hdiff' : ∀ (i : Fin n) (x y : Fin n → ℝ),
        (∀ j, x j ∈ Set.Icc a b) → (∀ j, y j ∈ Set.Icc a b) →
        (∀ j ≠ i, x j = y j) → |f' x - f' y| ≤ c := by
      intro i x y hx hy hxy
      refine hdiff i.succ (Fin.cons a x) (Fin.cons a y) ?_ ?_ ?_
      · intro j; refine Fin.cases ?_ (fun r => by simpa using hx r) j; simp [hab]
      · intro j; refine Fin.cases ?_ (fun r => by simpa using hy r) j; simp [hab]
      · intro j hj
        revert hj
        refine Fin.cases (fun _ => by simp) (fun r hj => ?_) j
        have hri : r ≠ i := fun h => hj (congrArg Fin.succ h)
        simpa using hxy r hri
    have hz0_eq : z0 = Fin.cons a (Fin.tail z) := by
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [z0]
      · intro r; simp [z0, Fin.tail]
    have ha_eq : (fun _ : Fin (n + 1) => a) = Fin.cons a (fun _ : Fin n => a) := by
      funext j
      refine Fin.cases ?_ ?_ j <;> simp
    have hstep2 : |f z0 - f (fun _ => a)| ≤ (n : ℝ) * c := by
      rw [hz0_eq, ha_eq]
      exact ih f' hdiff' (Fin.tail z) (fun j => hz j.succ)
    have htri : |f z - f (fun _ => a)| ≤ |f z - f z0| + |f z0 - f (fun _ => a)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (f z - f z0) (f z0 - f (fun _ => a))
    push_cast
    linarith

private lemma mcdiarmid_hasSubgaussianMGF {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hμ : ∀ᵐ x ∂μ, x ∈ Set.Icc a b) :
    ∀ (k : ℕ) (f : (Fin k → ℝ) → ℝ),
      Measurable f →
      (∀ (i : Fin k) (x y : Fin k → ℝ),
        (∀ j, x j ∈ Set.Icc a b) → (∀ j, y j ∈ Set.Icc a b) →
        (∀ j ≠ i, x j = y j) → |f x - f y| ≤ c) →
      HasSubgaussianMGF (fun z => f z - ∫ w, f w ∂Measure.pi (fun _ : Fin k => μ))
        ((k : NNReal) * (Real.toNNReal (c / 2)) ^ 2) (Measure.pi (fun _ : Fin k => μ)) := by
  intro k
  induction k with
  | zero =>
    intro f _ _
    have hconst : ∀ z : Fin 0 → ℝ, f z = f (fun _ => a) := fun z =>
      congrArg f (Subsingleton.elim _ _)
    have hint : ∫ w : Fin 0 → ℝ, f w ∂Measure.pi (fun _ : Fin 0 => μ) = f (fun _ => a) := by
      simp_rw [hconst]
      simp
    have hzero : (fun z : Fin 0 → ℝ => f z - ∫ w, f w ∂Measure.pi (fun _ : Fin 0 => μ)) =
        fun _ => 0 := by
      funext z
      rw [hconst z, hint, sub_self]
    rw [hzero, Nat.cast_zero, zero_mul]
    exact HasSubgaussianMGF.fun_zero
  | succ n ih =>
    intro f hf_meas hdiff
    set πn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => μ)
    set π1 : Measure (Fin (n + 1) → ℝ) := Measure.pi (fun _ : Fin (n + 1) => μ)
    set E : ℝ := ∫ w, f w ∂π1
    set v0 : NNReal := (Real.toNNReal (c / 2)) ^ 2
    have hπ1_ae : ∀ᵐ z ∂π1, ∀ j : Fin (n + 1), z j ∈ Set.Icc a b := ae_pi_mem_Icc hμ (n + 1)
    have hπn_ae : ∀ᵐ y ∂πn, ∀ j : Fin n, y j ∈ Set.Icc a b := ae_pi_mem_Icc hμ n
    have hf_ae_bd : ∀ᵐ z ∂π1, f z ∈
        Set.Icc (f (fun _ => a) - ((n + 1 : ℕ) : ℝ) * c)
                (f (fun _ => a) + ((n + 1 : ℕ) : ℝ) * c) := by
      filter_upwards [hπ1_ae] with z hz
      have hdist := bounded_diff_dist_le hab (n + 1) f hdiff z hz
      rw [abs_sub_le_iff] at hdist
      exact ⟨by linarith, by linarith⟩
    have hf_int : Integrable f π1 :=
      Integrable.of_mem_Icc _ _ hf_meas.aemeasurable hf_ae_bd
    have hexp_int : ∀ t : ℝ, Integrable (fun z => Real.exp (t * (f z - E))) π1 := by
      intro t
      have hbd : ∀ᵐ z ∂π1, f z - E ∈
          Set.Icc (f (fun _ => a) - ((n + 1 : ℕ) : ℝ) * c - E)
                  (f (fun _ => a) + ((n + 1 : ℕ) : ℝ) * c - E) := by
        filter_upwards [hf_ae_bd] with z hz
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact integrable_exp_mul_of_mem_Icc (hf_meas.sub_const E).aemeasurable hbd
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e π1 (μ.prod πn) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hmp_symm : MeasurePreserving e.symm (μ.prod πn) π1 := hmp.symm e
    have he_symm_eq : ∀ (x : ℝ) (y : Fin n → ℝ), e.symm (x, y) = Fin.cons x y := by
      intro x y
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [e]
      · intro r; simp [e]
    let Fp : ℝ × (Fin n → ℝ) → ℝ := fun p => f (e.symm p)
    have hFp_meas : Measurable Fp := hf_meas.comp e.symm.measurable
    have hFp_int : Integrable Fp (μ.prod πn) :=
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf_int
    let g : ℝ → ℝ := fun x => ∫ y, Fp (x, y) ∂πn
    have hg_meas : Measurable g := hFp_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hg_int_eq : ∫ x, g x ∂μ = E := by
      have h1 : E = ∫ p, Fp p ∂(μ.prod πn) :=
        (hmp_symm.integral_comp e.symm.measurableEmbedding f).symm
      rw [h1, MeasureTheory.integral_prod Fp hFp_int]
    have hg_diff : ∀ x1 ∈ Set.Icc a b, ∀ x2 ∈ Set.Icc a b, |g x1 - g x2| ≤ c := by
      intro x1 hx1 x2 hx2
      have hslice_int : ∀ x ∈ Set.Icc a b, Integrable (fun y => Fp (x, y)) πn := by
        intro x hx
        have hbd : ∀ᵐ y ∂πn, Fp (x, y) ∈
            Set.Icc (f (fun _ => a) - ((n + 1 : ℕ) : ℝ) * c)
                    (f (fun _ => a) + ((n + 1 : ℕ) : ℝ) * c) := by
          filter_upwards [hπn_ae] with y hy
          have hxy : ∀ j : Fin (n + 1), e.symm (x, y) j ∈ Set.Icc a b := by
            rw [he_symm_eq]
            intro j
            refine Fin.cases ?_ (fun r => by simpa using hy r) j
            simpa using hx
          have hdist := bounded_diff_dist_le hab (n + 1) f hdiff (e.symm (x, y)) hxy
          rw [abs_sub_le_iff] at hdist
          exact ⟨by linarith, by linarith⟩
        exact Integrable.of_mem_Icc _ _
          (hFp_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable hbd
      have hsub_eq : g x1 - g x2 = ∫ y, (Fp (x1, y) - Fp (x2, y)) ∂πn :=
        (integral_sub (hslice_int x1 hx1) (hslice_int x2 hx2)).symm
      rw [hsub_eq]
      calc |∫ y, (Fp (x1, y) - Fp (x2, y)) ∂πn|
          ≤ ∫ y, |Fp (x1, y) - Fp (x2, y)| ∂πn := abs_integral_le_integral_abs
        _ ≤ ∫ _y, c ∂πn := by
            refine integral_mono_ae ((hslice_int x1 hx1).sub (hslice_int x2 hx2)).abs
              (integrable_const c) ?_
            filter_upwards [hπn_ae] with y hy
            have h1 : ∀ j : Fin (n + 1), e.symm (x1, y) j ∈ Set.Icc a b := by
              rw [he_symm_eq]
              intro j
              refine Fin.cases ?_ (fun r => by simpa using hy r) j
              simpa using hx1
            have h2 : ∀ j : Fin (n + 1), e.symm (x2, y) j ∈ Set.Icc a b := by
              rw [he_symm_eq]
              intro j
              refine Fin.cases ?_ (fun r => by simpa using hy r) j
              simpa using hx2
            refine hdiff 0 (e.symm (x1, y)) (e.symm (x2, y)) h1 h2 ?_
            intro j hj
            rw [he_symm_eq, he_symm_eq]
            revert hj
            refine Fin.cases ?_ (fun r _ => by simp) j
            intro hj
            exact (hj rfl).elim
        _ = c := by simp
    let L : ℝ := sInf (g '' Set.Icc a b)
    have himg_ne : (g '' Set.Icc a b).Nonempty := ⟨g a, a, ⟨le_refl a, hab⟩, rfl⟩
    have himg_bdd : BddBelow (g '' Set.Icc a b) := by
      refine ⟨g a - c, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h := hg_diff x hx a ⟨le_refl a, hab⟩
      rw [abs_sub_le_iff] at h
      linarith
    have hg_Icc : ∀ x ∈ Set.Icc a b, g x ∈ Set.Icc L (L + c) := by
      intro x hx
      refine ⟨csInf_le himg_bdd ⟨x, hx, rfl⟩, ?_⟩
      have hle : g x - c ≤ L := by
        refine le_csInf himg_ne ?_
        rintro _ ⟨x', hx', rfl⟩
        have h := hg_diff x hx x' hx'
        rw [abs_sub_le_iff] at h
        linarith
      linarith
    have hg_ae_Icc : ∀ᵐ x ∂μ, g x ∈ Set.Icc L (L + c) := by
      filter_upwards [hμ] with x hx using hg_Icc x hx
    have hg_subG : HasSubgaussianMGF (fun x => g x - E) v0 μ := by
      have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hg_meas.aemeasurable hg_ae_Icc
      rw [hg_int_eq] at h
      have hv : (‖L + c - L‖₊ / 2) ^ 2 = v0 := by
        apply Subtype.ext
        change (((‖L + c - L‖₊ / 2) ^ 2 : NNReal) : ℝ) = ((v0 : NNReal) : ℝ)
        dsimp only [v0]
        rw [sq, sq, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat,
          coe_nnnorm, add_sub_cancel_left, Real.norm_of_nonneg hc,
          Real.coe_toNNReal _ (by linarith)]
      rwa [hv] at h
    refine ⟨hexp_int, fun t => ?_⟩
    have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) => Real.exp (t * (Fp p - E))) (μ.prod πn) :=
      (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hexp_int t)
    have hmgf_eq : mgf (fun z => f z - E) π1 t =
        ∫ x, (∫ y, Real.exp (t * (Fp (x, y) - E)) ∂πn) ∂μ := by
      unfold mgf
      have h1 : ∫ z, Real.exp (t * (f z - E)) ∂π1 =
          ∫ p, Real.exp (t * (Fp p - E)) ∂(μ.prod πn) :=
        (hmp_symm.integral_comp e.symm.measurableEmbedding
          (fun z => Real.exp (t * (f z - E)))).symm
      rw [h1]
      exact MeasureTheory.integral_prod (fun p => Real.exp (t * (Fp p - E))) hprod_int
    rw [hmgf_eq]
    have hinner_le : ∀ᵐ x ∂μ,
        ∫ y, Real.exp (t * (Fp (x, y) - E)) ∂πn ≤
        Real.exp (t * (g x - E)) * Real.exp ((((n : NNReal) * v0 : NNReal) : ℝ) * t ^ 2 / 2) := by
      filter_upwards [hμ] with x hx
      have hslice_meas : Measurable (fun y : Fin n → ℝ => Fp (x, y)) :=
        hFp_meas.comp (measurable_const.prodMk measurable_id)
      have hslice_diff : ∀ (i : Fin n) (y1 y2 : Fin n → ℝ),
          (∀ j, y1 j ∈ Set.Icc a b) → (∀ j, y2 j ∈ Set.Icc a b) →
          (∀ j ≠ i, y1 j = y2 j) → |Fp (x, y1) - Fp (x, y2)| ≤ c := by
        intro i y1 y2 hy1 hy2 hy12
        refine hdiff i.succ (e.symm (x, y1)) (e.symm (x, y2)) ?_ ?_ ?_
        · rw [he_symm_eq]; intro j; refine Fin.cases (by simpa using hx) (fun r => by simpa using hy1 r) j
        · rw [he_symm_eq]; intro j; refine Fin.cases (by simpa using hx) (fun r => by simpa using hy2 r) j
        · intro j hj
          rw [he_symm_eq, he_symm_eq]
          revert hj
          refine Fin.cases (fun _ => by simp) (fun r hj => ?_) j
          have hri : r ≠ i := fun h => hj (congrArg Fin.succ h)
          simpa using hy12 r hri
      have hih := ih (fun y => Fp (x, y)) hslice_meas hslice_diff
      have hmgf_slice : ∫ y, Real.exp (t * (Fp (x, y) - g x)) ∂πn ≤
          Real.exp ((((n : NNReal) * v0 : NNReal) : ℝ) * t ^ 2 / 2) := hih.mgf_le t
      have hfact : ∀ y : Fin n → ℝ,
          Real.exp (t * (Fp (x, y) - E)) =
          Real.exp (t * (g x - E)) * Real.exp (t * (Fp (x, y) - g x)) := by
        intro y
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [hfact, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hmgf_slice (le_of_lt (Real.exp_pos _))
    calc ∫ x, (∫ y, Real.exp (t * (Fp (x, y) - E)) ∂πn) ∂μ
        ≤ ∫ x, Real.exp (t * (g x - E)) * Real.exp ((((n : NNReal) * v0 : NNReal) : ℝ) * t ^ 2 / 2) ∂μ :=
          integral_mono_ae hprod_int.integral_prod_left
            ((hg_subG.integrable_exp_mul t).mul_const _) hinner_le
      _ = (∫ x, Real.exp (t * (g x - E)) ∂μ) * Real.exp ((((n : NNReal) * v0 : NNReal) : ℝ) * t ^ 2 / 2) :=
          integral_mul_const _ _
      _ ≤ Real.exp ((v0 : ℝ) * t ^ 2 / 2) * Real.exp ((((n : NNReal) * v0 : NNReal) : ℝ) * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (hg_subG.mgf_le t) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (((((n + 1 : ℕ) : NNReal) * v0 : NNReal) : ℝ) * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast,
            Nat.cast_add, Nat.cast_one]
          ring

/-! ### Section 4: Universal E[S] bounds, Hoeffding, and McDiarmid (Part 4) -/

private lemma part4 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (hm : 0 < m)
    (Z : Fin m → Ω → ℝ) (a b : ℝ)
    (hab : a < b) (hmeas : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hmap : ∀ i, Measure.map (Z i) P = μ) (hbd : ∀ i ω, Z i ω ∈ Set.Icc a b) :
    0 ≤ expectedAbsDev P m Z μ ∧
    expectedAbsDev P m Z μ ≤ Real.sqrt (variance (Z ⟨0, hm⟩) P / (m : ℝ)) ∧
    expectedAbsDev P m Z μ ≤ (b - a) / (2 * Real.sqrt (m : ℝ)) ∧
    (∀ ε : ℝ, 0 ≤ ε →
      P.real {ω | ε ≤ (∫ x : ℝ, x ∂μ) - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω} ≤
        hoeffdingOneSided m a b ε ∧
      P.real {ω | ε ≤ absDev m Z μ ω} ≤ hoeffdingTwoSided m a b ε) ∧
    (∀ ε : ℝ, expectedAbsDev P m Z μ ≤ ε →
      P.real {ω | ε ≤ absDev m Z μ ω} ≤
        mcdiarmidBound m a b (expectedAbsDev P m Z μ) ε) := by
  set mean : ℝ := ∫ x : ℝ, x ∂μ
  set D : Ω → ℝ := fun ω => (m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - mean
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hZ_int_eq : ∀ i : Fin m, ∫ ω, Z i ω ∂P = mean := by
    intro i
    change ∫ ω, id (Z i ω) ∂P = ∫ x : ℝ, id x ∂μ
    rw [← hmap i, integral_map (hmeas i).aemeasurable measurable_id.aestronglyMeasurable]
  have hZ_memLp : ∀ i : Fin m, MemLp (Z i) 2 P := fun i =>
    memLp_of_bounded (ae_of_all P (hbd i)) (hmeas i).aestronglyMeasurable 2
  have hZ_var_eq : ∀ i : Fin m, variance (Z i) P = variance (Z ⟨0, hm⟩) P := by
    intro i
    rw [← variance_id_map (hmeas i).aemeasurable, ← variance_id_map (hmeas ⟨0, hm⟩).aemeasurable,
      hmap i, hmap ⟨0, hm⟩]
  have hD_meas : Measurable D :=
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => hmeas i)).sub measurable_const
  have hD_memLp : MemLp D 2 P := by
    have hsum : MemLp (fun ω => ∑ i : Fin m, Z i ω) 2 P := by
      have h := memLp_finsetSum (Finset.univ : Finset (Fin m)) (fun i _ => hZ_memLp i)
      simpa [Finset.sum_apply] using h
    exact (hsum.const_mul (m : ℝ)⁻¹).sub (memLp_const mean)
  have habsD_memLp : MemLp (fun ω => |D ω|) 2 P := hD_memLp.abs
  have hD_mean : ∫ ω, D ω ∂P = 0 := by
    have hsum_int : Integrable (fun ω => ∑ i : Fin m, Z i ω) P :=
      integrable_finsetSum _ fun i _ => (hZ_memLp i).integrable one_le_two
    calc ∫ ω, D ω ∂P
        = (m : ℝ)⁻¹ * (∫ ω, ∑ i : Fin m, Z i ω ∂P) - ∫ _ω, mean ∂P := by
            rw [integral_sub (hsum_int.const_mul _) (integrable_const _), integral_const_mul]
      _ = (m : ℝ)⁻¹ * (∑ i : Fin m, ∫ ω, Z i ω ∂P) - mean := by
            rw [integral_finsetSum _ fun i _ => (hZ_memLp i).integrable one_le_two]
            simp
      _ = (m : ℝ)⁻¹ * ((m : ℝ) * mean) - mean := by
            simp_rw [hZ_int_eq]
            simp
      _ = 0 := by field_simp [hm0]; ring
  have hvar_D : variance D P = variance (Z ⟨0, hm⟩) P / (m : ℝ) := by
    have h1 : variance D P = variance (fun ω => (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω) P :=
      variance_sub_const (measurable_const.mul (Finset.measurable_sum _ fun i _ => hmeas i)).aestronglyMeasurable mean
    rw [h1, variance_const_mul]
    have hsum_eq : (fun ω => ∑ i : Fin m, Z i ω) = ∑ i : Fin m, Z i := by
      funext ω; simp [Finset.sum_apply]
    rw [hsum_eq, IndepFun.variance_sum (fun i _ => hZ_memLp i)
      (fun i _ j _ hij => hindep.indepFun hij)]
    simp_rw [hZ_var_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
  have hES_nonneg : 0 ≤ expectedAbsDev P m Z μ :=
    integral_nonneg fun ω => abs_nonneg _
  have hES_le_var : expectedAbsDev P m Z μ ≤ Real.sqrt (variance (Z ⟨0, hm⟩) P / (m : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    have hvar_abs_nn : 0 ≤ variance (fun ω => |D ω|) P := variance_nonneg _ _
    have hvar_abs_eq : variance (fun ω => |D ω|) P =
        (∫ ω, |D ω| ^ 2 ∂P) - (∫ ω, |D ω| ∂P) ^ 2 := by
      simpa using variance_eq_sub habsD_memLp
    have hsq_le : (expectedAbsDev P m Z μ) ^ 2 ≤ ∫ ω, D ω ^ 2 ∂P := by
      have hsq_abs : (fun ω => |D ω| ^ 2) = (fun ω => D ω ^ 2) := by
        funext ω; exact sq_abs (D ω)
      change (∫ ω, |D ω| ∂P) ^ 2 ≤ ∫ ω, D ω ^ 2 ∂P
      rw [← hsq_abs]
      linarith
    have hD_sq : ∫ ω, D ω ^ 2 ∂P = variance D P := by
      have h := variance_eq_sub hD_memLp
      simp only [Pi.pow_apply] at h
      rw [hD_mean] at h
      linarith
    rw [hD_sq, hvar_D] at hsq_le
    exact hsq_le
  have hES_le_pop : expectedAbsDev P m Z μ ≤ (b - a) / (2 * Real.sqrt (m : ℝ)) := by
    refine le_trans hES_le_var ?_
    have hpop : variance (Z ⟨0, hm⟩) P ≤ ((b - a) / 2) ^ 2 :=
      variance_le_sq_of_bounded (ae_of_all P (hbd ⟨0, hm⟩)) (hmeas ⟨0, hm⟩).aemeasurable
    have hdiv : variance (Z ⟨0, hm⟩) P / (m : ℝ) ≤ ((b - a) / (2 * Real.sqrt (m : ℝ))) ^ 2 := by
      have hrhs : ((b - a) / (2 * Real.sqrt (m : ℝ))) ^ 2 = ((b - a) / 2) ^ 2 / (m : ℝ) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
        ring
      rw [hrhs]
      exact div_le_div_of_nonneg_right hpop (le_of_lt hm_pos)
    calc Real.sqrt (variance (Z ⟨0, hm⟩) P / (m : ℝ))
        ≤ Real.sqrt (((b - a) / (2 * Real.sqrt (m : ℝ))) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = (b - a) / (2 * Real.sqrt (m : ℝ)) := Real.sqrt_sq (by positivity)
  have hhoeff : ∀ ε : ℝ, 0 ≤ ε →
      P.real {ω | ε ≤ mean - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω} ≤ hoeffdingOneSided m a b ε ∧
      P.real {ω | ε ≤ absDev m Z μ ω} ≤ hoeffdingTwoSided m a b ε := by
    intro ε hε
    set c : NNReal := (‖b - a‖₊ / 2) ^ 2
    have hc_coe : (c : ℝ) = (b - a) ^ 2 / 4 := by
      simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm,
        Real.norm_of_nonneg (le_of_lt hba_pos)]
      ring
    have hsub_pos : ∀ i : Fin m, HasSubgaussianMGF (fun ω => Z i ω - mean) c P := by
      intro i
      have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas i).aemeasurable
        (ae_of_all P (hbd i))
      rwa [hZ_int_eq i] at h
    have hsub_neg : ∀ i : Fin m, HasSubgaussianMGF (fun ω => mean - Z i ω) c P := by
      intro i
      have h := (hsub_pos i).neg
      have heq : -(fun ω => Z i ω - mean) = (fun ω => mean - Z i ω) := by
        funext ω; simp [neg_sub]
      rwa [heq] at h
    have hind_pos : iIndepFun (fun i ω => Z i ω - mean) P :=
      hindep.comp (fun _ x => x - mean) (fun _ => measurable_id.sub measurable_const)
    have hind_neg : iIndepFun (fun i ω => mean - Z i ω) P :=
      hindep.comp (fun _ x => mean - x) (fun _ => measurable_const.sub measurable_id)
    have hexp_eq :
        Real.exp (-((m : ℝ) * ε) ^ 2 / (2 * ∑ _i : Fin m, (c : ℝ))) =
        hoeffdingOneSided m a b ε := by
      unfold hoeffdingOneSided
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc_coe]
      field_simp [hm0, ne_of_gt hba_pos]
      ring
    have htail_neg : P.real {ω | ε ≤ mean - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω} ≤
        hoeffdingOneSided m a b ε := by
      have hset : {ω | ε ≤ mean - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω} =
          {ω | (m : ℝ) * ε ≤ ∑ i : Fin m, (mean - Z i ω)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        constructor
        · intro h
          have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hm_pos)
          have hsimp : (m : ℝ) * (mean - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω) =
              (m : ℝ) * mean - ∑ i : Fin m, Z i ω := by field_simp [hm0]
          linarith
        · intro h
          have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt hm_pos))
          have h1 : (m : ℝ)⁻¹ * ((m : ℝ) * ε) = ε := by field_simp [hm0]
          have h2 : (m : ℝ)⁻¹ * ((m : ℝ) * mean - ∑ i : Fin m, Z i ω) =
              mean - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω := by field_simp [hm0]
          linarith
      rw [hset]
      have hb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_neg (s := Finset.univ)
        (fun i _ => hsub_neg i) (mul_nonneg (le_of_lt hm_pos) hε)
      simp only [NNReal.coe_sum] at hb
      rwa [hexp_eq] at hb
    have htail_pos : P.real {ω | ε ≤ (m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - mean} ≤
        hoeffdingOneSided m a b ε := by
      have hset : {ω | ε ≤ (m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - mean} =
          {ω | (m : ℝ) * ε ≤ ∑ i : Fin m, (Z i ω - mean)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        constructor
        · intro h
          have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hm_pos)
          have hsimp : (m : ℝ) * ((m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - mean) =
              (∑ i : Fin m, Z i ω) - (m : ℝ) * mean := by field_simp [hm0]
          linarith
        · intro h
          have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt hm_pos))
          have h1 : (m : ℝ)⁻¹ * ((m : ℝ) * ε) = ε := by field_simp [hm0]
          have h2 : (m : ℝ)⁻¹ * ((∑ i : Fin m, Z i ω) - (m : ℝ) * mean) =
              (m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - mean := by field_simp [hm0]
          linarith
      rw [hset]
      have hb := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind_pos (s := Finset.univ)
        (fun i _ => hsub_pos i) (mul_nonneg (le_of_lt hm_pos) hε)
      simp only [NNReal.coe_sum] at hb
      rwa [hexp_eq] at hb
    refine ⟨htail_neg, ?_⟩
    have hsub : {ω | ε ≤ absDev m Z μ ω} ⊆
        {ω | ε ≤ (m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - mean} ∪
        {ω | ε ≤ mean - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union, absDev] at hω ⊢
      rcases le_abs.mp hω with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    calc P.real {ω | ε ≤ absDev m Z μ ω}
        ≤ P.real ({ω | ε ≤ (m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - mean} ∪
            {ω | ε ≤ mean - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω}) := measureReal_mono hsub
      _ ≤ P.real {ω | ε ≤ (m : ℝ)⁻¹ * (∑ i : Fin m, Z i ω) - mean} +
            P.real {ω | ε ≤ mean - (m : ℝ)⁻¹ * ∑ i : Fin m, Z i ω} := measureReal_union_le _ _
      _ ≤ hoeffdingOneSided m a b ε + hoeffdingOneSided m a b ε := add_le_add htail_pos htail_neg
      _ = hoeffdingTwoSided m a b ε := by unfold hoeffdingOneSided hoeffdingTwoSided; ring
  have hmcd : ∀ ε : ℝ, expectedAbsDev P m Z μ ≤ ε →
      P.real {ω | ε ≤ absDev m Z μ ω} ≤ mcdiarmidBound m a b (expectedAbsDev P m Z μ) ε := by
    intro ε hε
    let Φ : Ω → (Fin m → ℝ) := fun ω i => Z i ω
    have hΦ_meas : Measurable Φ := measurable_pi_lambda _ hmeas
    have hπ_eq : Measure.map Φ P = Measure.pi (fun _ : Fin m => μ) := by
      have h := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
        (fun i => (hmeas i).aemeasurable)).mp hindep
      simp_rw [hmap] at h
      exact h
    let F : (Fin m → ℝ) → ℝ := fun z => |(m : ℝ)⁻¹ * (∑ i : Fin m, z i) - mean|
    have hF_meas : Measurable F :=
      ((measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).sub
        measurable_const).abs
    have hES_eq : expectedAbsDev P m Z μ = ∫ z, F z ∂Measure.pi (fun _ : Fin m => μ) := by
      rw [← hπ_eq, integral_map hΦ_meas.aemeasurable hF_meas.aestronglyMeasurable]
      rfl
    have hμ_ae : ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
      rw [← hmap ⟨0, hm⟩]
      exact (ae_map_iff (hmeas ⟨0, hm⟩).aemeasurable measurableSet_Icc).mpr
        (ae_of_all P (hbd ⟨0, hm⟩))
    have hF_diff : ∀ (i : Fin m) (x y : Fin m → ℝ),
        (∀ j, x j ∈ Set.Icc a b) → (∀ j, y j ∈ Set.Icc a b) →
        (∀ j ≠ i, x j = y j) → |F x - F y| ≤ (b - a) / (m : ℝ) := by
      intro i x y hx hy hxy
      have hsub_sum : ∑ j : Fin m, x j - ∑ j : Fin m, y j = x i - y i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_single i (fun j _ hji => by simp [hxy j hji]) (fun hi => (hi (Finset.mem_univ i)).elim)
      calc |F x - F y|
          ≤ |((m : ℝ)⁻¹ * (∑ j : Fin m, x j) - mean) -
              ((m : ℝ)⁻¹ * (∑ j : Fin m, y j) - mean)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |(m : ℝ)⁻¹ * (∑ j : Fin m, x j - ∑ j : Fin m, y j)| := by congr 1; ring
        _ = (m : ℝ)⁻¹ * |x i - y i| := by
            rw [hsub_sum, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
        _ ≤ (m : ℝ)⁻¹ * (b - a) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hm_pos))
            rw [abs_sub_le_iff]
            exact ⟨by linarith [(hx i).2, (hy i).1], by linarith [(hy i).2, (hx i).1]⟩
        _ = (b - a) / (m : ℝ) := by ring
    have hsubF := mcdiarmid_hasSubgaussianMGF (le_of_lt hab) (by positivity : 0 ≤ (b - a) / (m : ℝ))
      hμ_ae m F hF_meas hF_diff
    have hprob_eq : P.real {ω | ε ≤ absDev m Z μ ω} =
        (Measure.pi (fun _ : Fin m => μ)).real {z | ε - expectedAbsDev P m Z μ ≤ F z - ∫ w, F w ∂Measure.pi (fun _ : Fin m => μ)} := by
      have hset : {z : Fin m → ℝ | ε - expectedAbsDev P m Z μ ≤ F z - ∫ w, F w ∂Measure.pi (fun _ : Fin m => μ)} =
          {z : Fin m → ℝ | ε ≤ F z} := by
        ext z
        change (ε - expectedAbsDev P m Z μ ≤ F z - ∫ w, F w ∂Measure.pi (fun _ : Fin m => μ)) ↔ (ε ≤ F z)
        rw [← hES_eq]
        constructor <;> intro h <;> linarith
      rw [hset, ← hπ_eq]
      have hmset : MeasurableSet {z : Fin m → ℝ | ε ≤ F z} :=
        measurableSet_le measurable_const hF_meas
      simp only [Measure.real]
      rw [Measure.map_apply hΦ_meas hmset]
      rfl
    rw [hprob_eq]
    have htail := hsubF.measure_ge_le (sub_nonneg.mpr hε)
    refine le_trans htail ?_
    apply le_of_eq
    unfold mcdiarmidBound
    congr 1
    have hcoe : ((((m : NNReal) * (Real.toNNReal ((b - a) / (m : ℝ) / 2)) ^ 2) : NNReal) : ℝ) =
        (b - a) ^ 2 / (4 * (m : ℝ)) := by
      rw [NNReal.coe_mul, NNReal.coe_natCast, sq, NNReal.coe_mul,
        Real.coe_toNNReal _ (by positivity)]
      field_simp [hm0]
      ring
    rw [hcoe]
    field_simp [hm0, ne_of_gt hba_pos]
    ring
  exact ⟨hES_nonneg, hES_le_var, hES_le_pop, hhoeff, hmcd⟩

/-! ### Section 5: Exact crossover threshold algebra (Part 6) -/

private lemma part6 (m : ℕ) (a b ES : ℝ) (hm : 0 < m) (hab : a < b)
    (hES : 0 < ES) (hES_ub : ES ≤ (b - a) / (2 * Real.sqrt (m : ℝ))) :
    let ε_crit := ES / 2 + (b - a) ^ 2 * Real.log 2 / (4 * (m : ℝ) * ES)
    ES < ε_crit ∧
    (∀ ε : ℝ, ES ≤ ε → ε < ε_crit →
      mcdiarmidBound m a b ES ε < hoeffdingTwoSided m a b ε) ∧
    mcdiarmidBound m a b ES ε_crit = hoeffdingTwoSided m a b ε_crit ∧
    (∀ ε : ℝ, ε_crit < ε →
      hoeffdingTwoSided m a b ε < mcdiarmidBound m a b ES ε) ∧
    (∀ ε : ℝ, ES ≤ ε →
      hoeffdingOneSided m a b ε < mcdiarmidBound m a b ES ε) := by
  intro ε_crit
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_sq_pos : 0 < (b - a) ^ 2 := sq_pos_of_pos hba_pos
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have h4mES2 : 4 * (m : ℝ) * ES ^ 2 ≤ (b - a) ^ 2 := by
    have h1 : 2 * Real.sqrt (m : ℝ) * ES ≤ b - a := by
      have hmul := mul_le_mul_of_nonneg_left hES_ub (by positivity : 0 ≤ 2 * Real.sqrt (m : ℝ))
      have hcancel : 2 * Real.sqrt (m : ℝ) * ((b - a) / (2 * Real.sqrt (m : ℝ))) = b - a := by
        field_simp [ne_of_gt hsqrt_pos]
      linarith
    have hpos0 : 0 ≤ 2 * Real.sqrt (m : ℝ) * ES := by positivity
    have hsq : (2 * Real.sqrt (m : ℝ) * ES) ^ 2 ≤ (b - a) ^ 2 := by nlinarith
    have hlhs : (2 * Real.sqrt (m : ℝ) * ES) ^ 2 = 4 * (m : ℝ) * ES ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]
      ring
    linarith
  have hES_lt : ES < ε_crit := by
    have hnum : 2 * (m : ℝ) * ES ^ 2 < (b - a) ^ 2 * Real.log 2 := by nlinarith
    have hden : 0 < 4 * (m : ℝ) * ES := by positivity
    have hdiv : ES / 2 < (b - a) ^ 2 * Real.log 2 / (4 * (m : ℝ) * ES) := by
      rw [lt_div_iff₀ hden]
      linarith
    dsimp only [ε_crit]
    linarith
  have htwo_exp : ∀ ε : ℝ,
      hoeffdingTwoSided m a b ε =
      Real.exp (Real.log 2 - 2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
    intro ε
    unfold hoeffdingTwoSided
    calc 2 * Real.exp (-(2 * (m : ℝ) * ε ^ 2) / (b - a) ^ 2)
        = Real.exp (Real.log 2) * Real.exp (-(2 * (m : ℝ) * ε ^ 2) / (b - a) ^ 2) := by
            rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ = Real.exp (Real.log 2 + -(2 * (m : ℝ) * ε ^ 2) / (b - a) ^ 2) := (Real.exp_add _ _).symm
      _ = Real.exp (Real.log 2 - 2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) := by congr 1; ring
  have hexp_diff : ∀ ε : ℝ,
      (-(2 * (m : ℝ) * (ε - ES) ^ 2) / (b - a) ^ 2) -
      (Real.log 2 - 2 * (m : ℝ) * ε ^ 2 / (b - a) ^ 2) =
      (4 * (m : ℝ) * ES / (b - a) ^ 2) * (ε - ε_crit) := by
    intro ε
    dsimp only [ε_crit]
    field_simp [ne_of_gt hba_pos, ne_of_gt hm_pos, ne_of_gt hES]
    ring
  have hslope_pos : 0 < 4 * (m : ℝ) * ES / (b - a) ^ 2 := by positivity
  refine ⟨hES_lt, ?_, ?_, ?_, ?_⟩
  · intro ε _hε1 hε2
    rw [htwo_exp]
    unfold mcdiarmidBound
    apply Real.exp_lt_exp.mpr
    have h := hexp_diff ε
    have hneg : (4 * (m : ℝ) * ES / (b - a) ^ 2) * (ε - ε_crit) < 0 :=
      mul_neg_of_pos_of_neg hslope_pos (sub_neg.mpr hε2)
    linarith
  · rw [htwo_exp]
    unfold mcdiarmidBound
    congr 1
    have h := hexp_diff ε_crit
    rw [sub_self, mul_zero] at h
    linarith
  · intro ε hε
    rw [htwo_exp]
    unfold mcdiarmidBound
    apply Real.exp_lt_exp.mpr
    have h := hexp_diff ε
    have hpos : 0 < (4 * (m : ℝ) * ES / (b - a) ^ 2) * (ε - ε_crit) :=
      mul_pos hslope_pos (sub_pos.mpr hε)
    linarith
  · intro ε hε
    unfold hoeffdingOneSided mcdiarmidBound
    apply Real.exp_lt_exp.mpr
    have hsq : (ε - ES) ^ 2 < ε ^ 2 := by nlinarith
    have hnum : -(2 * (m : ℝ) * ε ^ 2) < -(2 * (m : ℝ) * (ε - ES) ^ 2) := by nlinarith
    exact div_lt_div_of_pos_right hnum hba_sq_pos

end OMA.S_mo_198338_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_198338_c2.main := by
  exact ⟨OMA.S_mo_198338_c2_Proof.part1,
    OMA.S_mo_198338_c2_Proof.part2,
    OMA.S_mo_198338_c2_Proof.part3,
    OMA.S_mo_198338_c2_Proof.part4,
    OMA.S_mo_198338_c2_Proof.part5,
    OMA.S_mo_198338_c2_Proof.part6⟩
