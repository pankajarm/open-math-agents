import OMAStatements.S_mo_436256_c2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Real MeasureTheory Finset OMA.S_mo_436256_c2
variable {n : ℕ} {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : X →L[ℝ] E} {v : Y →L[ℝ] E} {p θ a b : ℝ} {F : Tree n} {M : ℕ → Fin n → E}

private lemma terminalAvg (F : Tree n) (x : Fin n → X) : average F F.depth x = x := by
  funext i
  have hs : univ.filter (fun j => F.label F.depth j = F.label F.depth i) = {i} := by
    ext j
    simp [F.terminal.eq_iff]
  simp only [average, hs, sum_singleton]
  exact inv_smul_smul₀ (F.pos i).ne' _

private lemma avgBound (h : HasBound X p a) (F : Tree n) (x : Fin n → X) :
    ∑ i, F.w i * ‖signed F (fun t => average F t x) i‖ ^ p ≤
      exp (p*a) * ∑ i, F.w i * ‖x i‖ ^ p := by
  have hM : Mart F (fun t => average F t x) := by
    intro t ht i
    simp only [terminalAvg]
  simpa only [terminalAvg] using h n F _ hM

private lemma splitSigned (h : Mart F M) {x : Fin n → X} {y : Fin n → Y}
    (hd : ∀ j, u (x j) + v (y j) = M F.depth j) (i : Fin n) :
    u (signed F (fun t => average F t x) i) +
      v (signed F (fun t => average F t y) i) = signed F M i := by
  have hxy : M F.depth = fun j => u (x j) + v (y j) := funext fun j => (hd j).symm
  have step (t : ℕ) (ht : t ≤ F.depth) :
      M t i = u (average F t x i) + v (average F t y i) := by
    rw [h t ht i, hxy]
    simp only [average, smul_add, sum_add_distrib, map_smul, map_sum]
  simp only [signed, map_add, map_sum, map_smul, map_sub]
  rw [add_add_add_comm, ← sum_add_distrib, step 0 (Nat.zero_le _), smul_add]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have hh := mem_range.mp ht
  rw [step (t+1) hh, step t hh.le, add_sub_add_comm, smul_add]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private lemma chargePos (p θ : ℝ) (z : X × Y) (s : ℝ) : 0 ≤ charge p θ z s :=
  add_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg (norm_nonneg _) _))
    (mul_nonneg (exp_pos _).le (rpow_nonneg (norm_nonneg _) _))

private lemma bdd (u : X →L[ℝ] E) (v : Y →L[ℝ] E) (p θ : ℝ) (x : E) (s : ℝ) :
    BddBelow (Set.range fun z : Split u v x => charge p θ z.val s) := by
  refine ⟨0,?_⟩
  rintro _ ⟨z,rfl⟩
  exact chargePos _ _ _ _

private lemma measurableK (u : X →L[ℝ] E) (v : Y →L[ℝ] E) (p θ : ℝ) (x : E) :
    Measurable (kernel u v p θ x) := by
  apply UpperSemicontinuous.measurable
  apply upperSemicontinuous_ciInf (f := fun z : Split u v x => charge p θ z.val)
    (bdd u v p θ x)
  intro z
  apply Continuous.upperSemicontinuous
  unfold charge
  exact ((continuous_const.mul continuous_id).rexp.mul continuous_const).add
    ((continuous_const.mul continuous_id).rexp.mul continuous_const)

private lemma nonnegK (u : X →L[ℝ] E) (v : Y →L[ℝ] E) (p θ : ℝ) (x : E) (s : ℝ) :
    0 ≤ kernel u v p θ x s := Real.iInf_nonneg fun _ => chargePos _ _ _ _

private lemma chooseNear {x : E} (h : Nonempty (Split u v x)) (p θ s : ℝ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ z : Split u v x, charge p θ z.val s < kernel u v p θ x s + δ :=
  exists_lt_of_ciInf_lt (lt_add_of_pos_right (kernel u v p θ x s) hδ)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
private lemma chargeSum (F : Tree n) (x : Fin n → X) (y : Fin n → Y) (p θ s : ℝ) :
    ∑ i, F.w i * charge p θ (x i,y i) s =
      exp (-θ*p*s) * (∑ i, F.w i * ‖x i‖ ^ p) +
      exp ((1-θ)*p*s) * ∑ i, F.w i * ‖y i‖ ^ p := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold charge
  ring

set_option maxHeartbeats 1000000 in
private lemma decompBound (ha : HasBound X p a) (hb : HasBound Y p b) (h : Mart F M)
    (θ s : ℝ) (x : Fin n → X) (y : Fin n → Y)
    (hd : ∀ j, u (x j) + v (y j) = M F.depth j) :
    ∑ i, F.w i * kernel u v p θ (signed F M i) s ≤
    exp (p*((1-θ)*a+θ*b)) * ∑ i, F.w i * charge p θ (x i, y i) (s+(b-a)) := by
  let X' := signed F (fun t => average F t x)
  let Y' := signed F (fun t => average F t y)
  let A := exp (-θ*p*s)
  let B := exp ((1-θ)*p*s)
  let C := exp (p*((1-θ)*a+θ*b))
  have eA : C * exp (-θ*p*(s+(b-a))) = A * exp (p*a) := by
    unfold C A
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have eB : C * exp ((1-θ)*p*(s+(b-a))) = B * exp (p*b) := by
    unfold C B
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  calc
    _ ≤ ∑ i, F.w i * charge p θ (X' i,Y' i) s := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (F.pos i).le
      exact ciInf_le (bdd u v p θ (signed F M i) s)
        ⟨(X' i, Y' i), splitSigned h hd i⟩
    _ ≤ _ := by
      rw [chargeSum, chargeSum, mul_add, ← mul_assoc, ← mul_assoc C, eA, eB,
        mul_assoc A, mul_assoc B]
      exact add_le_add (mul_le_mul_of_nonneg_left (avgBound ha F x) (exp_pos _).le)
        (mul_le_mul_of_nonneg_left (avgBound hb F y) (exp_pos _).le)

private lemma comparison (ha : HasBound X p a) (hb : HasBound Y p b) (h : Mart F M)
    (hm : ∀ i, Member u v p θ (M F.depth i)) (s : ℝ) :
    ∑ i, F.w i * kernel u v p θ (signed F M i) s ≤
      exp (p*((1-θ)*a+θ*b)) * ∑ i, F.w i * kernel u v p θ (M F.depth i) (s+(b-a)) := by
  let C := exp (p*((1-θ)*a+θ*b))
  have hC : 0 < C := exp_pos _
  apply le_of_forall_pos_le_add
  intro ε he
  let δ := ε / C
  have hd : 0 < δ := div_pos he hC
  choose z hz using fun i => chooseNear (hm i).1 p θ (s+(b-a)) hd
  apply (decompBound ha hb h θ s (fun i => (z i).val.1) (fun i => (z i).val.2)
    (u := u) (v := v) (fun i => (z i).property)).trans
  calc
    _ ≤ C * ∑ i, F.w i * (kernel u v p θ (M F.depth i) (s+(b-a)) + δ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hz i).le (F.pos i).le) hC.le
    _ = _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, F.prob, one_mul]
      rw [show C * δ = ε from mul_div_cancel₀ _ hC.ne']
      simp only [C, mul_add]

set_option maxHeartbeats 1400000 in
theorem OMA.solution : type_of% @OMA.S_mo_436256_c2.main := by
  intro X Y E _ _ _ _ _ _ _ _ u v _ _ p θ a b _ _ _ ha hb n F M h hm
  let C := exp (p*((1-θ)*a+θ*b))
  let Z := fun i => kernel u v p θ (M F.depth i)
  let T := fun i => kernel u v p θ (signed F M i)
  let U := fun s => ∑ i, F.w i * Z i s
  let V := fun s => ∑ i, F.w i * T i s
  let W := fun s => C * U (s+(b-a))
  have cmp : V ≤ W := comparison ha hb h hm
  have zInt (i) : Integrable (Z i) := (hm i).2
  have ui : Integrable U :=
    integrable_finsetSum univ (f := fun i s => F.w i * Z i s)
      (fun i _ => (zInt i).const_mul _)
  have wi : Integrable W := (ui.comp_add_right (b-a)).const_mul _
  have ti (i : Fin n) : Integrable (T i) := by
    apply (wi.const_mul (F.w i)⁻¹).mono_nonneg
    · exact (measurableK u v p θ _).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (nonnegK u v p θ _)
    · apply Filter.Eventually.of_forall
      intro s
      rw [le_inv_mul_iff₀ (F.pos i)]
      apply le_trans _ (cmp s)
      exact single_le_sum (f := fun j => F.w j * T j s)
        (fun j _ => mul_nonneg (F.pos j).le (nonnegK u v p θ _ _)) (mem_univ i)
  have vi : Integrable V :=
    integrable_finsetSum univ (f := fun i s => F.w i * T i s)
      (fun i _ => (ti i).const_mul _)
  refine ⟨?_,?_⟩
  · let z := fun i => Classical.choice (hm i).1
    let x := fun i => (z i).val.1
    let y := fun i => (z i).val.2
    intro i
    exact ⟨⟨⟨(signed F (fun t => average F t x) i, signed F (fun t => average F t y) i),
      splitSigned h (x := x) (y := y) (u := u) (v := v) (fun j => (z j).property) i⟩⟩,ti i⟩
  · have hh := integral_mono vi wi cmp
    change (∫ s, V s) ≤ ∫ s, C * U (s+(b-a)) at hh
    rw [integral_const_mul, integral_add_right_eq_self U (b-a)] at hh
    unfold V U at hh
    rw [integral_finsetSum univ (f := fun i s => F.w i * T i s)
      (fun i _ => (ti i).const_mul _),
      integral_finsetSum univ (f := fun i s => F.w i * Z i s)
      (fun i _ => (zInt i).const_mul _)] at hh
    simp only [integral_const_mul] at hh
    exact hh
