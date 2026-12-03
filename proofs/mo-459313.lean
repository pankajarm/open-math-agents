import OMAStatements.S_mo_459313
import Mathlib

open MeasureTheory in
theorem endpoint_diff459313 {n : ℕ} (σ : ℝ) (a b : OMA.S_mo_459313.Phase)
    (x : Fin (n + 1) → OMA.S_mo_459313.Phase) :
    OMA.S_mo_459313.endpoint σ (Pi.single 0 a + x) - OMA.S_mo_459313.endpoint σ (Pi.single 0 b + x)
      = (OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b) *
        OMA.S_mo_459313.direction (x 0) := by
  unfold OMA.S_mo_459313.endpoint
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hs : ∀ i : Fin n, ∀ c : OMA.S_mo_459313.Phase,
      ((Pi.single (0 : Fin (n + 1)) c + x : Fin (n + 1) → OMA.S_mo_459313.Phase) i.succ) =
        x i.succ := by
    intro i c
    rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), zero_add]
  simp only [hs, Pi.add_apply, Pi.single_eq_same]
  simp only [OMA.S_mo_459313.direction, AddCircle.toCircle_add, Circle.coe_mul]
  simp
  ring

open MeasureTheory in
theorem nearBoth_open459313 {n : ℕ} (σ ε : ℝ) :
    IsOpen (OMA.S_mo_459313.nearBoth (n := n) σ ε) := by
  have hc : ∀ s : ℝ, Continuous (fun x : Fin n → OMA.S_mo_459313.Phase =>
      OMA.S_mo_459313.endpoint s x) := by
    intro s
    unfold OMA.S_mo_459313.endpoint OMA.S_mo_459313.direction
    refine continuous_finsetSum _ fun i _ => ?_
    refine Continuous.smul (continuous_const (y := ((((i.val + 1 : ℕ) : ℝ) ^ (-s) : ℝ)))) ?_
    exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply i :
        Continuous fun p : Fin n → OMA.S_mo_459313.Phase => p i)))
  exact (isOpen_lt (hc σ).norm continuous_const).inter
    (isOpen_lt (hc (1 - σ)).norm continuous_const)

open MeasureTheory in
theorem part1_459313 (n : ℕ) (σ ε : ℝ) (S : Finset OMA.S_mo_459313.Phase)
    (hS : (↑S : Set OMA.S_mo_459313.Phase).Pairwise (fun a b =>
      2 * ε ≤ ‖OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b‖)) :
    (S.card : ENNReal) * OMA.S_mo_459313.phases (n + 1) (OMA.S_mo_459313.nearBoth σ ε) ≤ 1 := by
  set μ := OMA.S_mo_459313.phases (n + 1) with hμ
  set N := OMA.S_mo_459313.nearBoth (n := n + 1) σ ε with hN
  have hmeas : MeasurableSet N := (nearBoth_open459313 σ ε).measurableSet
  let A : OMA.S_mo_459313.Phase → Set (Fin (n + 1) → OMA.S_mo_459313.Phase) :=
    fun a => (fun x => Pi.single 0 a + x) ⁻¹' N
  have hA : ∀ a, μ (A a) = μ N := by
    intro a
    rw [hμ]
    unfold OMA.S_mo_459313.phases
    exact measure_preimage_add _ _ _
  have hdisj : (↑S : Set OMA.S_mo_459313.Phase).PairwiseDisjoint A := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun x hxa hxb => ?_
    have h1 := hxa.1
    have h2 := hxb.1
    have h3 := hS ha hb hab
    have hd := endpoint_diff459313 σ a b x
    have hn : ‖OMA.S_mo_459313.endpoint σ (Pi.single 0 a + x) -
        OMA.S_mo_459313.endpoint σ (Pi.single 0 b + x)‖ =
        ‖OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b‖ := by
      rw [hd, norm_mul]
      simp only [OMA.S_mo_459313.direction, Circle.norm_coe, mul_one]
    have := norm_sub_le (OMA.S_mo_459313.endpoint σ (Pi.single 0 a + x))
      (OMA.S_mo_459313.endpoint σ (Pi.single 0 b + x))
    linarith
  calc (S.card : ENNReal) * μ N = ∑ a ∈ S, μ (A a) := by
        simp [hA, Finset.sum_const, nsmul_eq_mul]
    _ = μ (⋃ a ∈ S, A a) :=
        (measure_biUnion_finset hdisj (fun a _ => hmeas.preimage (measurable_const_add _))).symm
    _ ≤ 1 := by rw [hμ]; unfold OMA.S_mo_459313.phases; exact prob_le_one

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_459313.main := by
  refine ⟨part1_459313, ?_⟩
  intro n σ ε hε
  set h : OMA.S_mo_459313.Phase := ((1 / 2 : ℝ) : OMA.S_mo_459313.Phase)
  have d0 : OMA.S_mo_459313.direction 0 = 1 := by simp [OMA.S_mo_459313.direction]
  have dh : OMA.S_mo_459313.direction h = -1 := by
    simp only [OMA.S_mo_459313.direction, h, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have : ((2 * Real.pi / 1 * (1 / 2) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  have hne : (0 : OMA.S_mo_459313.Phase) ≠ h := by
    intro heq
    have := congrArg OMA.S_mo_459313.direction heq
    rw [d0, dh] at this
    norm_num at this
  have hdist : 2 * ε ≤ ‖OMA.S_mo_459313.direction 0 - OMA.S_mo_459313.direction h‖ := by
    rw [d0, dh]; norm_num; linarith
  have hS : (↑({0, h} : Finset OMA.S_mo_459313.Phase) : Set OMA.S_mo_459313.Phase).Pairwise
      (fun a b => 2 * ε ≤ ‖OMA.S_mo_459313.direction a - OMA.S_mo_459313.direction b‖) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hdist
    · rw [norm_sub_rev]; exact hdist
    · exact absurd rfl hab
  have key := part1_459313 n σ ε {0, h} hS
  rw [Finset.card_pair hne] at key
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm]
  exact_mod_cast key

