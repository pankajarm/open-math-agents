import OMAStatements.S_mo_460169
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace MO460169Proof

open OMA.S_mo_460169 Filter Topology

-- Part 1: Center membership of -I_n and equivalence of continuity at -I_n and 1.
private theorem part1 (n : ℕ) :
    negId n ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℝ) ∧
    ∀ (Θ : Matrix.GeneralLinearGroup (Fin n) ℝ → ℝ) (c : ℝ),
      c ≠ 0 →
      (∀ g, Θ (negId n * g) = c * Θ g) →
      (ContinuousAt Θ (negId n) ↔ ContinuousAt Θ 1) := by
  have hcenter : negId n ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℝ) := by
    rw [Subgroup.mem_center_iff]
    intro g
    ext i j
    simp [negId]
  refine ⟨hcenter, fun Θ c hc hΘ => ?_⟩
  have hmul_cont : Continuous (fun g : Matrix.GeneralLinearGroup (Fin n) ℝ => negId n * g) :=
    continuous_const.mul continuous_id
  have hinv_eq : ∀ g : Matrix.GeneralLinearGroup (Fin n) ℝ, negId n * (negId n * g) = g := by
    intro g
    rw [← mul_assoc]
    have hsq : negId n * negId n = 1 := by ext i j; simp [negId]
    rw [hsq, one_mul]
  constructor
  · intro hcont
    have h1 : ContinuousAt (fun g => Θ (negId n * g)) 1 :=
      hcont.comp_of_eq hmul_cont.continuousAt (mul_one _)
    have h2 : ContinuousAt (fun g => c⁻¹ * Θ (negId n * g)) 1 :=
      continuousAt_const.mul h1
    have h3 : (fun g => c⁻¹ * Θ (negId n * g)) = Θ := by
      funext g; rw [hΘ g, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rwa [h3] at h2
  · intro hcont
    have hsq : negId n * negId n = 1 := by ext i j; simp [negId]
    have h1 : ContinuousAt (fun g => c * Θ (negId n * g)) (negId n) :=
      continuousAt_const.mul (hcont.comp_of_eq hmul_cont.continuousAt hsq)
    have h2 : (fun g => c * Θ (negId n * g)) = Θ := by
      funext g
      rw [← hΘ (negId n * g), hinv_eq g]
    rwa [h2] at h1

-- Helper: explicit formulas for trace, det, gl2Disc on 2x2 matrices.
private lemma trace_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace M = M 0 0 + M 1 1 := by
  simp [Matrix.trace, Fin.sum_univ_two]

private lemma det_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.det M = M 0 0 * M 1 1 - M 0 1 * M 1 0 :=
  Matrix.det_fin_two M

private lemma contDiff_gl2Disc :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ => gl2Disc (Matrix.of M)) := by
  have heq : (fun M : Fin 2 → Fin 2 → ℝ => gl2Disc (Matrix.of M)) =
      fun M => (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
    funext M
    unfold gl2Disc
    rw [trace_fin2, det_fin2]
    rfl
  rw [heq]
  have hcoord : ∀ i j : Fin 2, ContDiff ℝ (⊤ : WithTop ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ => M i j) :=
    fun i j => (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin 2 → ℝ) i)
  exact ((hcoord 0 0).add (hcoord 1 1) |>.pow 2).sub
    (contDiff_const.mul (((hcoord 0 0).mul (hcoord 1 1)).sub ((hcoord 0 1).mul (hcoord 1 0))))

private lemma continuous_gl2Disc : Continuous gl2Disc := by
  have h := contDiff_gl2Disc.continuous
  exact h

private lemma gl2Disc_conj (g h : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    gl2Disc (h * g * h⁻¹).val = gl2Disc g.val := by
  unfold gl2Disc
  have htr : Matrix.trace (h * g * h⁻¹).val = Matrix.trace g.val := by
    simp only [Units.val_mul]
    rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hdet : Matrix.det (h * g * h⁻¹).val = Matrix.det g.val := by
    simp only [Units.val_mul, Matrix.det_mul]
    have hinv : Matrix.det (h : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.det ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    calc Matrix.det (h : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.det ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
        = Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) *
          (Matrix.det (h : Matrix (Fin 2) (Fin 2) ℝ) *
           Matrix.det ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) := by ring
      _ = Matrix.det g.val := by rw [hinv, mul_one]
  rw [htr, hdet]

private lemma gl2Disc_negId_mul (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    gl2Disc (negId 2 * g).val = gl2Disc g.val := by
  unfold gl2Disc
  have hval : (negId 2 * g).val = -g.val := by
    simp [negId]
  rw [hval, Matrix.trace_neg, Matrix.det_neg, Fintype.card_fin]
  ring

-- Helper: diagonal matrix diag(1 + ε, 1) as an element of GL(2, ℝ) for ε > -1.
private noncomputable def diagGL2 (t : ℝ) (ht : t ≠ 0) : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![t, 0], ![0, 1]], Matrix.of ![![t⁻¹, 0], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [ht],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [ht]⟩

private lemma tendsto_diagGL2 :
    Tendsto (fun n : ℕ => diagGL2 (1 + ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)) atTop (nhds 1) := by
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff, Prod.tendsto_iff]
  have h0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  constructor
  · change Tendsto (fun n : ℕ => (diagGL2 (1 + ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)).val) atTop (nhds 1)
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · simp only [diagGL2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply_eq]
      simpa using tendsto_const_nhds.add h0
    · simp [diagGL2]
    · simp [diagGL2]
    · simp [diagGL2]
  · change Tendsto (fun n : ℕ => MulOpposite.op (diagGL2 (1 + ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)).inv)
      atTop (nhds (MulOpposite.op 1))
    apply MulOpposite.continuous_op.continuousAt.tendsto.comp
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · simp only [diagGL2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply_eq]
      have h1 : Tendsto (fun n : ℕ => (1 + ((n + 1 : ℕ) : ℝ)⁻¹)⁻¹) atTop (nhds (1 + 0)⁻¹) :=
        (tendsto_const_nhds.add h0).inv₀ (by norm_num)
      simpa using h1
    · simp [diagGL2]
    · simp [diagGL2]
    · simp [diagGL2]

-- Part 2: gl2Reg is open, dense, Ad-invariant, and does not contain -I_2.
private theorem part2 :
    IsOpen gl2Reg ∧
    Dense gl2Reg ∧
    (∀ g h : Matrix.GeneralLinearGroup (Fin 2) ℝ, g ∈ gl2Reg → h * g * h⁻¹ ∈ gl2Reg) ∧
    negId 2 ∉ gl2Reg := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ => gl2Disc g.val) :=
      continuous_gl2Disc.comp Units.continuous_val
    exact isOpen_ne_fun hcont continuous_const
  · intro g
    rw [mem_closure_iff_nhds]
    intro U hU
    have hmul : Tendsto (fun n : ℕ => g * diagGL2 (1 + ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity))
        atTop (nhds g) := by
      simpa using tendsto_const_nhds.mul tendsto_diagGL2
    have hev : ∀ᶠ n : ℕ in atTop, g * diagGL2 (1 + ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity) ∈ U :=
      hmul hU
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    -- Consider the polynomial p(ε) = gl2Disc (g * diag(1 + ε, 1))
    -- = (g 0 0)^2 * ε^2 + (2 * g 0 0 * (g 0 0 + g 1 1) - 4 * det g) * ε + gl2Disc g
    let a : ℝ := g.val 0 0
    let d : ℝ := g.val 1 1
    let D : ℝ := Matrix.det g.val
    have hD : D ≠ 0 := by
      have h1 : D * Matrix.det ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      intro h0; rw [h0, zero_mul] at h1; norm_num at h1
    have hp : ∀ (ε : ℝ) (hε : 1 + ε ≠ 0),
        gl2Disc (g * diagGL2 (1 + ε) hε).val =
          a ^ 2 * ε ^ 2 + (2 * a * (a + d) - 4 * D) * ε + gl2Disc g.val := by
      intro ε hε
      unfold gl2Disc
      rw [trace_fin2, det_fin2, trace_fin2, det_fin2]
      simp only [Units.val_mul, diagGL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, mul_one,
        add_zero, zero_add]
      dsimp only [a, d, D]
      rw [det_fin2]
      ring
    -- Among N, N+1, N+2, at least one has p(ε_n) ≠ 0 (quadratic with not all coeffs 0!).
    let ε : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
    have hε_inj : Function.Injective ε := by
      intro n₁ n₂ h
      have h1 : ((n₁ + 1 : ℕ) : ℝ) = ((n₂ + 1 : ℕ) : ℝ) := inv_injective h
      exact Nat.succ.inj (Nat.cast_injective h1)
    have hnot_all : ¬ (gl2Disc (g * diagGL2 (1 + ε N) (by positivity)).val = 0 ∧
        gl2Disc (g * diagGL2 (1 + ε (N + 1)) (by positivity)).val = 0 ∧
        gl2Disc (g * diagGL2 (1 + ε (N + 2)) (by positivity)).val = 0) := by
      rintro ⟨h0, h1, h2⟩
      rw [hp] at h0 h1 h2
      have hne01 : ε N - ε (N + 1) ≠ 0 := sub_ne_zero.mpr (fun h => by have := hε_inj h; omega)
      have hne02 : ε N - ε (N + 2) ≠ 0 := sub_ne_zero.mpr (fun h => by have := hε_inj h; omega)
      have hne12 : ε (N + 1) - ε (N + 2) ≠ 0 := sub_ne_zero.mpr (fun h => by have := hε_inj h; omega)
      have hd01 : a ^ 2 * (ε N + ε (N + 1)) + (2 * a * (a + d) - 4 * D) = 0 := by
        have : (ε N - ε (N + 1)) * (a ^ 2 * (ε N + ε (N + 1)) + (2 * a * (a + d) - 4 * D)) = 0 := by
          linear_combination h0 - h1
        exact (mul_eq_zero.mp this).resolve_left hne01
      have hd12 : a ^ 2 * (ε (N + 1) + ε (N + 2)) + (2 * a * (a + d) - 4 * D) = 0 := by
        have : (ε (N + 1) - ε (N + 2)) * (a ^ 2 * (ε (N + 1) + ε (N + 2)) + (2 * a * (a + d) - 4 * D)) = 0 := by
          linear_combination h1 - h2
        exact (mul_eq_zero.mp this).resolve_left hne12
      have ha2 : a ^ 2 = 0 := by
        have : (ε N - ε (N + 2)) * a ^ 2 = 0 := by linear_combination hd01 - hd12
        exact (mul_eq_zero.mp this).resolve_left hne02
      have ha0 : a = 0 := by nlinarith
      rw [ha0] at hd01
      have : D = 0 := by linarith
      exact hD this
    by_cases hc0 : gl2Disc (g * diagGL2 (1 + ε N) (by positivity)).val ≠ 0
    · exact ⟨_, hN N (le_refl N), hc0⟩
    · by_cases hc1 : gl2Disc (g * diagGL2 (1 + ε (N + 1)) (by positivity)).val ≠ 0
      · exact ⟨_, hN (N + 1) (by omega), hc1⟩
      · have hc2 : gl2Disc (g * diagGL2 (1 + ε (N + 2)) (by positivity)).val ≠ 0 := by
          intro h2; exact hnot_all ⟨not_not.mp hc0, not_not.mp hc1, h2⟩
        exact ⟨_, hN (N + 2) (by omega), hc2⟩
  · intro g h hg
    show gl2Disc (h * g * h⁻¹).val ≠ 0
    rw [gl2Disc_conj]
    exact hg
  · intro h
    have h0 : gl2Disc (negId 2).val = 0 := by
      unfold gl2Disc
      rw [trace_fin2, det_fin2]
      simp [negId]
      norm_num
    exact h h0

-- Part 3: Ad-invariance, -I_2 invariance, and C^∞ smoothness on gl2Reg.
private theorem part3 :
    (∀ g h : Matrix.GeneralLinearGroup (Fin 2) ℝ,
      gl2PrincipalChar (h * g * h⁻¹).val = gl2PrincipalChar g.val) ∧
    (∀ g : Matrix.GeneralLinearGroup (Fin 2) ℝ,
      gl2PrincipalChar (negId 2 * g).val = gl2PrincipalChar g.val) ∧
    (∀ g ∈ gl2Reg,
      ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) g.val ∧
      ContinuousAt (fun x : Matrix.GeneralLinearGroup (Fin 2) ℝ => gl2PrincipalChar x.val) g) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g h
    unfold gl2PrincipalChar
    rw [gl2Disc_conj]
    have hdet : Matrix.det (h * g * h⁻¹).val = Matrix.det g.val := by
      simp only [Units.val_mul, Matrix.det_mul]
      have hinv : Matrix.det (h : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.det ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      calc Matrix.det (h : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) *
            Matrix.det ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
          = Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) *
            (Matrix.det (h : Matrix (Fin 2) (Fin 2) ℝ) *
             Matrix.det ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) := by ring
        _ = Matrix.det g.val := by rw [hinv, mul_one]
    rw [hdet]
  · intro g
    unfold gl2PrincipalChar
    rw [gl2Disc_negId_mul]
    have hval : (negId 2 * g).val = -g.val := by simp [negId]
    rw [hval, Matrix.det_neg, Fintype.card_fin]
    norm_num
  · intro g hg
    have hcd : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) g.val := by
      have hcoord : ∀ i j : Fin 2, ContDiff ℝ (⊤ : WithTop ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ => M i j) :=
        fun i j => (contDiff_apply ℝ ℝ j).comp (contDiff_apply ℝ (Fin 2 → ℝ) i)
      have hdet_cd : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ => Matrix.det (Matrix.of M)) := by
        have heq : (fun M : Fin 2 → Fin 2 → ℝ => Matrix.det (Matrix.of M)) =
            fun M => M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
          funext M; rw [det_fin2]; rfl
        rw [heq]
        exact ((hcoord 0 0).mul (hcoord 1 1)).sub ((hcoord 0 1).mul (hcoord 1 0))
      have hdisc_ne : gl2Disc g.val ≠ 0 := hg
      rcases lt_or_gt_of_ne hdisc_ne with hneg | hpos
      · -- Elliptic locus: gl2Disc < 0, locally constant 0
        have hev : ∀ᶠ M : Fin 2 → Fin 2 → ℝ in nhds g.val, gl2Disc (Matrix.of M) < 0 :=
          contDiff_gl2Disc.continuous.continuousAt.eventually (Iio_mem_nhds hneg)
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hev.mono fun M hM => ?_)
        dsimp only
        unfold gl2PrincipalChar
        simp [not_lt.mpr hM.le]
      · -- Hyperbolic locus: gl2Disc > 0 and det ≠ 0
        have hdet_ne : Matrix.det g.val ≠ 0 := by
          have h1 : Matrix.det g.val *
              Matrix.det ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
            rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
          intro h0; rw [h0, zero_mul] at h1; norm_num at h1
        have hev_disc : ∀ᶠ M : Fin 2 → Fin 2 → ℝ in nhds g.val, 0 < gl2Disc (Matrix.of M) :=
          contDiff_gl2Disc.continuous.continuousAt.eventually (Ioi_mem_nhds hpos)
        rcases lt_or_gt_of_ne hdet_ne with hdneg | hdpos
        · have hev_det : ∀ᶠ M : Fin 2 → Fin 2 → ℝ in nhds g.val, Matrix.det (Matrix.of M) < 0 :=
            hdet_cd.continuous.continuousAt.eventually (Iio_mem_nhds hdneg)
          have hsm : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
              (fun M : Fin 2 → Fin 2 → ℝ =>
                2 * Real.sqrt (-Matrix.det (Matrix.of M)) / Real.sqrt (gl2Disc (Matrix.of M))) g.val := by
            refine (contDiffAt_const.mul ((hdet_cd.contDiffAt.neg).sqrt (neg_ne_zero.mpr hdneg.ne))).div
              (contDiff_gl2Disc.contDiffAt.sqrt hpos.ne') (Real.sqrt_pos.mpr hpos).ne'
          refine hsm.congr_of_eventuallyEq ((hev_disc.and hev_det).mono fun M ⟨hM1, hM2⟩ => ?_)
          dsimp only
          unfold gl2PrincipalChar
          rw [if_pos hM1, abs_of_neg hM2]
        · have hev_det : ∀ᶠ M : Fin 2 → Fin 2 → ℝ in nhds g.val, 0 < Matrix.det (Matrix.of M) :=
            hdet_cd.continuous.continuousAt.eventually (Ioi_mem_nhds hdpos)
          have hsm : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
              (fun M : Fin 2 → Fin 2 → ℝ =>
                2 * Real.sqrt (Matrix.det (Matrix.of M)) / Real.sqrt (gl2Disc (Matrix.of M))) g.val := by
            refine (contDiffAt_const.mul (hdet_cd.contDiffAt.sqrt hdpos.ne')).div
              (contDiff_gl2Disc.contDiffAt.sqrt hpos.ne') (Real.sqrt_pos.mpr hpos).ne'
          refine hsm.congr_of_eventuallyEq ((hev_disc.and hev_det).mono fun M ⟨hM1, hM2⟩ => ?_)
          dsimp only
          unfold gl2PrincipalChar
          rw [if_pos hM1, abs_of_pos hM2]
    refine ⟨hcd, ?_⟩
    exact hcd.continuousAt.comp (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℝ)).continuousAt

-- Part 4: Blow-up near -I_2, discontinuity, and no continuous extension.
private theorem part4 :
    (∀ U ∈ nhds (negId 2), ∀ M : ℝ, ∃ g ∈ U ∩ gl2Reg, M < gl2PrincipalChar g.val) ∧
    ¬ ContinuousAt (fun x : Matrix.GeneralLinearGroup (Fin 2) ℝ => gl2PrincipalChar x.val) (negId 2) ∧
    ∀ (f : Matrix.GeneralLinearGroup (Fin 2) ℝ → ℝ),
      ContinuousAt f (negId 2) →
      ∀ U ∈ nhds (negId 2), ∃ g ∈ U ∩ gl2Reg, f g ≠ gl2PrincipalChar g.val := by
  have hblow : ∀ U ∈ nhds (negId 2), ∀ M : ℝ, ∃ g ∈ U ∩ gl2Reg, M < gl2PrincipalChar g.val := by
    intro U hU M
    let seq : ℕ → Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      fun n => negId 2 * diagGL2 (1 + ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)
    have hlim : Tendsto seq atTop (nhds (negId 2)) := by
      simpa [seq] using (tendsto_const_nhds (x := negId 2)).mul tendsto_diagGL2
    have hev : ∀ᶠ n : ℕ in atTop, seq n ∈ U := hlim hU
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (max M 0)
    let n : ℕ := max N K
    refine ⟨seq n, ⟨hN n (le_max_left N K), ?_⟩, ?_⟩
    · show gl2Disc (seq n).val ≠ 0
      rw [gl2Disc_negId_mul]
      unfold gl2Disc
      rw [trace_fin2, det_fin2]
      simp only [diagGL2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons]
      have hε : (((n + 1 : ℕ) : ℝ)⁻¹) > 0 := by positivity
      have hsq : (1 + ((n + 1 : ℕ) : ℝ)⁻¹ + 1) ^ 2 - 4 * ((1 + ((n + 1 : ℕ) : ℝ)⁻¹) * 1 - 0 * 0) =
          (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by ring
      rw [hsq]
      exact (pow_pos hε 2).ne'
    · rw [part3.2.1]
      unfold gl2PrincipalChar
      have hε : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hdisc : gl2Disc (diagGL2 (1 + ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)).val =
          (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
        unfold gl2Disc
        rw [trace_fin2, det_fin2]
        simp only [diagGL2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
        ring
      have hdet : Matrix.det (diagGL2 (1 + ((n + 1 : ℕ) : ℝ)⁻¹) (by positivity)).val =
          1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by
        rw [det_fin2]
        simp only [diagGL2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons]
        ring
      rw [hdisc, hdet, if_pos (pow_pos hε 2), abs_of_pos (by positivity),
        Real.sqrt_sq hε.le, div_inv_eq_mul]
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (1 + ((n + 1 : ℕ) : ℝ)⁻¹) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + ((n + 1 : ℕ) : ℝ)⁻¹) := Real.sqrt_le_sqrt (by linarith)
      have hnM : M < ((n + 1 : ℕ) : ℝ) := by
        have h1 : M < (K : ℝ) := lt_of_le_of_lt (le_max_left M 0) hK
        have h2 : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N K
        push_cast
        linarith
      nlinarith
  have hno_ext : ∀ (f : Matrix.GeneralLinearGroup (Fin 2) ℝ → ℝ),
      ContinuousAt f (negId 2) →
      ∀ U ∈ nhds (negId 2), ∃ g ∈ U ∩ gl2Reg, f g ≠ gl2PrincipalChar g.val := by
    intro f hf U hU
    have hV : {g | f g < f (negId 2) + 1} ∈ nhds (negId 2) :=
      hf.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨g, ⟨⟨hgU, hgV⟩, hgreg⟩, hgt⟩ :=
      hblow (U ∩ {g | f g < f (negId 2) + 1}) (Filter.inter_mem hU hV) (f (negId 2) + 1)
    exact ⟨g, ⟨hgU, hgreg⟩, ne_of_lt (lt_trans hgV hgt)⟩
  refine ⟨hblow, fun hcont => ?_, hno_ext⟩
  obtain ⟨g, _, hne⟩ := hno_ext _ hcont Set.univ Filter.univ_mem
  exact hne rfl

theorem main_proof : type_of% @OMA.S_mo_460169.main :=
  ⟨part1, part2, part3, part4⟩

end MO460169Proof

theorem OMA.solution : type_of% @OMA.S_mo_460169.main := MO460169Proof.main_proof
