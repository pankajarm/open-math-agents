import OMAStatements.S_mo_182325_c2
import Mathlib

/-!
# Proof of mo-182325-c2 (full resolution of MathOverflow 182325)

Source: https://mathoverflow.net/questions/182325 (Joseph Van Name; comments by Pietro Majer)
Parent statement on main: statements/mo-182325.lean by @rynkatze (PR #118705, commit 0b1f346020)
Parent proof on main: first solved by @pankajarm (PR #166749, commit 44b47aef5c);
  shortened on main by @xor2k (site receipt 39323, commit b0bda1c5a1)
Corrected edition credit: @pankajarm

Structure of the proof:
1. Section `bump`: Banach fixed-point construction of a smooth non-polynomial bump `f : ℝ → ℝ`
   whose higher derivatives vanish off a null closed nowhere-dense Cantor set `C` (adapted from
   the shortened parent proof on main by @xor2k / @pankajarm), proving conjuncts (i) and (ii).
2. Section `countable1d`: Proof of conjunct (iii) — every smooth countably supersmooth function
   `f : ℝ → ℝ` is a polynomial. If `f` is not a polynomial, the closed set `P` of points where
   `f` is not locally a polynomial is nonempty and has no isolated points; every `f^(n)` is
   nonzero on a dense open subset of `P`, enabling a Cantor-tree construction of a single
   sequence `a : ℕ → ℝ` for which `a n * f^(n)(x) ↛ 0` on an uncountable set.
3. Section `higherDim`: Proof of conjunct (iv) for all dimensions `d ≥ 1`:
   - Lebesgue and Baire supersmooth non-polynomials on `Fin d → ℝ` are given by `x ↦ f (x 0)`,
     whose higher Fréchet derivatives vanish off the null, closed, nowhere-dense cylinder
     `{x | x 0 ∈ C}`.
   - Countably supersmooth functions on `Fin d → ℝ` restrict to 1D countably supersmooth
     functions on every line through the origin, hence to univariate polynomials; Baire category
     yields a uniform degree bound `N₀`, and Taylor expansion at `0` expresses `f` explicitly as
     a multivariate polynomial in `MvPolynomial (Fin d) ℝ`.
-/

namespace OMA.P_mo_182325_c2

open Filter Topology MeasureTheory Polynomial Set
open scoped BoundedContinuousFunction NNReal

section bump

lemma int_zero {D : ℝ → ℝ} (p q : ℝ) (h : ∀ u ∈ uIcc p q, D u = 0) : ∫ u in p..q, D u = 0 := by
  have h' : EqOn D (fun _ => (0 : ℝ)) (uIcc p q) := h
  rw [intervalIntegral.integral_congr h']
  simp

lemma int_bound {D : ℝ → ℝ} (hD : Continuous D) {δ : ℝ} (hδ : ∀ u, |D u| ≤ δ)
    (h0 : ∀ u, u ≤ -(2 / 3) → D u = 0) (h1 : ∀ u, 2 / 3 ≤ u → D u = 0) (a y : ℝ)
    (ha : a ≤ -(2 / 3)) : |∫ u in a..y, D u| ≤ 4 / 3 * δ := by
  have hi : ∀ p q, IntervalIntegrable D volume p q := fun p q => hD.intervalIntegrable p q
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 0)
  have z1 : ∫ u in a..(-(2 / 3)), D u = 0 := by
    apply int_zero
    intro u hu
    rw [uIcc_of_le ha] at hu
    exact h0 u hu.2
  have bI : ∀ y : ℝ, -(2 / 3) ≤ y → y ≤ 2 / 3 → |∫ u in (-(2 / 3))..y, D u| ≤ 4 / 3 * δ := by
    intro y hy1 hy2
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(2 / 3)) (b := y) (f := D)
      (C := δ) (fun u _ => by simpa using hδ u)
    have hab : |y - -(2 / 3)| = y + 2 / 3 := by
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [Real.norm_eq_abs, hab] at this
    nlinarith
  have key : |∫ u in (-(2 / 3))..y, D u| ≤ 4 / 3 * δ := by
    rcases le_total y (2 / 3) with h | h
    · rcases le_total (-(2 / 3)) y with h' | h'
      · exact bI y h' h
      · rw [int_zero]
        · simpa using by positivity
        · intro u hu
          rw [uIcc_of_ge h'] at hu
          exact h0 u hu.2
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (2 / 3)) (hi _ _),
        int_zero (2 / 3) y, add_zero]
      · exact bI _ (by norm_num) le_rfl
      · intro u hu
        rw [uIcc_of_le h] at hu
        exact h1 u hu.1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (-(2 / 3))) (hi _ _), z1, zero_add]
  exact key

/-- The integrand for the fixed-point operator. -/
def phi (F : ℝ → ℝ) (t : ℝ) : ℝ := F (4 * t + 2) - F (4 * t - 2)

lemma phi_cont {F : ℝ → ℝ} (hF : Continuous F) : Continuous (phi F) := by
  unfold phi
  fun_prop

lemma phi_split {F : ℝ → ℝ} (hF : Continuous F) (c : ℝ) :
    ∫ t in (-(2 / 3))..c, phi F t =
      (4 : ℝ)⁻¹ * (∫ u in (4 * (-(2 / 3)) + 2)..(4 * c + 2), F u)
        - (4 : ℝ)⁻¹ * ∫ u in (4 * (-(2 / 3)) - 2)..(4 * c - 2), F u := by
  unfold phi
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_comp_mul_add (f := F) (by norm_num),
    intervalIntegral.integral_comp_mul_sub (f := F) (by norm_num)]
  · simp only [smul_eq_mul]
  · exact (by fun_prop : Continuous fun t : ℝ => F (4 * t + 2)).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun t : ℝ => F (4 * t - 2)).intervalIntegrable _ _

lemma S_sub {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) {δ : ℝ}
    (hδ : ∀ u, |F u - G u| ≤ δ)
    (h0 : ∀ u, u ≤ -(2 / 3) → F u - G u = 0) (h1 : ∀ u, 2 / 3 ≤ u → F u - G u = 0) (c : ℝ) :
    |(∫ t in (-(2 / 3))..c, phi F t) - ∫ t in (-(2 / 3))..c, phi G t| ≤ 2 / 3 * δ := by
  have hD : Continuous (fun u => F u - G u) := hF.sub hG
  have e : (∫ t in (-(2 / 3))..c, phi F t) - ∫ t in (-(2 / 3))..c, phi G t
      = ∫ t in (-(2 / 3))..c, phi (fun u => F u - G u) t := by
    rw [← intervalIntegral.integral_sub ((phi_cont hF).intervalIntegrable _ _)
      ((phi_cont hG).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [phi]
    ring
  rw [e, phi_split hD]
  have b1 := int_bound hD hδ h0 h1 (4 * (-(2 / 3)) + 2) (4 * c + 2) (by norm_num)
  have b2 := int_bound hD hδ h0 h1 (4 * (-(2 / 3)) - 2) (4 * c - 2) (by norm_num)
  rw [abs_le] at *
  constructor <;> linarith

lemma S_one {F : ℝ → ℝ} (hF : Continuous F)
    (h0 : ∀ u, u ≤ -(2 / 3) → F u = 0) (h1 : ∀ u, 2 / 3 ≤ u → F u = 1) :
    ∫ t in (-(2 / 3))..(2 / 3), phi F t = 1 := by
  have hi : ∀ p q, IntervalIntegrable F volume p q := fun p q => hF.intervalIntegrable p q
  rw [phi_split hF]
  have e1 : (4 * (-(2 / 3)) + 2 : ℝ) = -(2 / 3) := by norm_num
  have e2 : (4 * (2 / 3) + 2 : ℝ) = 14 / 3 := by norm_num
  have e3 : (4 * (-(2 / 3)) - 2 : ℝ) = -(14 / 3) := by norm_num
  have e4 : (4 * (2 / 3) - 2 : ℝ) = 2 / 3 := by norm_num
  rw [e1, e2, e3, e4]
  have a1 : ∫ u in (2 / 3 : ℝ)..(14 / 3), F u = 4 := by
    have h' : EqOn F (fun _ => (1 : ℝ)) (uIcc (2 / 3) (14 / 3)) := by
      intro u hu
      rw [uIcc_of_le (by norm_num)] at hu
      exact h1 u hu.1
    rw [intervalIntegral.integral_congr h']
    simp
    norm_num
  have a2 : ∫ u in (-(14 / 3) : ℝ)..(-(2 / 3)), F u = 0 := by
    apply int_zero
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    exact h0 u hu.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-(2 / 3)) (2 / 3)) (hi _ (14 / 3)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(14 / 3)) (-(2 / 3))) (hi _ (2 / 3)),
    a1, a2]
  ring

/-- Clamp to `[-2/3, 2/3]`. -/
noncomputable def clamp (x : ℝ) : ℝ := max (-(2 / 3)) (min x (2 / 3))

lemma clamp_cont : Continuous clamp := by
  unfold clamp
  fun_prop

lemma clamp_mem (x : ℝ) : -(2 / 3) ≤ clamp x ∧ clamp x ≤ 2 / 3 := by
  unfold clamp
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

lemma prim_cont {F : ℝ → ℝ} (hF : Continuous F) :
    Continuous (fun x => ∫ t in (-(2 / 3))..x, phi F t) :=
  continuous_iff_continuousAt.2 fun x =>
    ((phi_cont hF).integral_hasStrictDerivAt (-(2 / 3)) x).hasDerivAt.continuousAt

/-- Contraction operator on bounded continuous functions. -/
noncomputable def S (F : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => ∫ t in (-(2 / 3))..(clamp x), phi F t)
    ((prim_cont F.continuous).comp clamp_cont) ((‖F‖ + ‖F‖) * (4 / 3)) (by
      intro x
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(2 / 3)) (b := clamp x)
        (f := phi F) (C := ‖F‖ + ‖F‖) (fun u _ => by
          unfold phi
          exact (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _)))
      have hc := clamp_mem x
      rw [abs_of_nonneg (by linarith)] at this
      have hn : 0 ≤ ‖F‖ := norm_nonneg _
      nlinarith)

lemma S_apply (F : ℝ →ᵇ ℝ) (x : ℝ) : S F x = ∫ t in (-(2 / 3))..(clamp x), phi F t := rfl

/-- The closed invariant set of step-like bounded continuous functions. -/
def A : Set (ℝ →ᵇ ℝ) := {F | (∀ u, u ≤ -(2 / 3) → F u = 0) ∧ (∀ u, 2 / 3 ≤ u → F u = 1)}

lemma A_closed : IsClosed A := by
  have : A = (⋂ u ∈ Iic (-(2 / 3) : ℝ), {F : ℝ →ᵇ ℝ | F u = 0}) ∩
      (⋂ u ∈ Ici (2 / 3 : ℝ), {F : ℝ →ᵇ ℝ | F u = 1}) := by
    ext F
    simp [A]
  rw [this]
  apply IsClosed.inter
  · exact isClosed_biInter fun u _ =>
      isClosed_eq ((continuous_apply u).comp BoundedContinuousFunction.continuous_coe) continuous_const
  · exact isClosed_biInter fun u _ =>
      isClosed_eq ((continuous_apply u).comp BoundedContinuousFunction.continuous_coe) continuous_const

lemma S_maps : MapsTo S A A := by
  intro F hF
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · rw [S_apply]
    have : clamp u = -(2 / 3) := by
      unfold clamp
      rw [min_eq_left (by linarith), max_eq_left hu]
    rw [this]
    simp
  · rw [S_apply]
    have : clamp u = 2 / 3 := by
      unfold clamp
      rw [min_eq_right hu, max_eq_right (by norm_num)]
    rw [this]
    exact S_one F.continuous hF.1 hF.2

lemma S_contr : ContractingWith (2 / 3 : ℝ≥0) (S_maps.restrict S A A) := by
  refine ⟨by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num, LipschitzWith.of_dist_le_mul fun F G => ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  simp only [MapsTo.val_restrict_apply]
  have hF := F.2
  have hG := G.2
  rw [BoundedContinuousFunction.dist_le (by positivity)]
  intro x
  rw [S_apply, S_apply, Real.dist_eq]
  have := S_sub (F := F.1) (G := G.1) F.1.continuous G.1.continuous (δ := dist F.1 G.1)
    (fun u => by
      rw [← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist u)
    (fun u hu => by rw [hF.1 u hu, hG.1 u hu, sub_zero])
    (fun u hu => by rw [hF.2 u hu, hG.2 u hu, sub_self]) (clamp x)
  push_cast
  exact this

/-- A concrete member of `A`. -/
noncomputable def ramp : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (clamp x + 2 / 3) * (3 / 4))
    (by have := clamp_cont; fun_prop) 1 (by
      intro x
      have hc := clamp_mem x
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
      nlinarith)

lemma ramp_mem : ramp ∈ A := by
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · show (clamp u + 2 / 3) * (3 / 4) = 0
    have : clamp u = -(2 / 3) := by
      unfold clamp
      rw [min_eq_left (by linarith), max_eq_left hu]
    rw [this]
    norm_num
  · show (clamp u + 2 / 3) * (3 / 4) = 1
    have : clamp u = 2 / 3 := by
      unfold clamp
      rw [min_eq_right hu, max_eq_right (by norm_num)]
    rw [this]
    norm_num

lemma exists_F : ∃ F : ℝ → ℝ, Continuous F ∧ (∀ u, u ≤ -(2 / 3) → F u = 0) ∧
    (∀ u, 2 / 3 ≤ u → F u = 1) ∧ ∀ x, HasDerivAt F (phi F x) x := by
  obtain ⟨F, hFA, hfix, -⟩ := S_contr.exists_fixedPoint' A_closed.isComplete S_maps ramp_mem
    (edist_ne_top _ _)
  refine ⟨F, F.continuous, hFA.1, hFA.2, ?_⟩
  have hfix' : ∀ x, F x = ∫ t in (-(2 / 3))..(clamp x), phi F t := fun x => by
    conv_lhs => rw [← hfix.eq]
    rfl
  have hphi0 : ∀ t, t ≤ -(2 / 3) → phi F t = 0 := by
    intro t ht
    unfold phi
    rw [hFA.1 _ (by linarith), hFA.1 _ (by linarith), sub_zero]
  have hphi1 : ∀ t, 2 / 3 ≤ t → phi F t = 0 := by
    intro t ht
    unfold phi
    rw [hFA.2 _ (by linarith), hFA.2 _ (by linarith), sub_self]
  have hi : ∀ p q, IntervalIntegrable (phi F) volume p q :=
    fun p q => (phi_cont F.continuous).intervalIntegrable p q
  have hF : (F : ℝ → ℝ) = fun x => ∫ t in (-(2 / 3))..x, phi F t := by
    funext x
    rcases le_total x (-(2 / 3)) with h | h
    · rw [hFA.1 x h, int_zero]
      intro u hu
      rw [uIcc_of_ge h] at hu
      exact hphi0 u hu.2
    · rcases le_total x (2 / 3) with h' | h'
      · rw [hfix' x]
        have : clamp x = x := by
          unfold clamp
          rw [min_eq_left h', max_eq_right h]
        rw [this]
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ (2 / 3)) (hi _ _),
          int_zero (2 / 3) x, add_zero, hFA.2 x h']
        · have h2 := hfix' (2 / 3)
          have : clamp (2 / 3) = 2 / 3 := by
            unfold clamp
            rw [min_self, max_eq_right (by norm_num)]
          rw [this, hFA.2 _ le_rfl] at h2
          exact h2
        · intro u hu
          rw [uIcc_of_le h'] at hu
          exact hphi1 u hu.1
  intro x
  have := ((phi_cont F.continuous).integral_hasStrictDerivAt (-(2 / 3)) x).hasDerivAt
  rw [← hF] at this
  exact this

lemma exists_bump : ∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
    (∀ x, 2 / 3 < |x| → f x = 0) ∧ f 0 = 1 ∧
    ∀ x, deriv f x = 4 * (f (4 * x + 2) - f (4 * x - 2)) := by
  obtain ⟨F, hFc, hF0, hF1, hFd⟩ := exists_F
  have hderiv : deriv F = phi F := funext fun x => (hFd x).deriv
  have hdiff : Differentiable ℝ F := fun x => (hFd x).differentiableAt
  have hn : ∀ n : ℕ, ContDiff ℝ n F := by
    intro n
    induction n with
    | zero => exact contDiff_zero.2 hFc
    | succ n ih =>
      have : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by push_cast; rfl
      rw [this, contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hderiv]
      unfold phi
      exact (ih.comp (by fun_prop)).sub (ih.comp (by fun_prop))
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := contDiff_infty.2 hn
  refine ⟨phi F, ?_, ?_, ?_, ?_⟩
  · unfold phi
    exact (hF.comp (by fun_prop)).sub (hF.comp (by fun_prop))
  · intro x hx
    unfold phi
    rcases lt_or_ge x 0 with h | h
    · rw [abs_of_neg h] at hx
      rw [hF0 _ (by linarith), hF0 _ (by linarith), sub_zero]
    · rw [abs_of_nonneg h] at hx
      rw [hF1 _ (by linarith), hF1 _ (by linarith), sub_self]
  · unfold phi
    rw [hF1 _ (by norm_num), hF0 _ (by norm_num), sub_zero]
  · intro x
    have h1 : HasDerivAt (fun x : ℝ => F (4 * x + 2)) (phi F (4 * x + 2) * 4) x := by
      have := (hFd (4 * x + 2)).comp x (((hasDerivAt_id x).const_mul 4).add_const 2)
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun x : ℝ => F (4 * x - 2)) (phi F (4 * x - 2) * 4) x := by
      have := (hFd (4 * x - 2)).comp x (((hasDerivAt_id x).const_mul 4).sub_const 2)
      simpa [Function.comp_def] using this
    have h3 : deriv (phi F) x = phi F (4 * x + 2) * 4 - phi F (4 * x - 2) * 4 := (h1.sub h2).deriv
    rw [h3]
    ring

/-- The nested closed sets carrying the n-th derivative. -/
def K : ℕ → Set ℝ
  | 0 => Icc (-(2 / 3)) (2 / 3)
  | n + 1 => (fun x : ℝ => 4 * x + 2) ⁻¹' K n ∪ (fun x : ℝ => 4 * x - 2) ⁻¹' K n

lemma K_closed : ∀ n, IsClosed (K n)
  | 0 => isClosed_Icc
  | n + 1 => by
    have h := K_closed n
    exact (h.preimage (by fun_prop)).union (h.preimage (by fun_prop))

lemma vol_pre (s : Set ℝ) (c : ℝ) :
    volume ((fun x : ℝ => 4 * x + c) ⁻¹' s) = ENNReal.ofReal (1 / 4) * volume s := by
  have h1 : (fun x : ℝ => 4 * x + c) ⁻¹' s = (fun x : ℝ => 4 * x) ⁻¹' ((fun y : ℝ => y + c) ⁻¹' s) := rfl
  rw [h1, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right]
  congr 2
  rw [abs_of_pos (by norm_num)]
  norm_num

lemma K_vol : ∀ n, volume (K n) ≤ ENNReal.ofReal ((4 / 3) * (1 / 2) ^ n)
  | 0 => by
    simp only [K, Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    norm_num
  | n + 1 => by
    have h := K_vol n
    have e : (fun x : ℝ => 4 * x - 2) = (fun x : ℝ => 4 * x + (-2)) := by
      funext x; ring
    calc volume (K (n + 1)) ≤ volume ((fun x : ℝ => 4 * x + 2) ⁻¹' K n)
          + volume ((fun x : ℝ => 4 * x - 2) ⁻¹' K n) := measure_union_le _ _
      _ = ENNReal.ofReal (1 / 4) * volume (K n) + ENNReal.ofReal (1 / 4) * volume (K n) := by
          rw [e, vol_pre, vol_pre]
      _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((4 / 3) * (1 / 2) ^ n)
          + ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((4 / 3) * (1 / 2) ^ n) := by gcongr
      _ = ENNReal.ofReal ((4 / 3) * (1 / 2) ^ (n + 1)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

/-- The exceptional null Cantor set. -/
def C : Set ℝ := ⋂ n, K n

lemma C_closed : IsClosed C := isClosed_iInter K_closed

lemma C_null : volume C = 0 := by
  have h : ∀ n, volume C ≤ ENNReal.ofReal ((4 / 3) * (1 / 2) ^ n) := fun n =>
    (measure_mono (iInter_subset _ n)).trans (K_vol n)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal ((4 / 3) * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (4 / 3 : ℝ)
    simpa using ENNReal.tendsto_ofReal this
  exact le_antisymm (ge_of_tendsto' ht h) bot_le

lemma C_compl_dense : Dense Cᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  have hpos := (isOpen_interior (s := C)).measure_pos volume (nonempty_iff_ne_empty.2 hne)
  have := measure_mono (μ := volume) (interior_subset (s := C))
  rw [C_null] at this
  exact absurd hpos (not_lt.2 this)

lemma C_compl_residual : Cᶜ ∈ residual ℝ :=
  residual_of_dense_open C_closed.isOpen_compl C_compl_dense

lemma deriv_formula {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hd : ∀ x, deriv f x = 4 * (f (4 * x + 2) - f (4 * x - 2))) :
    ∀ n : ℕ, ∃ c : ℝ, ∀ x, iteratedDeriv (n + 1) f x =
      c * (iteratedDeriv n f (4 * x + 2) - iteratedDeriv n f (4 * x - 2)) := by
  intro n
  induction n with
  | zero => exact ⟨4, fun x => by simpa [iteratedDeriv_succ] using hd x⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * 4, fun x => ?_⟩
    have hg : Differentiable ℝ (iteratedDeriv n f) :=
      hf.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
    have e : iteratedDeriv (n + 1) f = fun x =>
        c * (iteratedDeriv n f (4 * x + 2) - iteratedDeriv n f (4 * x - 2)) := funext hc
    have h1 : HasDerivAt (fun x : ℝ => iteratedDeriv n f (4 * x + 2))
        (deriv (iteratedDeriv n f) (4 * x + 2) * 4) x := by
      have := (hg (4 * x + 2)).hasDerivAt.comp x (((hasDerivAt_id x).const_mul 4).add_const 2)
      simpa [Function.comp_def] using this
    have h2 : HasDerivAt (fun x : ℝ => iteratedDeriv n f (4 * x - 2))
        (deriv (iteratedDeriv n f) (4 * x - 2) * 4) x := by
      have := (hg (4 * x - 2)).hasDerivAt.comp x (((hasDerivAt_id x).const_mul 4).sub_const 2)
      simpa [Function.comp_def] using this
    have h3 : deriv (fun x => c * (iteratedDeriv n f (4 * x + 2) - iteratedDeriv n f (4 * x - 2))) x
        = c * (deriv (iteratedDeriv n f) (4 * x + 2) * 4 - deriv (iteratedDeriv n f) (4 * x - 2) * 4) :=
      ((h1.sub h2).const_mul c).deriv
    calc iteratedDeriv (n + 1 + 1) f x = deriv (iteratedDeriv (n + 1) f) x := by
          rw [iteratedDeriv_succ]
      _ = deriv (fun x => c * (iteratedDeriv n f (4 * x + 2) - iteratedDeriv n f (4 * x - 2))) x := by
          rw [e]
      _ = c * (deriv (iteratedDeriv n f) (4 * x + 2) * 4
            - deriv (iteratedDeriv n f) (4 * x - 2) * 4) := h3
      _ = _ := by
          rw [iteratedDeriv_succ]
          ring

lemma zero_far {f : ℝ → ℝ} (h0 : ∀ x, 2 / 3 < |x| → f x = 0) :
    ∀ m : ℕ, ∀ x, 2 / 3 < |x| → iteratedDeriv m f x = 0 := by
  intro m
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have ho : IsOpen {y : ℝ | 2 / 3 < |y|} := isOpen_lt continuous_const continuous_abs
    have : iteratedDeriv m f =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (ho.mem_nhds hx) (fun y hy => ih y hy)
    rw [this.deriv_eq]
    simp

lemma zero_off_K {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (h0 : ∀ x, 2 / 3 < |x| → f x = 0)
    (hd : ∀ x, deriv f x = 4 * (f (4 * x + 2) - f (4 * x - 2))) :
    ∀ n : ℕ, ∀ x, x ∉ K n → ∀ m, n ≤ m → iteratedDeriv m f x = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx m _
    apply zero_far h0 m x
    simp only [K, mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  | succ n ih =>
    intro x hx m hm
    simp only [K, mem_union, mem_preimage, not_or] at hx
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨c, hc⟩ := deriv_formula hf hd k
    rw [hc, ih _ hx.1 k (by omega), ih _ hx.2 k (by omega)]
    simp

lemma tendsto_off_C {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (h0 : ∀ x, 2 / 3 < |x| → f x = 0)
    (hd : ∀ x, deriv f x = 4 * (f (4 * x + 2) - f (4 * x - 2)))
    (a : ℕ → ℝ) {x : ℝ} (hx : x ∈ Cᶜ) :
    Tendsto (fun n => a n * iteratedDeriv n f x) atTop (𝓝 0) := by
  simp only [C, mem_compl_iff, mem_iInter, not_forall] at hx
  obtain ⟨n, hn⟩ := hx
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [zero_off_K hf h0 hd n x hn m hm, mul_zero]

lemma not_poly {f : ℝ → ℝ} (h0 : ∀ x, 2 / 3 < |x| → f x = 0) (h1 : f 0 = 1) :
    ¬ OMA.S_mo_182325_c2.IsPolynomialFun f := by
  rintro ⟨p, hp⟩
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Ioi_infinite (1 : ℝ)).mono
    intro x hx
    have hx' : (1 : ℝ) < x := hx
    show p.eval x = 0
    rw [← hp, h0]
    rw [abs_of_pos (by linarith)]
    linarith
  have := hp 0
  rw [h1, hz] at this
  simp at this

end bump

section countable1d

lemma poly_eq_of_eqOn_Ioo {a b : ℝ} (hab : a < b) {p q : ℝ[X]}
    (h : ∀ x ∈ Ioo a b, p.eval x = q.eval x) : p = q := by
  have hz : p - q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Ioo_infinite hab).mono
    intro x hx
    show (p - q).eval x = 0
    simp [Polynomial.eval_sub, h x hx]
  exact sub_eq_zero.mp hz

lemma iteratedDeriv_poly_eval (p : ℝ[X]) :
    ∀ n : ℕ, ∀ x : ℝ, iteratedDeriv n (fun y => p.eval y) x = (Polynomial.derivative^[n] p).eval x := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have heq : iteratedDeriv n (fun y => p.eval y) = fun y => (Polynomial.derivative^[n] p).eval y :=
      funext ih
    rw [heq]
    exact (Polynomial.hasDerivAt (Polynomial.derivative^[n] p) x).deriv

lemma iteratedDeriv_eqOn_open {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hfg : EqOn f g U) : ∀ n : ℕ, ∀ x ∈ U, iteratedDeriv n f x = iteratedDeriv n g x := by
  intro n
  induction n with
  | zero => intro x hx; simpa using hfg hx
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g :=
      Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => ih y hy)
    exact hev.deriv_eq

lemma poly_eq_zero_of_all_deriv_eq_zero (a : ℝ) :
    ∀ d : ℕ, ∀ p : ℝ[X], p.natDegree ≤ d →
      (∀ k : ℕ, (Polynomial.derivative^[k] p).eval a = 0) → p = 0 := by
  intro d
  induction d with
  | zero =>
    intro p hd h
    have h0 : p.natDegree = 0 := Nat.le_zero.mp hd
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    have := h 0
    simp only [Function.iterate_zero, id_eq] at this
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C] at this
    simp [this]
  | succ d ih =>
    intro p hd h
    have hder0 : Polynomial.derivative p = 0 := by
      apply ih (Polynomial.derivative p)
      · exact le_trans (Polynomial.natDegree_derivative_le p) (by omega)
      · intro k
        have := h (k + 1)
        simpa [Function.iterate_succ_apply] using this
    have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hder0
    rw [hC]
    have := h 0
    simp only [Function.iterate_zero, id_eq] at this
    rw [hC, Polynomial.eval_C] at this
    simp [this]

lemma derivative_iterate_X_pow :
    ∀ n : ℕ, Polynomial.derivative^[n] (Polynomial.X ^ n : ℝ[X]) = Polynomial.C (n.factorial : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hd : Polynomial.derivative (Polynomial.X ^ (n + 1) : ℝ[X]) =
        Polynomial.C ((n + 1 : ℕ) : ℝ) * Polynomial.X ^ n := by
      simp [Polynomial.derivative_pow]
    rw [hd]
    have hlin : ∀ k : ℕ, ∀ c : ℝ, ∀ q : ℝ[X],
        Polynomial.derivative^[k] (Polynomial.C c * q) = Polynomial.C c * Polynomial.derivative^[k] q := by
      intro k c q
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk,
          Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    rw [hlin, ih, ← map_mul, Nat.factorial_succ]
    push_cast
    ring_nf

lemma poly_eval_coeff_deriv (p : ℝ[X]) :
    ∀ k : ℕ, (Polynomial.derivative^[k] p).eval 0 = (k.factorial : ℝ) * p.coeff k := by
  intro k
  induction k generalizing p with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (Polynomial.derivative p), Polynomial.coeff_derivative,
      Nat.factorial_succ]
    push_cast
    ring

lemma poly_of_iteratedDeriv_eq_zero_on_Ioo {a b : ℝ} (hab : a < b) :
    ∀ n : ℕ, ∀ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ y ∈ Ioo a b, iteratedDeriv n f y = 0) →
      ∃ p : ℝ[X], ∀ y ∈ Ioo a b, f y = p.eval y := by
  intro n
  induction n with
  | zero =>
    intro f _ h
    exact ⟨0, fun y hy => by simpa using h y hy⟩
  | succ n ih =>
    intro f hf h
    have hdiff : Differentiable ℝ (iteratedDeriv n f) :=
      hf.differentiable_iteratedDeriv n (by exact_mod_cast WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _))
    have hconst : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, iteratedDeriv n f x = iteratedDeriv n f y := by
      intro x hx y hy
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff.differentiableOn
        (fun z hz => by simpa [iteratedDeriv_succ] using h z hz) hx hy
    let mid : ℝ := (a + b) / 2
    have hmid : mid ∈ Ioo a b := by simp only [mid]; exact ⟨by linarith, by linarith⟩
    let c : ℝ := iteratedDeriv n f mid
    let q : ℝ[X] := Polynomial.C (c / (n.factorial : ℝ)) * Polynomial.X ^ n
    have hq_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℝ => q.eval y) := by
      have : (fun y : ℝ => q.eval y) = fun y => (c / (n.factorial : ℝ)) * y ^ n := by
        ext y; simp [q]
      rw [this]
      fun_prop
    have hq_deriv : ∀ y : ℝ, iteratedDeriv n (fun z => q.eval z) y = c := by
      intro y
      rw [iteratedDeriv_poly_eval]
      have hlin : ∀ k : ℕ, ∀ r : ℝ, ∀ s : ℝ[X],
          Polynomial.derivative^[k] (Polynomial.C r * s) = Polynomial.C r * Polynomial.derivative^[k] s := by
        intro k r s
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk,
            Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp only [q, hlin, derivative_iterate_X_pow, Polynomial.eval_mul, Polynomial.eval_C]
      exact div_mul_cancel₀ c hnf
    let g : ℝ → ℝ := fun y => f y - q.eval y
    have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := hf.sub hq_smooth
    have hg_zero : ∀ y ∈ Ioo a b, iteratedDeriv n g y = 0 := by
      intro y hy
      have hsub : iteratedDeriv n g y = iteratedDeriv n f y - iteratedDeriv n (fun z => q.eval z) y :=
        iteratedDeriv_sub (hf.contDiffAt.of_le (by exact_mod_cast le_top))
          (hq_smooth.contDiffAt.of_le (by exact_mod_cast le_top))
      rw [hsub, hconst y hy mid hmid, hq_deriv y, sub_self]
    obtain ⟨p, hp⟩ := ih g hg_smooth hg_zero
    refine ⟨p + q, fun y hy => ?_⟩
    have hpy := hp y hy
    simp only [g, Polynomial.eval_add] at hpy ⊢
    linarith

/-- Points where `f` agrees locally with some polynomial. -/
def locPoly (f : ℝ → ℝ) : Set ℝ :=
  {x : ℝ | ∃ ε > 0, ∃ p : ℝ[X], ∀ y ∈ Ioo (x - ε) (x + ε), f y = p.eval y}

/-- Closed set of points where `f` is not locally polynomial. -/
def nonPolySet (f : ℝ → ℝ) : Set ℝ := (locPoly f)ᶜ

lemma isOpen_locPoly (f : ℝ → ℝ) : IsOpen (locPoly f) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨ε, hε, p, hp⟩
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  let δ : ℝ := ε - |y - x|
  have hδ : 0 < δ := sub_pos.mpr hy
  refine ⟨δ, hδ, p, fun z hz => hp z ?_⟩
  rcases hz with ⟨hz1, hz2⟩
  constructor <;> linarith [le_abs_self (y - x), neg_le_abs (y - x)]

lemma isClosed_nonPolySet (f : ℝ → ℝ) : IsClosed (nonPolySet f) :=
  (isOpen_locPoly f).isClosed_compl

lemma poly_on_connected_open {f : ℝ → ℝ} {V : Set ℝ}
    (hVc : IsPreconnected V) (hVne : V.Nonempty) (hsub : V ⊆ locPoly f) :
    ∃ p : ℝ[X], ∀ y ∈ V, f y = p.eval y := by
  obtain ⟨x₀, hx₀⟩ := hVne
  obtain ⟨ε₀, hε₀, p₀, hp₀⟩ := hsub hx₀
  let S₁ : Set ℝ := {x : ℝ | ∃ ε > 0, ∀ y ∈ Ioo (x - ε) (x + ε), f y = p₀.eval y}
  let S₂ : Set ℝ := {x : ℝ | ∃ ε > 0, ∃ p : ℝ[X], p ≠ p₀ ∧
    ∀ y ∈ Ioo (x - ε) (x + ε), f y = p.eval y}
  have hS₁ : IsOpen S₁ := by
    rw [Metric.isOpen_iff]
    rintro x ⟨ε, hε, hx⟩
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    refine ⟨ε - |y - x|, sub_pos.mpr hy, fun z hz => hx z ?_⟩
    rcases hz with ⟨hz1, hz2⟩
    constructor <;> linarith [le_abs_self (y - x), neg_le_abs (y - x)]
  have hS₂ : IsOpen S₂ := by
    rw [Metric.isOpen_iff]
    rintro x ⟨ε, hε, p, hne, hx⟩
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    refine ⟨ε - |y - x|, sub_pos.mpr hy, p, hne, fun z hz => hx z ?_⟩
    rcases hz with ⟨hz1, hz2⟩
    constructor <;> linarith [le_abs_self (y - x), neg_le_abs (y - x)]
  have hcov : V ⊆ S₁ ∪ S₂ := by
    intro x hx
    obtain ⟨ε, hε, p, hp⟩ := hsub hx
    by_cases hpp : p = p₀
    · left; exact ⟨ε, hε, fun y hy => by rw [hp y hy, hpp]⟩
    · right; exact ⟨ε, hε, p, hpp, hp⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨ε₁, hε₁, h₁⟩ ⟨ε₂, hε₂, p, hne, h₂⟩
    let δ := min ε₁ ε₂
    have hδ : 0 < δ := lt_min hε₁ hε₂
    apply hne
    apply poly_eq_of_eqOn_Ioo (a := x - δ) (b := x + δ) (by linarith)
    intro y hy
    have h1 := h₁ y ⟨by linarith [min_le_left ε₁ ε₂, hy.1], by linarith [min_le_left ε₁ ε₂, hy.2]⟩
    have h2 := h₂ y ⟨by linarith [min_le_right ε₁ ε₂, hy.1], by linarith [min_le_right ε₁ ε₂, hy.2]⟩
    linarith
  have hV_sub_S₁ : V ⊆ S₁ := by
    have hnot : ¬ (V ∩ S₂).Nonempty := by
      intro hne2
      have hne1 : (V ∩ S₁).Nonempty := ⟨x₀, hx₀, ε₀, hε₀, hp₀⟩
      have hinter := hVc S₁ S₂ hS₁ hS₂ hcov hne1 hne2
      obtain ⟨z, -, hz1, hz2⟩ := hinter
      exact Set.disjoint_left.mp hdisj hz1 hz2
    intro x hx
    rcases hcov hx with h1 | h2
    · exact h1
    · exact absurd ⟨x, hx, h2⟩ hnot
  refine ⟨p₀, fun y hy => ?_⟩
  obtain ⟨ε, hε, hpy⟩ := hV_sub_S₁ hy
  exact hpy y ⟨by linarith, by linarith⟩

lemma nonPolySet_nonempty {f : ℝ → ℝ} (hnp : ¬ OMA.S_mo_182325_c2.IsPolynomialFun f) :
    (nonPolySet f).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : (Set.univ : Set ℝ) ⊆ locPoly f := by
    intro x _
    by_contra hx
    have : x ∈ nonPolySet f := hx
    rw [h] at this
    exact this
  obtain ⟨p, hp⟩ := poly_on_connected_open isPreconnected_univ ⟨0, trivial⟩ hsub
  exact hnp ⟨p, fun x => hp x trivial⟩

lemma cont_deriv_eq_of_eqOn_Ioo {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {a b : ℝ} (hab : a < b) {p : ℝ[X]} (heq : ∀ y ∈ Ioo a b, f y = p.eval y)
    (k : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    iteratedDeriv k f x = (Polynomial.derivative^[k] p).eval x := by
  have hc1 : Continuous (iteratedDeriv k f) :=
    hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)
  have hc2 : Continuous (fun y : ℝ => (Polynomial.derivative^[k] p).eval y) :=
    (Polynomial.derivative^[k] p).continuous
  have hcl : x ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact hx
  have hne : (𝓝[Ioo a b] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have h1 : Tendsto (iteratedDeriv k f) (𝓝[Ioo a b] x) (𝓝 (iteratedDeriv k f x)) :=
    hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun y : ℝ => (Polynomial.derivative^[k] p).eval y) (𝓝[Ioo a b] x)
      (𝓝 ((Polynomial.derivative^[k] p).eval x)) :=
    hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hagree : iteratedDeriv k f =ᶠ[𝓝[Ioo a b] x] fun y => (Polynomial.derivative^[k] p).eval y := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [iteratedDeriv_eqOn_open isOpen_Ioo heq k y hy, iteratedDeriv_poly_eval]
  exact tendsto_nhds_unique (h1.congr' hagree) h2

lemma nonPolySet_no_isolated {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {x₀ : ℝ} (hx₀ : x₀ ∈ nonPolySet f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ nonPolySet f, y ≠ x₀ ∧ |y - x₀| < δ := by
  by_contra h
  push Not at h
  have hL : Ioo (x₀ - δ) x₀ ⊆ locPoly f := by
    intro y hy
    by_contra hyP
    have hne : y ≠ x₀ := ne_of_lt hy.2
    have hlt := h y hyP hne
    rw [abs_of_neg (by linarith [hy.2])] at hlt
    linarith [hy.1]
  have hR : Ioo x₀ (x₀ + δ) ⊆ locPoly f := by
    intro y hy
    by_contra hyP
    have hne : y ≠ x₀ := ne_of_gt hy.1
    have hlt := h y hyP hne
    rw [abs_of_pos (by linarith [hy.1])] at hlt
    linarith [hy.2]
  obtain ⟨p₁, hp₁⟩ := poly_on_connected_open isPreconnected_Ioo
    ⟨x₀ - δ / 2, by linarith, by linarith⟩ hL
  obtain ⟨p₂, hp₂⟩ := poly_on_connected_open isPreconnected_Ioo
    ⟨x₀ + δ / 2, by linarith, by linarith⟩ hR
  have hpeq : p₁ = p₂ := by
    have hz : p₁ - p₂ = 0 := by
      apply poly_eq_zero_of_all_deriv_eq_zero x₀ (p₁ - p₂).natDegree (p₁ - p₂) le_rfl
      intro k
      have h1 := cont_deriv_eq_of_eqOn_Ioo hf (by linarith : x₀ - δ < x₀) hp₁ k ⟨by linarith, le_rfl⟩
      have h2 := cont_deriv_eq_of_eqOn_Ioo hf (by linarith : x₀ < x₀ + δ) hp₂ k ⟨le_rfl, by linarith⟩
      have hlin : ∀ m : ℕ, Polynomial.derivative^[m] (p₁ - p₂) =
          Polynomial.derivative^[m] p₁ - Polynomial.derivative^[m] p₂ := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ihm, Polynomial.derivative_sub]
      rw [hlin k, Polynomial.eval_sub, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp hz
  subst hpeq
  have hx0_eq : f x₀ = p₁.eval x₀ := by
    simpa using cont_deriv_eq_of_eqOn_Ioo hf (by linarith : x₀ - δ < x₀) hp₁ 0 ⟨by linarith, le_rfl⟩
  have hloc : x₀ ∈ locPoly f := by
    refine ⟨δ, hδ, p₁, fun y hy => ?_⟩
    rcases lt_trichotomy y x₀ with hlt | rfl | hgt
    · exact hp₁ y ⟨hy.1, hlt⟩
    · exact hx0_eq
    · exact hp₂ y ⟨hgt, hy.2⟩
  exact hx₀ hloc

lemma nonPolySet_deriv_ne_zero {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {u v : ℝ} (huv : u < v) (hne : (Ioo u v ∩ nonPolySet f).Nonempty) (n : ℕ) :
    ∃ x ∈ Ioo u v ∩ nonPolySet f, iteratedDeriv n f x ≠ 0 := by
  by_contra hall
  push Not at hall
  have hall_higher : ∀ j : ℕ, ∀ x ∈ Ioo u v ∩ nonPolySet f, iteratedDeriv (n + j) f x = 0 := by
    intro j
    induction j with
    | zero => simpa using hall
    | succ j ih =>
      intro x hx
      have hlim : ∀ m : ℕ, ∃ y ∈ Ioo u v ∩ nonPolySet f, y ≠ x ∧ |y - x| < (1 : ℝ) / (m + 1) := by
        intro m
        let δ := min ((1 : ℝ) / (m + 1)) (min (x - u) (v - x))
        have hδ : 0 < δ := lt_min (by positivity) (lt_min (sub_pos.mpr hx.1.1) (sub_pos.mpr hx.1.2))
        obtain ⟨y, hyP, hyne, hyd⟩ := nonPolySet_no_isolated hf hx.2 hδ
        refine ⟨y, ⟨⟨?_, ?_⟩, hyP⟩, hyne, lt_of_lt_of_le hyd (min_le_left _ _)⟩
        · have h1 : |y - x| < x - u :=
            lt_of_lt_of_le hyd ((min_le_right _ _).trans (min_le_left _ _))
          linarith [neg_le_abs (y - x)]
        · have h2 : |y - x| < v - x :=
            lt_of_lt_of_le hyd ((min_le_right _ _).trans (min_le_right _ _))
          linarith [le_abs_self (y - x)]
      choose seq hseq_mem hseq_ne hseq_dist using hlim
      have hseq_tendsto : Tendsto seq atTop (𝓝[≠] x) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall hseq_ne⟩
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun m hm => ?_⟩
        rw [Real.dist_eq]
        have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
        exact lt_of_lt_of_le (hseq_dist m) (le_trans hle hN.le)
      have hdiff : HasDerivAt (iteratedDeriv (n + j) f) (iteratedDeriv (n + j + 1) f x) x := by
        have hd := (hf.differentiable_iteratedDeriv (n + j)
          (by exact_mod_cast WithTop.coe_lt_coe.2 (WithTop.coe_lt_top _)) x).hasDerivAt
        simpa [iteratedDeriv_succ] using hd
      have hslope : Tendsto (slope (iteratedDeriv (n + j) f) x ∘ seq) atTop
          (𝓝 (iteratedDeriv (n + j + 1) f x)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdiff).comp hseq_tendsto
      have hzero : (slope (iteratedDeriv (n + j) f) x ∘ seq) = fun _ => (0 : ℝ) := by
        funext m
        simp [slope_def_field, ih (seq m) (hseq_mem m), ih x hx]
      rw [hzero] at hslope
      exact tendsto_nhds_unique hslope tendsto_const_nhds
  have hall_Ioo : ∀ y ∈ Ioo u v, iteratedDeriv n f y = 0 := by
    intro y hy
    by_cases hyP : y ∈ nonPolySet f
    · exact hall y ⟨hy, hyP⟩
    · obtain ⟨p₀, hp₀_Ioo, hp₀_P⟩ := hne
      rcases lt_trichotomy p₀ y with hlt | rfl | hgt
      · let S := nonPolySet f ∩ Icc p₀ y
        have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
          ((isClosed_nonPolySet f).inter isClosed_Icc) Set.inter_subset_right
        have hSne : S.Nonempty := ⟨p₀, hp₀_P, le_rfl, hlt.le⟩
        let a := sSup S
        have haS : a ∈ S := hSc.sSup_mem hSne
        have hay : a < y := lt_of_le_of_ne haS.2.2 (fun h => hyP (h ▸ haS.1))
        have haIoo : a ∈ Ioo u v := ⟨lt_of_lt_of_le hp₀_Ioo.1 haS.2.1, lt_trans hay hy.2⟩
        have hsub : Ioo a y ⊆ locPoly f := by
          intro z hz
          by_contra hzP
          have hzS : z ∈ S := ⟨hzP, le_trans haS.2.1 hz.1.le, hz.2.le⟩
          exact not_le_of_gt hz.1 (le_csSup hSc.bddAbove hzS)
        obtain ⟨p, hp⟩ := poly_on_connected_open isPreconnected_Ioo
          ⟨(a + y) / 2, by linarith, by linarith⟩ hsub
        have hdn : Polynomial.derivative^[n] p = 0 := by
          apply poly_eq_zero_of_all_deriv_eq_zero a (Polynomial.derivative^[n] p).natDegree
            (Polynomial.derivative^[n] p) le_rfl
          intro j
          rw [← Function.iterate_add_apply, Nat.add_comm j n]
          rw [← cont_deriv_eq_of_eqOn_Ioo hf hay hp (n + j) ⟨le_rfl, hay.le⟩]
          exact hall_higher j a ⟨haIoo, haS.1⟩
        rw [cont_deriv_eq_of_eqOn_Ioo hf hay hp n ⟨hay.le, le_rfl⟩, hdn, Polynomial.eval_zero]
      · exact absurd hp₀_P hyP
      · let S := nonPolySet f ∩ Icc y p₀
        have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
          ((isClosed_nonPolySet f).inter isClosed_Icc) Set.inter_subset_right
        have hSne : S.Nonempty := ⟨p₀, hp₀_P, hgt.le, le_rfl⟩
        let b := sInf S
        have hbS : b ∈ S := hSc.sInf_mem hSne
        have hyb : y < b := lt_of_le_of_ne hbS.2.1 (fun h => hyP (h.symm ▸ hbS.1))
        have hbIoo : b ∈ Ioo u v := ⟨lt_trans hy.1 hyb, lt_of_le_of_lt hbS.2.2 hp₀_Ioo.2⟩
        have hsub : Ioo y b ⊆ locPoly f := by
          intro z hz
          by_contra hzP
          have hzS : z ∈ S := ⟨hzP, hz.1.le, le_trans hz.2.le hbS.2.2⟩
          exact not_le_of_gt hz.2 (csInf_le hSc.bddBelow hzS)
        obtain ⟨p, hp⟩ := poly_on_connected_open isPreconnected_Ioo
          ⟨(y + b) / 2, by linarith, by linarith⟩ hsub
        have hdn : Polynomial.derivative^[n] p = 0 := by
          apply poly_eq_zero_of_all_deriv_eq_zero b (Polynomial.derivative^[n] p).natDegree
            (Polynomial.derivative^[n] p) le_rfl
          intro j
          rw [← Function.iterate_add_apply, Nat.add_comm j n]
          rw [← cont_deriv_eq_of_eqOn_Ioo hf hyb hp (n + j) ⟨hyb.le, le_rfl⟩]
          exact hall_higher j b ⟨hbIoo, hbS.1⟩
        rw [cont_deriv_eq_of_eqOn_Ioo hf hyb hp n ⟨le_rfl, hyb.le⟩, hdn, Polynomial.eval_zero]
  obtain ⟨p, hp⟩ := poly_of_iteratedDeriv_eq_zero_on_Ioo huv n f hf hall_Ioo
  obtain ⟨x, hxIoo, hxP⟩ := hne
  let δ := min (x - u) (v - x)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hxIoo.1) (sub_pos.mpr hxIoo.2)
  have hloc : x ∈ locPoly f := by
    refine ⟨δ, hδ, p, fun y hy => hp y ⟨?_, ?_⟩⟩
    · linarith [min_le_left (x - u) (v - x), hy.1]
    · linarith [min_le_right (x - u) (v - x), hy.2]
  exact hxP hloc

/-- A node in the Cantor tree at depth `k`. -/
structure Node (f : ℝ → ℝ) (k : ℕ) where
  lo : ℝ
  hi : ℝ
  hlt : lo < hi
  δ : ℝ
  hδ : 0 < δ
  hP : (Ioo lo hi ∩ nonPolySet f).Nonempty
  hbd : ∀ y ∈ Icc lo hi, δ ≤ |iteratedDeriv k f y|

lemma exists_subnode {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {u v : ℝ} (huv : u < v) (hne : (Ioo u v ∩ nonPolySet f).Nonempty) (k : ℕ) :
    ∃ N : Node f k, u < N.lo ∧ N.hi < v := by
  obtain ⟨x, ⟨hxIoo, hxP⟩, hnz⟩ := nonPolySet_deriv_ne_zero hf huv hne k
  have hpos : 0 < |iteratedDeriv k f x| / 2 := by positivity
  have hcont : Continuous (fun y : ℝ => |iteratedDeriv k f y|) :=
    (hf.continuous_iteratedDeriv k (by exact_mod_cast le_top)).abs
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
    (|iteratedDeriv k f x| / 2) hpos
  let r' := min (r / 2) (min ((x - u) / 2) ((v - x) / 2))
  have hr' : 0 < r' := lt_min (by linarith) (lt_min (by linarith [hxIoo.1]) (by linarith [hxIoo.2]))
  refine ⟨{
    lo := x - r'
    hi := x + r'
    hlt := by linarith
    δ := |iteratedDeriv k f x| / 2
    hδ := hpos
    hP := ⟨x, ⟨by linarith, by linarith⟩, hxP⟩
    hbd := fun y hy => by
      have hdist : dist y x < r := by
        rw [Real.dist_eq, abs_lt]
        have hrr : r' ≤ r / 2 := min_le_left _ _
        constructor <;> linarith [hy.1, hy.2]
      have hclose := hball hdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith [hclose.1]
  }, ?_, ?_⟩
  · have hr1 : r' ≤ (x - u) / 2 :=
      (min_le_right (r / 2) _).trans (min_le_left ((x - u) / 2) ((v - x) / 2))
    linarith [hxIoo.1]
  · have hr2 : r' ≤ (v - x) / 2 :=
      (min_le_right (r / 2) _).trans (min_le_right ((x - u) / 2) ((v - x) / 2))
    linarith [hxIoo.2]

noncomputable def mkRoot {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hne : (nonPolySet f).Nonempty) : Node f 0 :=
  Classical.choice (by
    obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨N, -, -⟩ := exists_subnode hf (by linarith : p₀ - 1 < p₀ + 1)
      ⟨p₀, ⟨by linarith, by linarith⟩, hp₀⟩ 0
    exact ⟨N⟩ : Nonempty (Node f 0))

lemma exists_split {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {k : ℕ} (N : Node f k) :
    ∃ N₀ N₁ : Node f (k + 1),
      N.lo < N₀.lo ∧ N₀.hi < N₁.lo ∧ N₁.hi < N.hi := by
  obtain ⟨p, hpIoo, hpP⟩ := N.hP
  let ε := min (p - N.lo) (N.hi - p)
  have hε : 0 < ε := lt_min (sub_pos.mpr hpIoo.1) (sub_pos.mpr hpIoo.2)
  obtain ⟨q, hqP, hqp, hdist⟩ := nonPolySet_no_isolated hf hpP hε
  have hqIoo : q ∈ Ioo N.lo N.hi := by
    constructor
    · linarith [neg_le_abs (q - p), lt_of_lt_of_le hdist (min_le_left _ _)]
    · linarith [le_abs_self (q - p), lt_of_lt_of_le hdist (min_le_right _ _)]
  let a := min p q
  let b := max p q
  have hab : a < b := by
    rcases lt_or_gt_of_ne hqp with h | h
    · simp [a, b, min_eq_right h.le, max_eq_left h.le, h]
    · simp [a, b, min_eq_left h.le, max_eq_right h.le, h]
  have haIoo : a ∈ Ioo N.lo N.hi := by
    rcases le_total p q with h | h
    · simpa [a, min_eq_left h] using hpIoo
    · simpa [a, min_eq_right h] using hqIoo
  have hbIoo : b ∈ Ioo N.lo N.hi := by
    rcases le_total p q with h | h
    · simpa [b, max_eq_right h] using hqIoo
    · simpa [b, max_eq_left h] using hpIoo
  have haP : a ∈ nonPolySet f := by
    rcases le_total p q with h | h
    · simpa [a, min_eq_left h] using hpP
    · simpa [a, min_eq_right h] using hqP
  have hbP : b ∈ nonPolySet f := by
    rcases le_total p q with h | h
    · simpa [b, max_eq_right h] using hqP
    · simpa [b, max_eq_left h] using hpP
  let m := (a + b) / 2
  have hm1 : a < m := by simp only [m]; linarith
  have hm2 : m < b := by simp only [m]; linarith
  obtain ⟨N₀, h0lo, h0hi⟩ := exists_subnode hf (lt_trans haIoo.1 hm1)
    ⟨a, ⟨haIoo.1, hm1⟩, haP⟩ (k + 1)
  obtain ⟨N₁, h1lo, h1hi⟩ := exists_subnode hf (lt_trans hm2 hbIoo.2)
    ⟨b, ⟨hm2, hbIoo.2⟩, hbP⟩ (k + 1)
  exact ⟨N₀, N₁, h0lo, lt_trans h0hi h1lo, h1hi⟩

noncomputable def splitLeft {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {k : ℕ} (N : Node f k) : Node f (k + 1) :=
  (exists_split hf N).choose

noncomputable def splitRight {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {k : ℕ} (N : Node f k) : Node f (k + 1) :=
  (exists_split hf N).choose_spec.choose

lemma split_spec {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {k : ℕ} (N : Node f k) :
    N.lo < (splitLeft hf N).lo ∧ (splitLeft hf N).hi < (splitRight hf N).lo ∧
      (splitRight hf N).hi < N.hi :=
  (exists_split hf N).choose_spec.choose_spec

noncomputable def tree {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hne : (nonPolySet f).Nonempty) : (k : ℕ) → (Fin k → Bool) → Node f k
  | 0, _ => mkRoot hf hne
  | k + 1, w =>
    let anc := tree hf hne k (fun i => w i.castSucc)
    if w (Fin.last k) then splitRight hf anc else splitLeft hf anc

lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let d : ℕ → Bool := fun n => !(g n n)
  obtain ⟨m, hm⟩ := hg d
  have h1 : g m m = d m := congrFun hm m
  have h2 : d m = !(g m m) := rfl
  rw [h2] at h1
  cases h : g m m <;> simp [h] at h1

theorem countablySupersmooth_isPolynomialFun (f : ℝ → ℝ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hcs : OMA.S_mo_182325_c2.CountablySupersmooth f) :
    OMA.S_mo_182325_c2.IsPolynomialFun f := by
  by_contra hnp
  have hne : (nonPolySet f).Nonempty := nonPolySet_nonempty hnp
  let T := tree hf hne
  let δmin : ℕ → ℝ := fun k =>
    (Finset.univ : Finset (Fin k → Bool)).inf' Finset.univ_nonempty (fun w => (T k w).δ)
  have hδpos : ∀ k : ℕ, 0 < δmin k := by
    intro k
    rw [Finset.lt_inf'_iff]
    intro w _
    exact (T k w).hδ
  let a : ℕ → ℝ := fun k => 1 / δmin k
  have hbranch : ∀ σ : ℕ → Bool,
      ∃ x : ℝ, ∀ k : ℕ, x ∈ Icc (T k (fun i => σ i.1)).lo (T k (fun i => σ i.1)).hi := by
    intro σ
    let I : ℕ → Set ℝ := fun k => Icc (T k (fun i => σ i.1)).lo (T k (fun i => σ i.1)).hi
    have hanti : ∀ k : ℕ, I (k + 1) ⊆ I k := by
      intro k x hx
      have hsp := split_spec hf (T k (fun i => σ i.1))
      have hloL := (splitLeft hf (T k (fun i => σ i.1))).hlt
      have hloR := (splitRight hf (T k (fun i => σ i.1))).hlt
      simp only [I, T, tree, Fin.val_castSucc, Fin.val_last] at hx ⊢
      cases hσ : σ k
      · simp only [hσ, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hx
        exact ⟨by linarith [hsp.1, hx.1], by linarith [hsp.2.1, hsp.2.2, hloR, hx.2]⟩
      · simp only [hσ, ↓reduceIte, mem_Icc] at hx
        exact ⟨by linarith [hsp.1, hsp.2.1, hloL, hx.1], by linarith [hsp.2.2, hx.2]⟩
    have hneI : (⋂ k, I k).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I hanti
        (fun k => ⟨(T k (fun i => σ i.1)).lo, le_rfl, (T k (fun i => σ i.1)).hlt.le⟩)
        isCompact_Icc (fun _ => isClosed_Icc)
    obtain ⟨x, hx⟩ := hneI
    exact ⟨x, fun k => mem_iInter.mp hx k⟩
  choose pt hpt using hbranch
  have hinj : Function.Injective pt := by
    intro σ τ heq
    by_contra hne_st
    have hex : ∃ n : ℕ, σ n ≠ τ n := Function.ne_iff.mp hne_st
    let k := Nat.find hex
    have hk : σ k ≠ τ k := Nat.find_spec hex
    have hprev : (fun i : Fin k => σ i.1) = (fun i : Fin k => τ i.1) := by
      funext i
      by_contra hni
      exact Nat.find_min hex i.2 hni
    have hxσ := hpt σ (k + 1)
    have hxτ := hpt τ (k + 1)
    rw [heq] at hxσ
    simp only [T, tree, Fin.val_castSucc, Fin.val_last] at hxσ hxτ
    rw [hprev] at hxσ
    have hsp := split_spec hf (tree hf hne k (fun i => τ i.1))
    cases h1 : σ k <;> cases h2 : τ k
    · exact hk (by rw [h1, h2])
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hxσ
      simp only [h2, ↓reduceIte, mem_Icc] at hxτ
      linarith [hsp.2.1, hxσ.2, hxτ.1]
    · simp only [h1, ↓reduceIte, mem_Icc] at hxσ
      simp only [h2, Bool.false_eq_true, ↓reduceIte, mem_Icc] at hxτ
      linarith [hsp.2.1, hxσ.1, hxτ.2]
    · exact hk (by rw [h1, h2])
  have hbad : ∀ σ : ℕ → Bool,
      pt σ ∈ {x : ℝ | ¬ Tendsto (fun n => a n * iteratedDeriv n f x) atTop (𝓝 0)} := by
    intro σ hlim
    have hge : ∀ k : ℕ, (1 : ℝ) ≤ |a k * iteratedDeriv k f (pt σ)| := by
      intro k
      have hbd := (T k (fun i => σ i.1)).hbd (pt σ) (hpt σ k)
      have hle : δmin k ≤ (T k (fun i => σ i.1)).δ :=
        Finset.inf'_le _ (Finset.mem_univ _)
      have hdp := hδpos k
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hdp)]
      calc (1 : ℝ) = (1 / δmin k) * δmin k := by field_simp
        _ ≤ (1 / δmin k) * |iteratedDeriv k f (pt σ)| := by
            gcongr
            exact le_trans hle hbd
    have hnorm : Tendsto (fun k => |a k * iteratedDeriv k f (pt σ)|) atTop (𝓝 0) := by
      simpa using hlim.abs
    have h1le0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hnorm hge
    linarith
  have hcnt : Countable (ℕ → Bool) := by
    have hsub_cnt := hcs a
    have : Countable {x : ℝ | ¬ Tendsto (fun n => a n * iteratedDeriv n f x) atTop (𝓝 0)} :=
      hsub_cnt.to_subtype
    exact Function.Injective.countable (f := fun σ => (⟨pt σ, hbad σ⟩ :
      {x : ℝ | ¬ Tendsto (fun n => a n * iteratedDeriv n f x) atTop (𝓝 0)}))
      (fun σ τ h => hinj (congrArg Subtype.val h))
  exact not_countable_nat_bool hcnt

end countable1d

section higherDim

lemma higherDim_lebesgue_baire (d : ℕ) (hd : 1 ≤ d) :
    (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
      OMA.S_mo_182325_c2.LebesgueSupersmoothNd F ∧ ¬ OMA.S_mo_182325_c2.IsMvPolynomialFun F) ∧
    (∃ F : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧
      OMA.S_mo_182325_c2.BaireSupersmoothNd F ∧ ¬ OMA.S_mo_182325_c2.IsMvPolynomialFun F) := by
  obtain ⟨f, hf, h0, h1, hderiv⟩ := exists_bump
  let i₀ : Fin d := ⟨0, hd⟩
  let π : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i₀
  let F : (Fin d → ℝ) → ℝ := f ∘ π
  have hF_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F := hf.comp π.contDiff
  have hF_not_poly : ¬ OMA.S_mo_182325_c2.IsMvPolynomialFun F := by
    rintro ⟨p, hp⟩
    let q : ℝ[X] := MvPolynomial.aeval (fun i : Fin d => if i = i₀ then Polynomial.X else 0) p
    apply not_poly h0 h1
    refine ⟨q, fun t => ?_⟩
    let x : Fin d → ℝ := fun i => if i = i₀ then t else 0
    have hFx : F x = f t := by simp [F, π, x]
    have hqx : q.eval t = MvPolynomial.eval x p := by
      have hcomp :
          (Polynomial.aeval (R := ℝ) t).comp
            (MvPolynomial.aeval (fun i : Fin d => if i = i₀ then (Polynomial.X : ℝ[X]) else 0)) =
          MvPolynomial.aeval x := by
        ext i
        by_cases hi : i = i₀ <;> simp [x, hi]
      have h1 := AlgHom.congr_fun hcomp p
      simpa [q, Polynomial.coe_aeval_eq_eval, MvPolynomial.coe_aeval_eq_eval] using h1
    rw [← hFx, hp x, ← hqx]
  have hF_tendsto : ∀ (a : ℕ → ℝ) (x : Fin d → ℝ), x i₀ ∈ Cᶜ →
      Tendsto (fun n => a n * ‖iteratedFDeriv ℝ n F x‖) atTop (𝓝 0) := by
    intro a x hx
    simp only [C, mem_compl_iff, mem_iInter, not_forall] at hx
    obtain ⟨n, hn⟩ := hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    have hcomp : iteratedFDeriv ℝ m F x =
        (iteratedFDeriv ℝ m f (π x)).compContinuousLinearMap (fun _ => π) :=
      π.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)
    have hzero1 : iteratedDeriv m f (π x) = 0 := zero_off_K hf h0 hderiv n (x i₀) hn m hm
    have hzero2 : iteratedFDeriv ℝ m f (π x) = 0 := by
      rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hzero1, norm_zero]
    have hzero3 :
        (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℝ).compContinuousLinearMap
          (fun _ => π) = 0 := by
      ext v
      simp
    rw [hcomp, hzero2, hzero3, norm_zero, mul_zero]
  have hcyl_null : volume {x : Fin d → ℝ | x i₀ ∈ C} = 0 := by
    have heq : {x : Fin d → ℝ | x i₀ ∈ C} =
        Set.univ.pi (fun i : Fin d => if i = i₀ then C else Set.univ) := by
      ext x
      simp only [mem_ofPred_eq, mem_univ_pi]
      constructor
      · intro hx i
        by_cases hi : i = i₀
        · subst hi; simpa using hx
        · simp [hi]
      · intro hx
        simpa using hx i₀
    rw [heq, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [C_null])
  have hcyl_res : {x : Fin d → ℝ | x i₀ ∈ Cᶜ} ∈ residual (Fin d → ℝ) := by
    have hopen : IsOpen ((fun x : Fin d → ℝ => x i₀) ⁻¹' Cᶜ) :=
      C_closed.isOpen_compl.preimage (continuous_apply i₀)
    have hdense : Dense ((fun x : Fin d → ℝ => x i₀) ⁻¹' Cᶜ) :=
      C_compl_dense.preimage (isOpenMap_eval i₀)
    exact residual_of_dense_open hopen hdense
  refine ⟨⟨F, hF_smooth, fun a => ?_, hF_not_poly⟩, ⟨F, hF_smooth, fun a => ?_, hF_not_poly⟩⟩
  · have hae : {x : Fin d → ℝ | x i₀ ∈ Cᶜ} ∈ ae (volume : Measure (Fin d → ℝ)) := by
      rw [mem_ae_iff]
      have : {x : Fin d → ℝ | x i₀ ∈ Cᶜ}ᶜ = {x : Fin d → ℝ | x i₀ ∈ C} := by ext x; simp
      rw [this]
      exact hcyl_null
    exact Filter.eventually_of_mem hae (fun x hx => hF_tendsto a x hx)
  · exact Filter.eventually_of_mem hcyl_res (fun x hx => hF_tendsto a x hx)

lemma multilinear_line_is_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ) (v₀ w : E) :
    ∃ p : ℝ[X], ∀ s : ℝ, M (fun _ => v₀ + s • w) = p.eval s := by
  let p : ℝ[X] := ∑ S : Finset (Fin k),
    Polynomial.C (M (fun i => if i ∈ S then w else v₀)) * Polynomial.X ^ S.card
  refine ⟨p, fun s => ?_⟩
  have h1 : M (fun _ => v₀ + s • w) =
      ∑ S : Finset (Fin k), M (fun i => if i ∈ S then s • w else v₀) := by
    have hadd : (fun _ : Fin k => v₀ + s • w) = (fun _ : Fin k => s • w) + (fun _ : Fin k => v₀) := by
      funext i; exact add_comm _ _
    rw [hadd]
    have hmap := M.toMultilinearMap.map_add_univ (fun _ : Fin k => s • w) (fun _ : Fin k => v₀)
    change M.toMultilinearMap ((fun _ : Fin k => s • w) + fun _ : Fin k => v₀) = _
    rw [hmap]
    refine Finset.sum_congr rfl fun S _ => ?_
    rfl
  rw [h1]
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hsmul : (fun i : Fin k => if i ∈ S then s • w else v₀) =
      (fun i : Fin k => (if i ∈ S then s else 1) • (if i ∈ S then w else v₀)) := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hsmul, M.map_smul_univ, smul_eq_mul, mul_comm]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp

lemma multilinear_diag_is_mvPoly {d k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℝ) ℝ) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ v : Fin d → ℝ, M (fun _ => v) = MvPolynomial.eval v P := by
  let e : Fin d → (Fin d → ℝ) := fun j => Pi.single j 1
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ α : Fin k → Fin d,
      MvPolynomial.C (M (fun i => e (α i))) * ∏ i : Fin k, MvPolynomial.X (α i)
  refine ⟨P, fun v => ?_⟩
  have hv : v = ∑ j : Fin d, v j • e j := by
    funext j
    simp [e, Pi.single_apply]
  have h1 : M (fun _ : Fin k => v) =
      ∑ α : Fin k → Fin d, M (fun i => v (α i) • e (α i)) := by
    conv_lhs => rw [hv]
    exact M.toMultilinearMap.map_sum (g := fun (_ : Fin k) (j : Fin d) => v j • e j)
  rw [h1]
  simp only [P, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [M.map_smul_univ, smul_eq_mul, mul_comm]

theorem higherDim_countablySupersmooth_isMvPoly (d : ℕ)
    (F : (Fin d → ℝ) → ℝ)
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (hcs : OMA.S_mo_182325_c2.CountablySupersmoothNd F) :
    OMA.S_mo_182325_c2.IsMvPolynomialFun F := by
  have hline : ∀ v : Fin d → ℝ,
      OMA.S_mo_182325_c2.IsPolynomialFun (fun t : ℝ => F (t • v)) := by
    intro v
    by_cases hv : v = 0
    · refine ⟨Polynomial.C (F 0), fun t => ?_⟩
      simp [hv]
    · let L : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
      let g : ℝ → ℝ := F ∘ L
      have hg_eq : g = fun t : ℝ => F (t • v) := by funext t; simp [g, L]
      rw [← hg_eq]
      have hg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := hF.comp L.contDiff
      apply countablySupersmooth_isPolynomialFun g hg_smooth
      intro b
      let a : ℕ → ℝ := fun n => b n * ‖v‖ ^ n
      have hbad_sub :
          {t : ℝ | ¬ Tendsto (fun n => b n * iteratedDeriv n g t) atTop (𝓝 0)} ⊆
          (fun t : ℝ => t • v) ⁻¹'
            {x : Fin d → ℝ | ¬ Tendsto (fun n => a n * ‖iteratedFDeriv ℝ n F x‖) atTop (𝓝 0)} := by
        intro t ht hlim
        apply ht
        rw [tendsto_zero_iff_norm_tendsto_zero] at hlim ⊢
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
        have hcomp : iteratedFDeriv ℝ n g t =
            (iteratedFDeriv ℝ n F (t • v)).compContinuousLinearMap (fun _ => L) := by
          simpa [L] using L.iteratedFDeriv_comp_right hF t (by exact_mod_cast le_top)
        have hder : iteratedDeriv n g t = iteratedFDeriv ℝ n F (t • v) (fun _ => v) := by
          rw [iteratedDeriv_eq_iteratedFDeriv, hcomp]
          simp [L]
        have hbd : ‖iteratedDeriv n g t‖ ≤ ‖iteratedFDeriv ℝ n F (t • v)‖ * ‖v‖ ^ n := by
          rw [hder]
          simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
            (iteratedFDeriv ℝ n F (t • v)).le_opNorm (fun _ : Fin n => v)
        calc ‖b n * iteratedDeriv n g t‖
            = ‖b n‖ * ‖iteratedDeriv n g t‖ := norm_mul _ _
          _ ≤ ‖b n‖ * (‖iteratedFDeriv ℝ n F (t • v)‖ * ‖v‖ ^ n) := by gcongr
          _ = ‖a n * ‖iteratedFDeriv ℝ n F (t • v)‖‖ := by
              simp only [a, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
              ring
      exact ((hcs a).preimage (smul_left_injective ℝ hv)).mono hbad_sub
  have hline_deriv : ∀ (v : Fin d → ℝ) (k : ℕ),
      iteratedDeriv k (fun t : ℝ => F (t • v)) 0 = iteratedFDeriv ℝ k F 0 (fun _ => v) := by
    intro v k
    let L : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
    have hcomp : iteratedFDeriv ℝ k (F ∘ L) 0 =
        (iteratedFDeriv ℝ k F (L 0)).compContinuousLinearMap (fun _ => L) :=
      L.iteratedFDeriv_comp_right hF 0 (by exact_mod_cast le_top)
    have hFL : F ∘ L = fun t : ℝ => F (t • v) := by funext t; simp [L]
    rw [← hFL, iteratedDeriv_eq_iteratedFDeriv, hcomp]
    simp [L]
  let Aset : ℕ → Set (Fin d → ℝ) := fun N =>
    {v : Fin d → ℝ | ∀ k : ℕ, N < k → iteratedFDeriv ℝ k F 0 (fun _ => v) = 0}
  have hA_closed : ∀ N : ℕ, IsClosed (Aset N) := by
    intro N
    have heq : Aset N = ⋂ k : ℕ, ⋂ _ : N < k,
        {v : Fin d → ℝ | iteratedFDeriv ℝ k F 0 (fun _ => v) = 0} := by
      ext v; simp [Aset]
    rw [heq]
    refine isClosed_iInter fun k => isClosed_iInter fun _ => ?_
    exact isClosed_eq ((iteratedFDeriv ℝ k F 0).cont.comp (continuous_pi fun _ => continuous_id))
      continuous_const
  have hA_cover : (⋃ N : ℕ, Aset N) = Set.univ := by
    ext v
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨p, hp⟩ := hline v
    refine ⟨p.natDegree, fun k hk => ?_⟩
    rw [← hline_deriv v k]
    have hfun : (fun t : ℝ => F (t • v)) = fun t => p.eval t := funext hp
    rw [hfun, iteratedDeriv_poly_eval, poly_eval_coeff_deriv,
      Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  have hdense : Dense (⋃ N : ℕ, interior (Aset N)) :=
    dense_iUnion_interior_of_closed hA_closed hA_cover
  obtain ⟨v₀, hv₀⟩ := hdense.nonempty
  obtain ⟨N₀, hv₀N⟩ := mem_iUnion.mp hv₀
  have hall_vanish : ∀ (k : ℕ), N₀ < k → ∀ v : Fin d → ℝ,
      iteratedFDeriv ℝ k F 0 (fun _ => v) = 0 := by
    intro k hk v
    let w := v - v₀
    obtain ⟨p, hp⟩ := multilinear_line_is_poly (iteratedFDeriv ℝ k F 0) v₀ w
    have hopen : IsOpen (interior (Aset N₀)) := isOpen_interior
    have hcont : Continuous (fun s : ℝ => v₀ + s • w) := by fun_prop
    have hpre : IsOpen ((fun s : ℝ => v₀ + s • w) ⁻¹' interior (Aset N₀)) :=
      hopen.preimage hcont
    have h0mem : (0 : ℝ) ∈ (fun s : ℝ => v₀ + s • w) ⁻¹' interior (Aset N₀) := by
      simpa using hv₀N
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0mem
    have hp0 : p = 0 := by
      apply poly_eq_of_eqOn_Ioo (a := -ε) (b := ε) (by linarith)
      intro s hs
      have hsmem : s ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact hs
      have hvs : v₀ + s • w ∈ Aset N₀ := interior_subset (hball hsmem)
      rw [← hp s, Polynomial.eval_zero]
      exact hvs k hk
    have h1 := hp 1
    rw [hp0, Polynomial.eval_zero, one_smul] at h1
    simpa [w] using h1
  have hF_formula : ∀ v : Fin d → ℝ,
      F v = ∑ k ∈ Finset.range (N₀ + 1),
        (1 / (k.factorial : ℝ)) * iteratedFDeriv ℝ k F 0 (fun _ => v) := by
    intro v
    obtain ⟨p, hp⟩ := hline v
    have hFv : F v = p.eval 1 := by simpa using hp 1
    rw [hFv, Polynomial.eval_eq_sum_range]
    have hfun : (fun t : ℝ => F (t • v)) = fun t => p.eval t := funext hp
    have hcoeff : ∀ k : ℕ, p.coeff k =
        (1 / (k.factorial : ℝ)) * iteratedFDeriv ℝ k F 0 (fun _ => v) := by
      intro k
      have h1 : iteratedFDeriv ℝ k F 0 (fun _ => v) = (k.factorial : ℝ) * p.coeff k := by
        rw [← hline_deriv v k, hfun, iteratedDeriv_poly_eval, poly_eval_coeff_deriv]
      have hnf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [h1]
      field_simp
    let M := max p.natDegree N₀
    have hsum1 : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * 1 ^ i =
        ∑ i ∈ Finset.range (M + 1), p.coeff i := by
      simp only [one_pow, mul_one]
      apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_left _ _) 1))
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hsum2 : ∑ i ∈ Finset.range (N₀ + 1), p.coeff i =
        ∑ i ∈ Finset.range (M + 1), p.coeff i := by
      apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_right _ _) 1))
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      rw [hcoeff k, hall_vanish k (by omega) v, mul_zero]
    rw [hsum1, ← hsum2]
    refine Finset.sum_congr rfl fun k _ => hcoeff k
  choose Pk hPk using fun k : ℕ => multilinear_diag_is_mvPoly (iteratedFDeriv ℝ k F 0)
  refine ⟨∑ k ∈ Finset.range (N₀ + 1), MvPolynomial.C (1 / (k.factorial : ℝ)) * Pk k, fun v => ?_⟩
  rw [hF_formula v]
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hPk k v]

end higherDim

end OMA.P_mo_182325_c2

open OMA.P_mo_182325_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_182325_c2.main := by
  obtain ⟨f, hf, h0, h1, hd⟩ := exists_bump
  refine ⟨⟨f, hf, fun a => ?_, not_poly h0 h1⟩, ⟨f, hf, fun a => ?_, not_poly h0 h1⟩,
    countablySupersmooth_isPolynomialFun, fun d hd1 => ?_⟩
  · have : Cᶜ ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 C_null
    exact Filter.eventually_of_mem this (fun x hx => tendsto_off_C hf h0 hd a hx)
  · exact Filter.eventually_of_mem C_compl_residual (fun x hx => tendsto_off_C hf h0 hd a hx)
  · obtain ⟨hL, hB⟩ := higherDim_lebesgue_baire d hd1
    exact ⟨hL, hB, higherDim_countablySupersmooth_isMvPoly d⟩
