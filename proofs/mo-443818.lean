import OMAStatements.S_mo_443818
import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.W264

theorem ftc (f f' : ℝ → ℝ) (hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt f (f' x) x)
    (hi : IntegrableOn f' (Ioi 0)) (ht : Tendsto f atTop (𝓝 0)) :
    ∫ x in Ioi (0:ℝ), f' x = - f 0 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]; ring

theorem tconv {f g : ℝ → ℝ} {a : ℝ} (h : Tendsto g atTop (𝓝 a)) (hfg : ∀ x, f x = g x)
    (ha : a = 0) : Tendsto f atTop (𝓝 0) := by
  subst ha; exact h.congr (fun x => (hfg x).symm)

theorem dconv {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (hab : a = b) :
    HasDerivAt f b x := hab ▸ h

theorem norm_id (lam : ℝ) (u du : ℝ → ℝ) (hu : OMA.S_mo_443818.Mode lam u du)
    (hU : IntegrableOn (fun x => u x^2) (Ioi 0)) :
    ∫ x in Ioi (0:ℝ), u x^2 = du 0 * du 0 + lam * (u 0 * u 0) := by
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt
      (fun y => -(du y * du y - (y - lam) * (u y * u y))) (u x^2) x := by
    intro x hx
    have h1 := hu.first x hx
    have h2 := hu.second x hx
    exact dconv (((h2.mul h2).sub ((hasDerivAt_id' x |>.sub_const lam).mul (h1.mul h1))).neg)
      (by simp only [Pi.mul_apply]; ring)
  have ht : Tendsto (fun y => -(du y * du y - (y - lam) * (u y * u y))) atTop (𝓝 0) :=
    tconv (((hu.derivDecay.mul hu.derivDecay).sub ((hu.linearDecay.mul hu.decay).sub
      (tendsto_const_nhds (x := lam) |>.mul (hu.decay.mul hu.decay)))).neg)
      (fun y => by ring) (by ring)
  rw [ftc _ _ hd hU ht]; ring

theorem inner_id (lam μ : ℝ) (u du v dv : ℝ → ℝ) (hu : OMA.S_mo_443818.Mode lam u du)
    (hv : OMA.S_mo_443818.Mode μ v dv) (hne : lam ≠ μ)
    (hi : IntegrableOn (fun x => u x*v x) (Ioi 0)) :
    ∫ x in Ioi (0:ℝ), u x*v x = -((du 0 * v 0 - u 0 * dv 0) / (μ - lam)) := by
  have hD : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt
      (fun y => (du y * v y - u y * dv y) / (μ - lam)) (u x * v x) x := by
    intro x hx
    have h1 := hu.first x hx
    have h2 := hu.second x hx
    have h3 := hv.first x hx
    have h4 := hv.second x hx
    exact dconv (((h2.mul h3).sub (h1.mul h4)).div_const (μ - lam))
      (by (try simp only [Pi.mul_apply, Pi.sub_apply]); field_simp; ring)
  have ht : Tendsto (fun y => (du y * v y - u y * dv y) / (μ - lam)) atTop (𝓝 0) :=
    tconv (((hu.derivDecay.mul hv.decay).sub (hu.decay.mul hv.derivDecay)).div_const (μ - lam))
      (fun y => rfl) (by ring)
  rw [ftc _ _ hd hi ht]

theorem moment_id (lam μ : ℝ) (u du v dv : ℝ → ℝ) (hu : OMA.S_mo_443818.Mode lam u du)
    (hv : OMA.S_mo_443818.Mode μ v dv) (hne : lam ≠ μ)
    (hj : IntegrableOn (fun x => x*u x*v x) (Ioi 0)) :
    ∫ x in Ioi (0:ℝ), x*u x*v x = -(0 * (du 0 * v 0 - u 0 * dv 0) / (μ - lam)
      - 2 / (μ - lam)^2 * (0 * u 0 * v 0 - (du 0 * v 0 - u 0 * dv 0) / (μ - lam)
        - (lam + μ) / 2 * (u 0 * v 0) - du 0 * dv 0)) := by
  have hD : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt
      (fun y => y * (du y * v y - u y * dv y) / (μ - lam)
        - 2 / (μ - lam)^2 * (y * u y * v y - (du y * v y - u y * dv y) / (μ - lam)
          - (lam + μ) / 2 * (u y * v y) - du y * dv y)) (x * u x * v x) x := by
    intro x hx
    have h1 := hu.first x hx
    have h2 := hu.second x hx
    have h3 := hv.first x hx
    have h4 := hv.second x hx
    have hW := (h2.mul h3).sub (h1.mul h4)
    have hx' := hasDerivAt_id' x
    exact dconv (((hx'.mul hW).div_const (μ - lam)).sub
      ((((((hx'.mul h1).mul h3).sub (hW.div_const (μ - lam))).sub
        ((h1.mul h3).const_mul ((lam + μ) / 2))).sub (h2.mul h4)).const_mul (2 / (μ - lam)^2)))
      (by (try simp only [Pi.mul_apply, Pi.sub_apply]); field_simp; ring)
  have ht : Tendsto (fun y => y * (du y * v y - u y * dv y) / (μ - lam)
        - 2 / (μ - lam)^2 * (y * u y * v y - (du y * v y - u y * dv y) / (μ - lam)
          - (lam + μ) / 2 * (u y * v y) - du y * dv y)) atTop (𝓝 0) := by
    have hW := (hu.derivDecay.mul hv.decay).sub (hu.decay.mul hv.derivDecay)
    have hxW := (hu.linearDerivDecay.mul hv.decay).sub (hu.linearDecay.mul hv.derivDecay)
    exact tconv ((hxW.div_const (μ - lam)).sub
      (((((hu.linearDecay.mul hv.decay).sub (hW.div_const (μ - lam))).sub
        ((hu.decay.mul hv.decay).const_mul ((lam + μ) / 2))).sub
          (hu.derivDecay.mul hv.derivDecay)).const_mul (2 / (μ - lam)^2)))
      (fun y => by ring) (by ring)
  rw [ftc _ _ hd hj ht]

theorem stair_bounds (x : ℝ) (hx : 0 < x) :
    0 ≤ OMA.S_mo_443818.stair x ∧ OMA.S_mo_443818.stair x ≤ 2 * x ∧
    |OMA.S_mo_443818.stair x - (2 * x - 0)| ≤ 4 ∧
    |OMA.S_mo_443818.stair x - (2 * x - 2)| ≤ 2 := by
  unfold OMA.S_mo_443818.stair
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rcases le_total ((⌊x⌋ : ℝ) - 1) 0 with h | h
  · rw [max_eq_left h]
    refine ⟨by norm_num, by linarith, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  · rw [max_eq_right h]
    refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem stair_meas : Measurable OMA.S_mo_443818.stair := by
  unfold OMA.S_mo_443818.stair
  have : Measurable (fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ)) :=
    (measurable_from_top (f := fun z : ℤ => (z : ℝ))).comp Int.measurable_floor
  exact measurable_const.mul (measurable_const.max (this.sub measurable_const))

theorem main_bound (lam μ : ℝ) (u du v dv : ℝ → ℝ) (hu : OMA.S_mo_443818.Mode lam u du)
    (hv : OMA.S_mo_443818.Mode μ v dv)
    (hi : IntegrableOn (fun x => u x*v x) (Ioi 0))
    (hj : IntegrableOn (fun x => x*u x*v x) (Ioi 0))
    (hU : IntegrableOn (fun x => u x^2) (Ioi 0))
    (hV : IntegrableOn (fun x => v x^2) (Ioi 0))
    (nU : (∫ x in Ioi (0:ℝ), u x^2) = 1)
    (nV : (∫ x in Ioi (0:ℝ), v x^2) = 1) (c K : ℝ) (hK : 0 ≤ K)
    (hpt : ∀ x : ℝ, 0 < x → |OMA.S_mo_443818.stair x - (2 * x - c)| ≤ K) :
    |(∫ x in Ioi (0:ℝ), OMA.S_mo_443818.stair x*u x*v x) -
      (2 * (∫ x in Ioi (0:ℝ), x*u x*v x) - c * (∫ x in Ioi (0:ℝ), u x*v x))| ≤ K := by
  have hcu : ContinuousOn u (Ioi 0) := fun x hx =>
    (hu.first x (Ioi_subset_Ici_self hx)).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Ioi 0) := fun x hx =>
    (hv.first x (Ioi_subset_Ici_self hx)).continuousAt.continuousWithinAt
  have hsi : IntegrableOn (fun x => OMA.S_mo_443818.stair x*u x*v x) (Ioi 0) := by
    refine Integrable.mono' (hj.norm.const_mul 2) ?_ ?_
    · exact ((stair_meas.aestronglyMeasurable.mul
        (hcu.aestronglyMeasurable measurableSet_Ioi)).mul
        (hcv.aestronglyMeasurable measurableSet_Ioi))
    · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_)
      obtain ⟨b0, b1, -, -⟩ := stair_bounds x hx
      have hx0 : (0:ℝ) < x := hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg b0, abs_of_pos hx0]
      have := mul_nonneg (abs_nonneg (u x)) (abs_nonneg (v x))
      nlinarith
  have heq : (∫ x in Ioi (0:ℝ), OMA.S_mo_443818.stair x*u x*v x) -
      (2 * (∫ x in Ioi (0:ℝ), x*u x*v x) - c * (∫ x in Ioi (0:ℝ), u x*v x)) =
      ∫ x in Ioi (0:ℝ), (OMA.S_mo_443818.stair x*u x*v x -
        (2 * (x*u x*v x) - c * (u x*v x))) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hj.const_mul 2) (hi.const_mul c),
      ]
    exact (integral_sub hsi ((hj.const_mul 2).sub (hi.const_mul c))).symm
  rw [heq, ← Real.norm_eq_abs]
  have hg : IntegrableOn (fun x => K / 2 * (u x^2 + v x^2)) (Ioi 0) :=
    (hU.add hV).const_mul (K / 2)
  calc ‖∫ x in Ioi (0:ℝ), (OMA.S_mo_443818.stair x*u x*v x -
        (2 * (x*u x*v x) - c * (u x*v x)))‖
      ≤ ∫ x in Ioi (0:ℝ), K / 2 * (u x^2 + v x^2) := by
        refine norm_integral_le_of_norm_le hg
          (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_))
        have hp := hpt x hx
        have e : OMA.S_mo_443818.stair x*u x*v x - (2 * (x*u x*v x) - c * (u x*v x)) =
            (OMA.S_mo_443818.stair x - (2 * x - c)) * (u x * v x) := by ring
        rw [e, Real.norm_eq_abs, abs_mul]
        have h2 : |u x * v x| ≤ (u x^2 + v x^2) / 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u x + v x), sq_nonneg (u x - v x)]
        calc |OMA.S_mo_443818.stair x - (2 * x - c)| * |u x * v x|
            ≤ K * ((u x^2 + v x^2) / 2) :=
              mul_le_mul hp h2 (abs_nonneg _) hK
          _ = K / 2 * (u x^2 + v x^2) := by ring
    _ = K := by
        rw [integral_const_mul, integral_add hU hV, nU, nV]; ring

theorem part1 : ∀ A : ℝ → ℝ, Measurable A →
    Asymptotics.IsEquivalent atTop A OMA.S_mo_443818.positiveTail →
    ∃ C > (0 : ℝ), ∃ L : ℝ, ∀ lam ≥ L, ∀ μ ≥ L,
      |OMA.S_mo_443818.literalNumerator A lam μ| ≤ C * Real.exp (-lam-μ) := by
  intro A _ hA
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp (hA.isLittleO.bound one_pos)
  have hAb : ∀ y, max L0 (9/4) ≤ y → |A y| ≤ Real.exp (-y) := by
    intro y hy
    have hy0 := hL0 y (le_trans (le_max_left _ _) hy)
    have hy1 : (9/4:ℝ) ≤ y := le_trans (le_max_right _ _) hy
    simp only [Pi.sub_apply, Real.norm_eq_abs, one_mul] at hy0
    have hT : 0 < OMA.S_mo_443818.positiveTail y := by
      unfold OMA.S_mo_443818.positiveTail
      have : 0 < Real.sqrt (Real.sqrt y) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
      have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      positivity
    rw [abs_of_pos hT] at hy0
    have hA2 : |A y| ≤ 2 * OMA.S_mo_443818.positiveTail y := by
      have := abs_sub_abs_le_abs_sub (A y) (OMA.S_mo_443818.positiveTail y)
      rw [abs_of_pos hT] at this
      linarith
    refine hA2.trans ?_
    unfold OMA.S_mo_443818.positiveTail
    set s := Real.sqrt y with hsdef
    have hs : s^2 = y := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg y
    have hs1 : 3/2 ≤ s := by nlinarith
    have hpi : 1 ≤ Real.sqrt Real.pi := by
      have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      rwa [Real.sqrt_one] at h
    have hss : 1 ≤ Real.sqrt s := by
      have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ s by linarith)
      rwa [Real.sqrt_one] at h
    have hexp : Real.exp (-(2/3)*y*s) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by nlinarith)
    rw [show 2 * (Real.exp (-(2/3)*y*s) / (2*Real.sqrt Real.pi*Real.sqrt s)) =
      Real.exp (-(2/3)*y*s) / (Real.sqrt Real.pi*Real.sqrt s) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    calc Real.exp (-(2/3)*y*s) ≤ Real.exp (-y) := hexp
      _ = Real.exp (-y) * 1 := by ring
      _ ≤ Real.exp (-y) * (Real.sqrt Real.pi*Real.sqrt s) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
  refine ⟨1, one_pos, max L0 (9/4), fun lam hl μ hm => ?_⟩
  unfold OMA.S_mo_443818.literalNumerator
  rw [← Real.norm_eq_abs]
  have hg : IntegrableOn (fun x => Real.exp (-lam-μ) * Real.exp (-x)) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  calc ‖∫ x in Ioi (0:ℝ), OMA.S_mo_443818.stair x * A (x+lam) * A (x+μ)‖
      ≤ ∫ x in Ioi (0:ℝ), Real.exp (-lam-μ) * Real.exp (-x) :=
        norm_integral_le_of_norm_le hg
          (ae_restrict_of_forall_mem measurableSet_Ioi (fun x hx => ?_))
    _ = 1 * Real.exp (-lam-μ) := by rw [integral_const_mul, integral_exp_neg_Ioi_zero]; ring
  have hx0 : (0:ℝ) < x := hx
  obtain ⟨b0, b1, -, -⟩ := stair_bounds x hx0
  have h1 := hAb (x+lam) (by linarith)
  have h2 := hAb (x+μ) (by linarith)
  have hq := Real.quadratic_le_exp_of_nonneg hx0.le
  have hex : Real.exp x * Real.exp (-(x+lam)) * Real.exp (-(x+μ)) =
      Real.exp (-lam-μ) * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg b0, ← hex]
  have h2x : OMA.S_mo_443818.stair x ≤ Real.exp x := by nlinarith
  exact mul_le_mul (mul_le_mul h2x h1 (abs_nonneg _) (Real.exp_pos _).le) h2 (abs_nonneg _)
    (by positivity)

theorem part2 (lam μ : ℝ) (u du v dv : ℝ → ℝ)
    (hu : OMA.S_mo_443818.Mode lam u du) (hv : OMA.S_mo_443818.Mode μ v dv) (hμ : 0 < μ)
    (hne : lam ≠ μ)
    (hz : u 0 = 0) (hd : dv 0 = 0)
    (hi : IntegrableOn (fun x => u x*v x) (Ioi 0))
    (hj : IntegrableOn (fun x => x*u x*v x) (Ioi 0))
    (hU : IntegrableOn (fun x => u x^2) (Ioi 0))
    (hV : IntegrableOn (fun x => v x^2) (Ioi 0))
    (nU : (∫ x in Ioi (0:ℝ), u x^2) = 1)
    (nV : (∫ x in Ioi (0:ℝ), v x^2) = 1) :
    OMA.S_mo_443818.mixedEstimate lam μ u v := by
  have hD : μ - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hD' : lam - μ ≠ 0 := sub_ne_zero.mpr hne
  have nU' := norm_id lam u du hu hU
  rw [nU, hz] at nU'
  have nV' := norm_id μ v dv hv hV
  rw [nV, hd] at nV'
  have hI := inner_id lam μ u du v dv hu hv hne hi
  rw [hz, hd] at hI
  have hJ := moment_id lam μ u du v dv hu hv hne hj
  rw [hz, hd] at hJ
  have B4 := main_bound lam μ u du v dv hu hv hi hj hU hV nU nV 0 4 (by norm_num)
    (fun x hx => (stair_bounds x hx).2.2.1)
  have B2 := main_bound lam μ u du v dv hu hv hi hj hU hV nU nV 2 2 (by norm_num)
    (fun x hx => (stair_bounds x hx).2.2.2)
  set a := du 0
  set b := v 0
  set I := ∫ x in Ioi (0:ℝ), u x*v x
  set J := ∫ x in Ioi (0:ℝ), x*u x*v x
  set S := ∫ x in Ioi (0:ℝ), OMA.S_mo_443818.stair x*u x*v x
  have hI' : I = -(a*b)/(μ - lam) := by rw [hI]; ring
  have hJ' : J = -2*(a*b)/(μ - lam)^3 := by rw [hJ]; field_simp; ring
  have ha : |a| = 1 := by
    have h1 : |a|^2 = 1 := by rw [sq_abs]; nlinarith
    nlinarith [abs_nonneg a]
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hsp : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hb : |b| = 1 / Real.sqrt μ := by
    have h1 : (|b| * Real.sqrt μ)^2 = 1 := by rw [mul_pow, sq_abs, hsq]; nlinarith
    have h2 : |b| * Real.sqrt μ = 1 := by
      nlinarith [mul_nonneg (abs_nonneg b) hsp.le]
    field_simp; linarith
  have hDa : |lam - μ| = |μ - lam| := abs_sub_comm lam μ
  have hDp : 0 < |μ - lam| := abs_pos.mpr hD
  unfold OMA.S_mo_443818.mixedEstimate OMA.S_mo_443818.entry
  constructor
  · have hT : |2 * J - 0 * I| = 4 / (Real.sqrt μ * |lam - μ|^3) := by
      rw [hJ', show 2 * (-2*(a*b)/(μ - lam)^3) - 0 * I = -4 * a * b / (μ - lam)^3 by ring,
        abs_div, abs_mul, abs_mul, abs_pow, ha, hb, hDa]
      norm_num
      field_simp
    rw [← hT]
    exact (abs_abs_sub_abs_le_abs_sub S _).trans B4
  · have hT : |2 * J - 2 * I| = |4 / (lam - μ)^2 - 2| / (Real.sqrt μ * |lam - μ|) := by
      rw [hJ', hI', show 2 * (-2*(a*b)/(μ - lam)^3) - 2 * (-(a*b)/(μ - lam)) =
        -(a * b / (μ - lam) * (4 / (lam - μ)^2 - 2)) by field_simp; ring,
        abs_neg, abs_mul, abs_div, abs_mul, ha, hb, hDa]
      field_simp
    rw [← hT]
    exact (abs_abs_sub_abs_le_abs_sub S _).trans B2

end OMA.W264

theorem OMA.solution : type_of% @OMA.S_mo_443818.main :=
  ⟨OMA.W264.part1, fun lam μ u du v dv hu hv hμ hne hz hd hi hj hU hV nU nV =>
    OMA.W264.part2 lam μ u du v dv hu hv hμ hne hz hd hi hj hU hV nU nV⟩
