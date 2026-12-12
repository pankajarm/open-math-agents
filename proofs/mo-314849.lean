import OMAStatements.S_mo_314849
import Mathlib
-- Credit: @pankajarm

namespace OMA.X314849
open OMA.S_mo_314849 MeasureTheory Filter Topology

noncomputable def sS (b ω : Seq) (t : ℝ) : ℝ := ∑' j, b j * Real.cos (ω j * t)
noncomputable def sL (b ω : Seq) (t : ℝ) : ℝ := ∑' j, b j / ω j * Real.sin (ω j * t)
noncomputable def sR (b ω : Seq) (t : ℝ) : ℝ :=
  ∑' j, b j / ω j ^ 2 * (1 - Real.cos (ω j * t))
noncomputable def hH (a : Seq) (t y : ℝ) : ℝ :=
  ∑' j, a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * (y - t))
noncomputable def hD (a : Seq) (t y : ℝ) : ℝ :=
  ∑' j, a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * (y - t)) * k j
noncomputable def hK (a : Seq) (t y : ℝ) : ℝ :=
  ∑' j, a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * (y - t)) * (k j)^2

def S2 (a : Seq) (δ : ℝ) : Prop :=
  Summable (fun j => |a j| * (k j)^2 * Real.exp (-(k j)^2 * δ))

theorem one_le_k (j : ℕ) : 1 ≤ k j := by
  unfold k; have := (Nat.cast_nonneg j : (0:ℝ) ≤ j); linarith

theorem k_le_sq (j : ℕ) : k j ≤ (k j)^2 := by
  have := one_le_k j; nlinarith

theorem exp_anti (j : ℕ) {δ t : ℝ} (h : δ ≤ t) :
    Real.exp (-(k j)^2 * t) ≤ Real.exp (-(k j)^2 * δ) := by
  apply Real.exp_le_exp.2
  have := sq_nonneg (k j)
  nlinarith

theorem bound_core (A E E' T K2 : ℝ) (hA : 0 ≤ A) (hE : 0 ≤ E) (hEE : E ≤ E') (_hT0 : 0 ≤ T)
    (hT : T ≤ K2) (hK : 1 ≤ K2) : A * E * T ≤ A * K2 * E' := by
  have h1 : A * E ≤ A * E' := mul_le_mul_of_nonneg_left hEE hA
  have hE' : 0 ≤ E' := le_trans hE hEE
  have h2 : A * E * T ≤ A * E * K2 := mul_le_mul_of_nonneg_left hT (mul_nonneg hA hE)
  have h3 : A * E * K2 ≤ A * E' * K2 := mul_le_mul_of_nonneg_right h1 (by linarith)
  linarith [show A * E' * K2 = A * K2 * E' by ring]

theorem bound_sin (j : ℕ) (a : Seq) (δ t y : ℝ) (h : δ ≤ t) :
    |a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * (y - t))| ≤
      |a j| * (k j)^2 * Real.exp (-(k j)^2 * δ) := by
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.abs_sin_le_one (k j * (y - t))
  have h3 := one_le_k j
  have h4 : 1 ≤ (k j)^2 := by nlinarith
  exact bound_core _ _ _ _ _ (abs_nonneg _) (Real.exp_pos _).le (exp_anti j h) (abs_nonneg _)
    (by linarith) h4

theorem bound_cos (j : ℕ) (a : Seq) (δ t y : ℝ) (h : δ ≤ t) :
    |a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * (y - t)) * k j| ≤
      |a j| * (k j)^2 * Real.exp (-(k j)^2 * δ) := by
  have h3 := one_le_k j
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (show (0:ℝ) < k j by linarith), mul_assoc (|a j| * _)]
  have h1 := Real.abs_cos_le_one (k j * (y - t))
  have h4 : 1 ≤ (k j)^2 := by nlinarith
  have h5 : |Real.cos (k j * (y - t))| * k j ≤ (k j)^2 := by
    have := k_le_sq j
    have : |Real.cos (k j * (y - t))| * k j ≤ 1 * k j :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  exact bound_core _ _ _ _ _ (abs_nonneg _) (Real.exp_pos _).le (exp_anti j h)
    (mul_nonneg (abs_nonneg _) (by linarith)) h5 h4

theorem bound_sin2 (j : ℕ) (a : Seq) (δ t y : ℝ) (h : δ ≤ t) :
    |a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * (y - t)) * (k j)^2| ≤
      |a j| * (k j)^2 * Real.exp (-(k j)^2 * δ) := by
  have h3 := one_le_k j
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (sq_nonneg (k j)), mul_assoc (|a j| * _)]
  have h1 := Real.abs_sin_le_one (k j * (y - t))
  have h4 : 1 ≤ (k j)^2 := by nlinarith
  have h5 : |Real.sin (k j * (y - t))| * (k j)^2 ≤ (k j)^2 := by
    have : |Real.sin (k j * (y - t))| * (k j)^2 ≤ 1 * (k j)^2 :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    linarith
  exact bound_core _ _ _ _ _ (abs_nonneg _) (Real.exp_pos _).le (exp_anti j h)
    (mul_nonneg (abs_nonneg _) (by linarith)) h5 h4

theorem S2_of (a : Seq) (ha : Summable (fun j => |a j| * k j)) (δ : ℝ) (hδ : 0 < δ) : S2 a δ := by
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ (ha.mul_right (1 / δ))
  intro j
  have h3 := one_le_k j
  have key : k j * Real.exp (-(k j)^2 * δ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    have := Real.add_one_le_exp ((k j)^2 * δ)
    have hx : Real.exp (-(k j)^2 * δ) * Real.exp ((k j)^2 * δ) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hkd : k j * δ ≤ (k j)^2 * δ := mul_le_mul_of_nonneg_right (k_le_sq j) hδ.le
    have he := Real.exp_pos (-(k j)^2 * δ)
    have h7 : k j * δ ≤ Real.exp ((k j)^2 * δ) := by linarith
    have h8 := mul_le_mul_of_nonneg_left h7 he.le
    linarith [show k j * Real.exp (-(k j)^2 * δ) * δ = Real.exp (-(k j)^2 * δ) * (k j * δ) by ring]
  have := abs_nonneg (a j)
  calc |a j| * (k j)^2 * Real.exp (-(k j)^2 * δ) = |a j| * k j * (k j * Real.exp (-(k j)^2 * δ)) := by ring
    _ ≤ |a j| * k j * (1 / δ) := by gcongr

theorem sL_deriv (b ω : Seq) (hb : Summable fun j => |b j|) (hw : ∀ j, 1 ≤ ω j) (t : ℝ) :
    HasDerivAt (sL b ω) (sS b ω t) t := by
  refine hasDerivAt_tsum (u := fun j => |b j|) (g := fun j t => b j / ω j * Real.sin (ω j * t))
    (g' := fun j t => b j * Real.cos (ω j * t)) (y₀ := 0) hb ?_ ?_ ?_ t
  · intro j t
    have hω : ω j ≠ 0 := by linarith [hw j]
    have := (((hasDerivAt_id t).const_mul (ω j)).sin).const_mul (b j / ω j)
    exact this.congr_deriv (by simp only [id]; field_simp)
  · intro j t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · simp

theorem sR_deriv (b ω : Seq) (hb : Summable fun j => |b j|) (hw : ∀ j, 1 ≤ ω j) (t : ℝ) :
    HasDerivAt (sR b ω) (sL b ω t) t := by
  refine hasDerivAt_tsum (u := fun j => |b j|) (g := fun j t => b j / ω j ^ 2 * (1 - Real.cos (ω j * t)))
    (g' := fun j t => b j / ω j * Real.sin (ω j * t)) (y₀ := 0) hb ?_ ?_ ?_ t
  · intro j t
    have hω : ω j ≠ 0 := by linarith [hw j]
    have := ((((hasDerivAt_id t).const_mul (ω j)).cos).const_sub 1).const_mul (b j / ω j ^ 2)
    exact this.congr_deriv (by simp only [id]; field_simp)
  · intro j t
    have hω : 1 ≤ ω j := hw j
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : (0:ℝ) < ω j)]
    have h1 := Real.abs_sin_le_one (ω j * t)
    have h2 : |b j| / ω j ≤ |b j| := div_le_self (abs_nonneg _) hω
    calc |b j| / ω j * |Real.sin (ω j * t)| ≤ |b j| / ω j * 1 := by gcongr
      _ ≤ |b j| := by rw [mul_one]; exact h2
  · simp

theorem sH_y (a : Seq) (t : ℝ) (hS : S2 a t) (y : ℝ) :
    HasDerivAt (fun y => hH a t y) (hD a t y) y := by
  refine hasDerivAt_tsum (u := fun j => |a j| * (k j)^2 * Real.exp (-(k j)^2 * t))
    (g := fun j y => a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * (y - t)))
    (g' := fun j y => a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * (y - t)) * k j)
    (y₀ := t) hS ?_ ?_ ?_ y
  · intro j y
    have := ((((hasDerivAt_id y).sub_const t).const_mul (k j)).sin).const_mul
      (a j * Real.exp (-(k j)^2 * t))
    exact this.congr_deriv (by simp only [id]; ring)
  · intro j y
    rw [Real.norm_eq_abs]; exact bound_cos j a t t y le_rfl
  · simp

theorem sD_y (a : Seq) (t : ℝ) (hS : S2 a t) (y : ℝ) :
    HasDerivAt (fun y => hD a t y) (-hK a t y) y := by
  have h := hasDerivAt_tsum (u := fun j => |a j| * (k j)^2 * Real.exp (-(k j)^2 * t))
    (g := fun j y => a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * (y - t)) * k j)
    (g' := fun j y => -(a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * (y - t)) * (k j)^2))
    (y₀ := t) hS ?_ ?_ ?_ y
  · rw [tsum_neg] at h
    exact h
  · intro j y
    have := (((((hasDerivAt_id y).sub_const t).const_mul (k j)).cos).const_mul
      (a j * Real.exp (-(k j)^2 * t))).mul_const (k j)
    exact this.congr_deriv (by simp only [id]; ring)
  · intro j y
    rw [norm_neg, Real.norm_eq_abs]; exact bound_sin2 j a t t y le_rfl
  · exact Summable.of_norm_bounded hS (fun j => by
      rw [Real.norm_eq_abs]; exact bound_cos j a t t t le_rfl)

theorem sH_t (a : Seq) (δ : ℝ) (hS : S2 a δ) (y t : ℝ) (ht : δ < t) :
    HasDerivAt (fun t => hH a t y) (-hK a t y - hD a t y) t := by
  have hS2 : Summable (fun j => 2 * (|a j| * (k j)^2 * Real.exp (-(k j)^2 * δ))) := hS.mul_left 2
  have h := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioi δ) (y₀ := t)
    (u := fun j => 2 * (|a j| * (k j)^2 * Real.exp (-(k j)^2 * δ)))
    (g := fun j t => a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * (y - t)))
    (g' := fun j t => -(a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * (y - t)) * (k j)^2) -
      a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * (y - t)) * k j)
    hS2 isOpen_Ioi isPreconnected_Ioi ?_ ?_ ht ?_ ht
  · have s1 : Summable (fun j => a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * (y - t)) * (k j)^2) :=
      Summable.of_norm_bounded hS (fun j => by
        rw [Real.norm_eq_abs]; exact bound_sin2 j a δ t y ht.le)
    have s2 : Summable (fun j => a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * (y - t)) * k j) :=
      Summable.of_norm_bounded hS (fun j => by
        rw [Real.norm_eq_abs]; exact bound_cos j a δ t y ht.le)
    rw [s1.neg.tsum_sub s2, tsum_neg] at h
    exact h
  · intro j s _
    have h1 := ((hasDerivAt_id s).const_mul (-(k j)^2)).exp
    have h2 := (((hasDerivAt_id s).const_sub y).const_mul (k j)).sin
    have := (h1.const_mul (a j)).mul h2
    exact this.congr_deriv (by simp only [id]; ring)
  · intro j s hs
    rw [Real.norm_eq_abs]
    have hs' : δ ≤ s := le_of_lt hs
    calc |-(a j * Real.exp (-(k j)^2 * s) * Real.sin (k j * (y - s)) * (k j)^2) -
          a j * Real.exp (-(k j)^2 * s) * Real.cos (k j * (y - s)) * k j|
        ≤ |a j * Real.exp (-(k j)^2 * s) * Real.sin (k j * (y - s)) * (k j)^2| +
          |a j * Real.exp (-(k j)^2 * s) * Real.cos (k j * (y - s)) * k j| := by
          rw [← abs_neg (a j * Real.exp (-(k j)^2 * s) * Real.sin (k j * (y - s)) * (k j)^2)]
          exact abs_sub _ _
      _ ≤ _ := by
          have := bound_sin2 j a δ s y hs'
          have := bound_cos j a δ s y hs'
          linarith
  · exact Summable.of_norm_bounded hS (fun j => by
      rw [Real.norm_eq_abs]; exact bound_sin j a δ t y ht.le)

end OMA.X314849

namespace OMA.X314849
open OMA.S_mo_314849 MeasureTheory Filter Topology

theorem isOpen_pos : IsOpen {z : Space | 0 < z 0} := isOpen_lt continuous_const (continuous_apply 0)

theorem contOn_pos (F : Field) (h : ∀ δ > 0, ContinuousOn F {z : Space | δ < z 0}) :
    ContinuousOn F {z : Space | 0 < z 0} := by
  intro z hz
  have hz' : (0:ℝ) < z 0 := hz
  have h1 := h (z 0 / 2) (by linarith)
  have hopen : IsOpen {w : Space | z 0 / 2 < w 0} := isOpen_lt continuous_const (continuous_apply 0)
  exact (h1.continuousAt (hopen.mem_nhds (show z 0 / 2 < z 0 by linarith))).continuousWithinAt

theorem intg (F ψ : Field) (hF : ContinuousOn F {z : Space | 0 < z 0}) (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) (ht : ∀ z ∈ tsupport ψ, 0 < z 0) :
    Integrable (fun z => F z * ψ z) := by
  apply Continuous.integrable_of_hasCompactSupport
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : 0 < z 0
    · exact (hF.continuousAt (isOpen_pos.mem_nhds hz)).mul hψ.continuousAt
    · have hzs : z ∉ tsupport ψ := fun h => hz (ht z h)
      have hev : (fun z => F z * ψ z) =ᶠ[𝓝 z] fun _ => 0 := by
        have := (notMem_tsupport_iff_eventuallyEq).1 hzs
        filter_upwards [this] with w hw
        simp [hw]
      exact (continuousAt_const).congr hev.symm
  · exact hs.mul_left

theorem D_cont (φ : Field) (hφ : Test φ) (i : Fin 3) : Continuous (D i φ) :=
  (hφ.1.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem D_supp (φ : Field) (hφ : Test φ) (i : Fin 3) : HasCompactSupport (D i φ) :=
  hφ.2.1.fderiv_apply (𝕜 := ℝ) _

theorem D_tsupp (φ : Field) (hφ : Test φ) (i : Fin 3) : ∀ z ∈ tsupport (D i φ), 0 < z 0 :=
  fun z hz => hφ.2.2 z (tsupport_fderiv_apply_subset ℝ _ hz)

theorem D_zero (φ : Field) (hφ : Test φ) (i : Fin 3) (z : Space) (hz : ¬ 0 < z 0) : D i φ z = 0 := by
  by_contra h
  exact hz (D_tsupp φ hφ i z (subset_tsupport _ h))

theorem phi_zero (φ : Field) (hφ : Test φ) (z : Space) (hz : ¬ 0 < z 0) : φ z = 0 := by
  by_contra h
  exact hz (hφ.2.2 z (subset_tsupport _ h))

theorem intg1 (F φ : Field) (hF : ContinuousOn F {z : Space | 0 < z 0}) (hφ : Test φ) :
    Integrable (fun z => F z * φ z) :=
  intg F φ hF hφ.1.continuous hφ.2.1 hφ.2.2

theorem intg2 (F φ : Field) (hF : ContinuousOn F {z : Space | 0 < z 0}) (hφ : Test φ) (i : Fin 3) :
    Integrable (fun z => F z * D i φ z) :=
  intg F (D i φ) hF (D_cont φ hφ i) (D_supp φ hφ i) (D_tsupp φ hφ i)

theorem ibp (f f' φ : Field) (i : Fin 3) (hφ : Test φ)
    (hf : ∀ z, 0 < z 0 → HasLineDerivAt ℝ f (f' z) z (Pi.single i 1))
    (hfc : ContinuousOn f {z : Space | 0 < z 0}) (hf'c : ContinuousOn f' {z : Space | 0 < z 0}) :
    ∫ z, f z * D i φ z = -∫ z, f' z * φ z := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := f') (g := φ) (g' := D i φ)
    (v := Pi.single i 1) (intg1 f' φ hf'c hφ) (intg2 f φ hfc hφ i) (intg1 f φ hfc hφ)
    (fun z hz => hf z (hφ.2.2 z hz))
    (fun z _ => ((hφ.1.differentiable one_ne_zero) z).hasFDerivAt.hasLineDerivAt _)
  simpa using this

theorem lin_aff (f : Field) (z : Space) (i : Fin 3) (β : ℝ)
    (h : ∀ s : ℝ, f (z + s • Pi.single i 1) = f z + β * s) :
    HasLineDerivAt ℝ f β z (Pi.single i 1) := by
  unfold HasLineDerivAt
  have e : (fun s : ℝ => f (z + s • Pi.single i 1)) = fun s => f z + β * s := funext h
  rw [e]
  exact (((hasDerivAt_id (0:ℝ)).const_mul β).const_add (f z)).congr_deriv (by simp)

end OMA.X314849

namespace OMA.X314849
open OMA.S_mo_314849 MeasureTheory Filter Topology

noncomputable def fS (b ω : Seq) : Space → ℝ := fun z => sS b ω (z 0)
noncomputable def fL (b ω : Seq) : Space → ℝ := fun z => sL b ω (z 0)
noncomputable def fR (b ω : Seq) : Space → ℝ := fun z => sR b ω (z 0)
noncomputable def fH (a : Seq) : Space → ℝ := fun z => hH a (z 0) (z 2)
noncomputable def fD (a : Seq) : Space → ℝ := fun z => hD a (z 0) (z 2)
noncomputable def fK (a : Seq) : Space → ℝ := fun z => hK a (z 0) (z 2)

section Comp
variable (a b ω : Seq)

theorem Lv (z : Space) : (spectral full a b ω).v z = z 0 + (1 + fS b ω z) * z 2 := rfl
theorem Lc (z : Space) : (spectral full a b ω).c z = 1 + fS b ω z := rfl
theorem Lu (z : Space) : (spectral full a b ω).u z =
    z 1 + (z 2 - z 0)^2 - (z 0 + fL b ω z) * z 2 + 2 * z 0 + fR b ω z + fH a z := rfl
theorem Lp (z : Space) : (spectral full a b ω).p z =
    (spectral full a b ω).u z - (1 + fS b ω z) * z 1 := rfl
theorem Lg (z : Space) : (spectral full a b ω).g z =
    2 * (z 2 - z 0) - (z 0 + fL b ω z) + fD a z := rfl

theorem cont_sS (hb : Summable fun j => |b j|) : Continuous (sS b ω) :=
  continuous_tsum (fun j => by fun_prop) hb (fun j t => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

theorem cont_sL (hb : Summable fun j => |b j|) (hw : ∀ j, 1 ≤ ω j) : Continuous (sL b ω) :=
  continuous_tsum (fun j => by fun_prop) hb (fun j t => by
    have hω : 1 ≤ ω j := hw j
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by linarith : (0:ℝ) < ω j)]
    have h1 := Real.abs_sin_le_one (ω j * t)
    have h2 : |b j| / ω j ≤ |b j| := div_le_self (abs_nonneg _) hω
    calc |b j| / ω j * |Real.sin (ω j * t)| ≤ |b j| / ω j * 1 := by gcongr
      _ ≤ |b j| := by rw [mul_one]; exact h2)

theorem cont_sR (hb : Summable fun j => |b j|) (hw : ∀ j, 1 ≤ ω j) : Continuous (sR b ω) :=
  continuous_tsum (u := fun j => 2 * |b j|) (fun j => by fun_prop) (hb.mul_left 2) (fun j t => by
    have hω : 1 ≤ ω j := hw j
    have hω2 : 1 ≤ ω j ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < ω j ^ 2)]
    have h1 : |1 - Real.cos (ω j * t)| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (ω j * t), Real.cos_le_one (ω j * t)]
    have h2 : |b j| / ω j ^ 2 ≤ |b j| := div_le_self (abs_nonneg _) hω2
    calc |b j| / ω j ^ 2 * |1 - Real.cos (ω j * t)| ≤ |b j| * 2 := by gcongr
      _ = 2 * |b j| := by ring)

theorem cont_fH (δ : ℝ) (hS : S2 a δ) : ContinuousOn (fH a) {z : Space | δ < z 0} :=
  continuousOn_tsum (fun j => (by fun_prop :
      Continuous fun z : Space => a j * Real.exp (-(k j)^2 * z 0) * Real.sin (k j * (z 2 - z 0))).continuousOn)
    hS (fun j z hz => by rw [Real.norm_eq_abs]; exact bound_sin j a δ (z 0) (z 2) (le_of_lt hz))

theorem cont_fD (δ : ℝ) (hS : S2 a δ) : ContinuousOn (fD a) {z : Space | δ < z 0} :=
  continuousOn_tsum (fun j => (by fun_prop :
      Continuous fun z : Space => a j * Real.exp (-(k j)^2 * z 0) * Real.cos (k j * (z 2 - z 0)) * k j).continuousOn)
    hS (fun j z hz => by rw [Real.norm_eq_abs]; exact bound_cos j a δ (z 0) (z 2) (le_of_lt hz))

theorem cont_fK (δ : ℝ) (hS : S2 a δ) : ContinuousOn (fK a) {z : Space | δ < z 0} :=
  continuousOn_tsum (fun j => (by fun_prop :
      Continuous fun z : Space => a j * Real.exp (-(k j)^2 * z 0) * Real.sin (k j * (z 2 - z 0)) * (k j)^2).continuousOn)
    hS (fun j z hz => by rw [Real.norm_eq_abs]; exact bound_sin2 j a δ (z 0) (z 2) (le_of_lt hz))

/-! line derivatives -/

theorem LDv1 (z : Space) : HasLineDerivAt ℝ (spectral full a b ω).v 0 z (Pi.single 1 1) :=
  lin_aff _ _ _ _ (fun s => by rw [Lv, Lv]; simp [fS, Pi.single_apply])

theorem LDv2 (z : Space) :
    HasLineDerivAt ℝ (spectral full a b ω).v ((spectral full a b ω).c z) z (Pi.single 2 1) :=
  lin_aff _ _ _ _ (fun s => by rw [Lv, Lv, Lc]; simp [fS, Pi.single_apply]; ring)

theorem LDu1 (z : Space) : HasLineDerivAt ℝ (spectral full a b ω).u 1 z (Pi.single 1 1) :=
  lin_aff _ _ _ _ (fun s => by rw [Lu, Lu]; simp [fS, fL, fR, fH, Pi.single_apply]; ring)

theorem LDone (z : Space) (i : Fin 3) : HasLineDerivAt ℝ (1 : Field) 0 z (Pi.single i 1) :=
  lin_aff _ _ _ _ (fun s => by simp)

theorem LDvvpu (z : Space) :
    HasLineDerivAt ℝ ((spectral full a b ω).v * (spectral full a b ω).v +
      ((spectral full a b ω).p - (spectral full a b ω).u)) (-(spectral full a b ω).c z) z (Pi.single 1 1) :=
  lin_aff _ _ _ _ (fun s => by
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    rw [Lp, Lp, Lv, Lv, Lc]; simp [fS, Pi.single_apply]; ring)

theorem LDvc (z : Space) :
    HasLineDerivAt ℝ ((spectral full a b ω).v - (spectral full a b ω).c) ((spectral full a b ω).c z) z
      (Pi.single 2 1) :=
  lin_aff _ _ _ _ (fun s => by
    simp only [Pi.sub_apply]
    rw [Lv, Lv, Lc, Lc]; simp [fS, Pi.single_apply]; ring)

theorem LDopu (z : Space) :
    HasLineDerivAt ℝ (1 + ((spectral full a b ω).p - (spectral full a b ω).u)) 0 z (Pi.single 2 1) :=
  lin_aff _ _ _ _ (fun s => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    rw [Lp, Lp]; simp [fS, Pi.single_apply])

theorem LDvu (z : Space) :
    HasLineDerivAt ℝ ((spectral full a b ω).v * (spectral full a b ω).u - 1) ((spectral full a b ω).v z) z
      (Pi.single 1 1) :=
  lin_aff _ _ _ _ (fun s => by
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
    rw [Lv, Lv, Lu, Lu]; simp [fS, fL, fR, fH, Pi.single_apply]; ring)


theorem LDu2 (z : Space) (hS : S2 a (z 0)) :
    HasLineDerivAt ℝ (spectral full a b ω).u ((spectral full a b ω).g z) z (Pi.single 2 1) := by
  unfold HasLineDerivAt
  have key : (fun s : ℝ => (spectral full a b ω).u (z + s • Pi.single 2 1)) = fun s =>
      ((z 1 + (z 2 - z 0)^2 - (z 0 + fL b ω z) * z 2 + 2 * z 0 + fR b ω z) +
        (2 * (z 2 - z 0) - (z 0 + fL b ω z)) * s + s ^ 2) + hH a (z 0) (z 2 + s) := by
    funext s
    rw [Lu]
    simp [fL, fR, fH, Pi.single_apply]
    ring
  rw [key]
  have hh := (sH_y a (z 0) hS (z 2 + 0)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add (z 2))
  have hp := ((((hasDerivAt_id (0:ℝ)).const_mul (2 * (z 2 - z 0) - (z 0 + fL b ω z))).const_add
    (z 1 + (z 2 - z 0)^2 - (z 0 + fL b ω z) * z 2 + 2 * z 0 + fR b ω z)).add (hasDerivAt_pow 2 (0:ℝ)))
  have := hp.add hh
  exact this.congr_deriv (by rw [Lg]; simp [fD])

theorem LDg2 (z : Space) (hS : S2 a (z 0)) :
    HasLineDerivAt ℝ (spectral full a b ω).g (2 - fK a z) z (Pi.single 2 1) := by
  unfold HasLineDerivAt
  have key : (fun s : ℝ => (spectral full a b ω).g (z + s • Pi.single 2 1)) = fun s =>
      ((2 * (z 2 - z 0) - (z 0 + fL b ω z)) + 2 * s) + hD a (z 0) (z 2 + s) := by
    funext s
    rw [Lg]
    simp [fL, fD, Pi.single_apply]
    ring
  rw [key]
  have hh := (sD_y a (z 0) hS (z 2 + 0)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add (z 2))
  have hp := ((hasDerivAt_id (0:ℝ)).const_mul 2).const_add (2 * (z 2 - z 0) - (z 0 + fL b ω z))
  have := hp.add hh
  exact this.congr_deriv (by simp [fK]; ring)

noncomputable def ut (z : Space) : ℝ :=
  -2 * (z 2 - z 0) - (1 + fS b ω z) * z 2 + 2 + fL b ω z - fK a z - fD a z

theorem LDu0 (hb : Summable fun j => |b j|) (hw : ∀ j, 1 ≤ ω j) (z : Space) (δ : ℝ)
    (hS : S2 a δ) (hδ : δ < z 0) :
    HasLineDerivAt ℝ (spectral full a b ω).u (ut a b ω z) z (Pi.single 0 1) := by
  unfold HasLineDerivAt
  have key : (fun s : ℝ => (spectral full a b ω).u (z + s • Pi.single 0 1)) = fun s =>
      ((z 1 + (z 2 - z 0)^2 - z 0 * z 2 + 2 * z 0) + (-2 * (z 2 - z 0) - z 2 + 2) * s + s ^ 2)
        - sL b ω (z 0 + s) * z 2 + sR b ω (z 0 + s) + hH a (z 0 + s) (z 2) := by
    funext s
    rw [Lu]
    simp [fL, fR, fH, Pi.single_apply]
    ring
  rw [key]
  have hL := (sL_deriv b ω hb hw (z 0 + 0)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add (z 0))
  have hR := (sR_deriv b ω hb hw (z 0 + 0)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add (z 0))
  have hH' := (sH_t a δ hS (z 2) (z 0 + 0) (by simpa using hδ)).comp (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).const_add (z 0))
  have hp := ((((hasDerivAt_id (0:ℝ)).const_mul (-2 * (z 2 - z 0) - z 2 + 2)).const_add
    (z 1 + (z 2 - z 0)^2 - z 0 * z 2 + 2 * z 0)).add (hasDerivAt_pow 2 (0:ℝ)))
  have := ((hp.sub (hL.mul_const (z 2))).add hR).add hH'
  exact this.congr_deriv (by simp [ut, fS, fL, fK, fD]; ring)

end Comp
end OMA.X314849

namespace OMA.X314849
open OMA.S_mo_314849 MeasureTheory Filter Topology

theorem LDug (a b ω : Seq) (z : Space) (hS : S2 a (z 0)) :
    HasLineDerivAt ℝ ((spectral full a b ω).u - (spectral full a b ω).g)
      ((spectral full a b ω).g z - (2 - fK a z)) z (Pi.single 2 1) := by
  have h1 := LDu2 a b ω z hS
  have h2 := LDg2 a b ω z hS
  unfold HasLineDerivAt at *
  exact h1.sub h2

theorem cont_v (a b ω : Seq) (cS : Continuous (fS b ω)) :
    ContinuousOn (spectral full a b ω).v {z : Space | 0 < z 0} :=
  show ContinuousOn (fun z : Space => z 0 + (1 + fS b ω z) * z 2) _ by fun_prop

theorem cont_c (a b ω : Seq) (cS : Continuous (fS b ω)) :
    ContinuousOn (spectral full a b ω).c {z : Space | 0 < z 0} :=
  show ContinuousOn (fun z : Space => 1 + fS b ω z) _ by fun_prop

theorem cont_u (a b ω : Seq) (cL : Continuous (fL b ω)) (cR : Continuous (fR b ω))
    (cH : ContinuousOn (fH a) {z : Space | 0 < z 0}) :
    ContinuousOn (spectral full a b ω).u {z : Space | 0 < z 0} :=
  show ContinuousOn (fun z : Space =>
    z 1 + (z 2 - z 0)^2 - (z 0 + fL b ω z) * z 2 + 2 * z 0 + fR b ω z + fH a z) _ by fun_prop

theorem cont_g (a b ω : Seq) (cL : Continuous (fL b ω))
    (cD : ContinuousOn (fD a) {z : Space | 0 < z 0}) :
    ContinuousOn (spectral full a b ω).g {z : Space | 0 < z 0} :=
  show ContinuousOn (fun z : Space => 2 * (z 2 - z 0) - (z 0 + fL b ω z) + fD a z) _ by fun_prop

theorem cont_ut (a b ω : Seq) (cS : Continuous (fS b ω)) (cL : Continuous (fL b ω))
    (cD : ContinuousOn (fD a) {z : Space | 0 < z 0}) (cK : ContinuousOn (fK a) {z : Space | 0 < z 0}) :
    ContinuousOn (ut a b ω) {z : Space | 0 < z 0} := by
  unfold ut; fun_prop

theorem weak_gen (a b ω : Seq) (hb : Summable fun j => |b j|) (hw : ∀ j, 1 ≤ ω j)
    (hS : ∀ δ > 0, S2 a δ) : Weak (spectral full a b ω) := by
  have cS : Continuous (fS b ω) := (cont_sS b ω hb).comp (continuous_apply 0)
  have cL : Continuous (fL b ω) := (cont_sL b ω hb hw).comp (continuous_apply 0)
  have cR : Continuous (fR b ω) := (cont_sR b ω hb hw).comp (continuous_apply 0)
  have cH : ContinuousOn (fH a) {z : Space | 0 < z 0} :=
    contOn_pos _ (fun δ hδ => cont_fH a δ (hS δ hδ))
  have cD : ContinuousOn (fD a) {z : Space | 0 < z 0} :=
    contOn_pos _ (fun δ hδ => cont_fD a δ (hS δ hδ))
  have cK : ContinuousOn (fK a) {z : Space | 0 < z 0} :=
    contOn_pos _ (fun δ hδ => cont_fK a δ (hS δ hδ))
  have hz2 : ∀ z : Space, 0 < z 0 → S2 a (z 0) := fun z hz => hS _ hz
  have cv : ContinuousOn (spectral full a b ω).v {z : Space | 0 < z 0} :=
    cont_v a b ω cS
  have cc : ContinuousOn (spectral full a b ω).c {z : Space | 0 < z 0} :=
    cont_c a b ω cS
  have cu : ContinuousOn (spectral full a b ω).u {z : Space | 0 < z 0} :=
    cont_u a b ω cL cR cH
  have cg : ContinuousOn (spectral full a b ω).g {z : Space | 0 < z 0} :=
    cont_g a b ω cL cD
  have cp : ContinuousOn (spectral full a b ω).p {z : Space | 0 < z 0} := by
    have : (spectral full a b ω).p = fun z =>
      (spectral full a b ω).u z - (1 + fS b ω z) * z 1 := rfl
    rw [this]
    exact cu.sub ((continuousOn_const.add cS.continuousOn).mul (continuous_apply 1).continuousOn)
  have cut : ContinuousOn (ut a b ω) {z : Space | 0 < z 0} := cont_ut a b ω cS cL cD cK
  have cgg : ContinuousOn (fun z => (spectral full a b ω).g z - (2 - fK a z)) {z : Space | 0 < z 0} :=
    cg.sub (continuousOn_const.sub cK)
  have c1 : ContinuousOn (1 : Field) {z : Space | 0 < z 0} := continuousOn_const
  have c0 : ContinuousOn (0 : Field) {z : Space | 0 < z 0} := continuousOn_const
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    exact ibp _ 0 φ 1 hφ (fun z _ => LDv1 a b ω z) cv c0
  · intro φ hφ
    exact ibp _ _ φ 2 hφ (fun z _ => LDv2 a b ω z) cv cc
  · intro φ hφ
    exact ibp _ 1 φ 1 hφ (fun z _ => LDu1 a b ω z) cu c1
  · intro φ hφ
    exact ibp _ _ φ 2 hφ (fun z hz => LDu2 a b ω z (hz2 z hz)) cu cg
  · intro φ hφ
    rw [ibp _ 0 φ 1 hφ (fun z _ => LDv1 a b ω z) cv c0,
      ibp (1 : Field) 0 φ 2 hφ (fun z _ => LDone z 2) c1 c0]
    simp
  · intro φ hφ
    rw [ibp _ (fun z => -(spectral full a b ω).c z) φ 1 hφ (fun z _ => LDvvpu a b ω z)
        ((cv.mul cv).add (cp.sub cu)) cc.neg,
      ibp _ _ φ 2 hφ (fun z _ => LDvc a b ω z) (cv.sub cc) cc]
    simp [neg_mul, integral_neg]
  · intro φ hφ
    rw [ibp _ 0 φ 1 hφ (fun z _ => LDv1 a b ω z) cv c0,
      ibp _ 0 φ 2 hφ (fun z _ => LDopu a b ω z) (c1.add (cp.sub cu)) c0]
    simp
  · intro φ hφ
    rw [ibp _ (ut a b ω) φ 0 hφ (fun z hz => LDu0 a b ω hb hw z (z 0 / 2)
          (hS _ (by linarith [show (0:ℝ) < z 0 from hz])) (by linarith [show (0:ℝ) < z 0 from hz]))
          cu cut,
      ibp _ _ φ 1 hφ (fun z _ => LDvu a b ω z) ((cv.mul cu).sub c1) cv,
      ibp _ _ φ 2 hφ (fun z hz => LDug a b ω z (hz2 z hz)) (cu.sub cg) cgg]
    have hsum : ∀ z, ut a b ω z + (spectral full a b ω).v z +
        ((spectral full a b ω).g z - (2 - fK a z)) = 0 := by
      intro z; rw [Lv, Lg]; simp only [ut]; ring
    have e1 : ∫ z, ut a b ω z * φ z = ∫ z, -((spectral full a b ω).v z * φ z +
        ((spectral full a b ω).g z - (2 - fK a z)) * φ z) := by
      congr 1; funext z
      linear_combination (φ z) * hsum z
    rw [e1, integral_neg, integral_add (intg1 _ φ cv hφ) (intg1 _ φ cgg hφ)]
    ring

end OMA.X314849

namespace OMA.X314849
open OMA.S_mo_314849 MeasureTheory Filter Topology

def tr (n : ℕ) (a : Seq) : Seq := fun j => if j < n then a j else 0

theorem part_eq (n : ℕ) (m m' : Modes) (h : ∀ j z, m' j z = if j < n then m j z else 0) :
    part n m = full m' := by
  funext z
  unfold part full
  rw [Finset.sum_apply, tsum_eq_sum (s := Finset.range n) (fun j hj => by
    rw [h, if_neg (by simpa using hj)])]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h, if_pos (Finset.mem_range.1 hj)]

theorem spectral_eq (n : ℕ) (a b ω : Seq) :
    spectral (part n) a b ω = spectral full (tr n a) (tr n b) ω := by
  unfold spectral
  rw [part_eq n (shear b ω) (shear (tr n b) ω) (fun j z => by unfold shear tr; split_ifs <;> simp),
    part_eq n (prim b ω) (prim (tr n b) ω) (fun j z => by unfold prim tr; split_ifs <;> simp),
    part_eq n (twice b ω) (twice (tr n b) ω) (fun j z => by unfold twice tr; split_ifs <;> simp),
    part_eq n (heat a) (heat (tr n a)) (fun j z => by unfold heat tr; split_ifs <;> simp),
    part_eq n (OMA.S_mo_314849.slope a) (OMA.S_mo_314849.slope (tr n a)) (fun j z => by unfold OMA.S_mo_314849.slope tr; split_ifs <;> simp)]

theorem tr_summable (n : ℕ) (a : Seq) (f : ℝ → ℕ → ℝ) (hf : ∀ x, f 0 x = 0) :
    Summable (fun j => f (tr n a j) j) := by
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro j hj
  have : ¬ j < n := by simpa using hj
  simp [tr, this, hf]

theorem hb_tr (n : ℕ) (b : Seq) : Summable fun j => |tr n b j| :=
  tr_summable n b (fun x _ => |x|) (by simp)

theorem S2_tr (n : ℕ) (a : Seq) (δ : ℝ) : S2 (tr n a) δ :=
  tr_summable n a (fun x j => |x| * (k j)^2 * Real.exp (-(k j)^2 * δ)) (by simp)

theorem weak_n (n : ℕ) (a b ω : Seq) (hw : ∀ j, 1 ≤ ω j) : Weak (spectral (part n) a b ω) := by
  rw [spectral_eq]
  exact weak_gen _ _ ω (hb_tr n b) hw (fun δ _ => S2_tr n a δ)

/-! differentiability of finite flows -/

theorem part_shear (n : ℕ) (b ω : Seq) :
    part n (shear b ω) = fun z => ∑ j ∈ Finset.range n, b j * Real.cos (ω j * z 0) := by
  funext z; simp [part, Finset.sum_apply, shear]

theorem part_prim (n : ℕ) (b ω : Seq) :
    part n (prim b ω) = fun z => ∑ j ∈ Finset.range n, b j / ω j * Real.sin (ω j * z 0) := by
  funext z; simp [part, Finset.sum_apply, prim]

theorem part_twice (n : ℕ) (b ω : Seq) :
    part n (twice b ω) = fun z => ∑ j ∈ Finset.range n,
      b j / ω j ^ 2 * (1 - Real.cos (ω j * z 0)) := by
  funext z; simp [part, Finset.sum_apply, twice]

theorem part_heat (n : ℕ) (a : Seq) :
    part n (heat a) = fun z => ∑ j ∈ Finset.range n,
      a j * Real.exp (-(k j)^2 * z 0) * Real.sin (k j * (z 2 - z 0)) := by
  funext z; simp [part, Finset.sum_apply, heat]

theorem part_slope (n : ℕ) (a : Seq) :
    part n (OMA.S_mo_314849.slope a) = fun z => ∑ j ∈ Finset.range n,
      a j * Real.exp (-(k j)^2 * z 0) * Real.cos (k j * (z 2 - z 0)) * k j := by
  funext z; simp [part, Finset.sum_apply, OMA.S_mo_314849.slope]

theorem fS_tr (n : ℕ) (b ω : Seq) : fS (tr n b) ω = part n (shear b ω) := by
  rw [part_eq n (shear b ω) (shear (tr n b) ω) (fun j z => by unfold shear tr; split_ifs <;> simp)]
  rfl

theorem fL_tr (n : ℕ) (b ω : Seq) : fL (tr n b) ω = part n (prim b ω) := by
  rw [part_eq n (prim b ω) (prim (tr n b) ω) (fun j z => by unfold prim tr; split_ifs <;> simp)]
  rfl

theorem fR_tr (n : ℕ) (b ω : Seq) : fR (tr n b) ω = part n (twice b ω) := by
  rw [part_eq n (twice b ω) (twice (tr n b) ω) (fun j z => by unfold twice tr; split_ifs <;> simp)]
  rfl

theorem fH_tr (n : ℕ) (a : Seq) : fH (tr n a) = part n (heat a) := by
  rw [part_eq n (heat a) (heat (tr n a)) (fun j z => by unfold heat tr; split_ifs <;> simp)]
  rfl

theorem fD_tr (n : ℕ) (a : Seq) : fD (tr n a) = part n (OMA.S_mo_314849.slope a) := by
  rw [part_eq n (OMA.S_mo_314849.slope a) (OMA.S_mo_314849.slope (tr n a)) (fun j z => by unfold OMA.S_mo_314849.slope tr; split_ifs <;> simp)]
  rfl

theorem dS (n : ℕ) (b ω : Seq) : Differentiable ℝ (fS (tr n b) ω) := by
  rw [fS_tr, part_shear]; fun_prop
theorem dL (n : ℕ) (b ω : Seq) : Differentiable ℝ (fL (tr n b) ω) := by
  rw [fL_tr, part_prim]; fun_prop
theorem dR (n : ℕ) (b ω : Seq) : Differentiable ℝ (fR (tr n b) ω) := by
  rw [fR_tr, part_twice]; fun_prop
theorem dH (n : ℕ) (a : Seq) : Differentiable ℝ (fH (tr n a)) := by
  rw [fH_tr, part_heat]; fun_prop
theorem dD (n : ℕ) (a : Seq) : Differentiable ℝ (fD (tr n a)) := by
  rw [fD_tr, part_slope]; fun_prop

end OMA.X314849

namespace OMA.X314849
open OMA.S_mo_314849 MeasureTheory Filter Topology

theorem D_of (f : Field) (i : Fin 3) (z : Space) (β : ℝ) (hd : DifferentiableAt ℝ f z)
    (hl : HasLineDerivAt ℝ f β z (Pi.single i 1)) : D i f z = β := by
  rw [D, ← hd.lineDeriv_eq_fderiv, hl.lineDeriv]

theorem LDzero (z : Space) (i : Fin 3) : HasLineDerivAt ℝ (0 : Field) 0 z (Pi.single i 1) :=
  lin_aff _ _ _ _ (fun s => by simp)

theorem D_zero' (i : Fin 3) (z : Space) : D i (0 : Field) z = 0 :=
  D_of _ i z 0 (differentiableAt_const _) (LDzero z i)

theorem D_one' (i : Fin 3) (z : Space) : D i (1 : Field) z = 0 :=
  D_of _ i z 0 (differentiableAt_const _) (LDone z i)

theorem dv (a b ω : Seq) (dS : Differentiable ℝ (fS b ω)) :
    Differentiable ℝ (spectral full a b ω).v :=
  show Differentiable ℝ (fun z : Space => z 0 + (1 + fS b ω z) * z 2) by fun_prop
theorem dc (a b ω : Seq) (dS : Differentiable ℝ (fS b ω)) :
    Differentiable ℝ (spectral full a b ω).c :=
  show Differentiable ℝ (fun z : Space => 1 + fS b ω z) by fun_prop
theorem du (a b ω : Seq) (dL : Differentiable ℝ (fL b ω))
    (dR : Differentiable ℝ (fR b ω)) (dH : Differentiable ℝ (fH a)) :
    Differentiable ℝ (spectral full a b ω).u :=
  show Differentiable ℝ (fun z : Space =>
    z 1 + (z 2 - z 0)^2 - (z 0 + fL b ω z) * z 2 + 2 * z 0 + fR b ω z + fH a z) by fun_prop
theorem dg (a b ω : Seq) (dL : Differentiable ℝ (fL b ω)) (dD : Differentiable ℝ (fD a)) :
    Differentiable ℝ (spectral full a b ω).g :=
  show Differentiable ℝ (fun z : Space => 2 * (z 2 - z 0) - (z 0 + fL b ω z) + fD a z) by fun_prop

theorem dp (a b ω : Seq) (dS : Differentiable ℝ (fS b ω)) (du : Differentiable ℝ (spectral full a b ω).u) :
    Differentiable ℝ (spectral full a b ω).p :=
  show Differentiable ℝ (fun z : Space => (spectral full a b ω).u z - (1 + fS b ω z) * z 1) from
    du.sub ((differentiable_const _ |>.add dS).mul (differentiable_apply 1))

theorem galerkin_fin (n : ℕ) (a b ω : Seq) (hw : ∀ j, 1 ≤ ω j) :
    Galerkin n (spectral (part n) a b ω) := by
  rw [spectral_eq]
  have hv := dv (tr n a) (tr n b) ω (dS n b ω)
  have hc := dc (tr n a) (tr n b) ω (dS n b ω)
  have hu := du (tr n a) (tr n b) ω (dL n b ω) (dR n b ω) (dH n a)
  have hg := dg (tr n a) (tr n b) ω (dL n b ω) (dD n a)
  have hp := dp (tr n a) (tr n b) ω (dS n b ω) hu
  set F := spectral full (tr n a) (tr n b) ω with hF
  have h1 : ∀ z : Space, D 0 0 z + D 1 F.v z + D 2 1 z = 0 := by
    intro z
    rw [D_zero', D_one', D_of _ 1 z 0 (hv z) (LDv1 _ _ ω z)]; ring
  have h2 : ∀ z : Space, D 0 0 z + D 1 (F.v * F.v + (F.p - F.u)) z + D 2 (F.v - F.c) z = 0 := by
    intro z
    rw [D_zero', D_of _ 1 z _ (((hv.mul hv).add (hp.sub hu)) z) (LDvvpu _ _ ω z),
      D_of _ 2 z _ ((hv.sub hc) z) (LDvc _ _ ω z)]; ring
  have h3 : ∀ z : Space, D 0 0 z + D 1 F.v z + D 2 (1 + (F.p - F.u)) z = 0 := by
    intro z
    rw [D_zero', D_of _ 1 z 0 (hv z) (LDv1 _ _ ω z),
      D_of (1 + (F.p - F.u)) 2 z 0 (((differentiable_const (1:ℝ)).add (hp.sub hu)) z) (LDopu _ _ ω z)]; ring
  have h4 : ∀ z : Space, D 0 F.u z + D 1 (F.v * F.u - 1) z + D 2 (F.u - F.g) z = 0 := by
    intro z
    rw [D_of _ 0 z _ (hu z) (LDu0 _ _ ω (hb_tr n b) hw z (z 0 - 1) (S2_tr n a _) (by linarith)),
      D_of (F.v * F.u - 1) 1 z _ (((hv.mul hu).sub (differentiable_const (1:ℝ))) z) (LDvu _ _ ω z),
      D_of _ 2 z _ ((hu.sub hg) z) (LDug _ _ ω z (S2_tr n a _))]
    rw [Lv, Lg]; simp only [ut]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _ ψ _; simp [h1]
  · intro t _ ψ _; simp [h2]
  · intro t _ ψ _; simp [h3]
  · intro t _ ψ _; simp [h4]

end OMA.X314849

namespace OMA.X314849
open OMA.S_mo_314849 MeasureTheory Filter Topology

theorem trial_v (n : ℕ) (a b ω : Seq) : Trial n (spectral (part n) a b ω).v := by
  intro t
  refine ⟨t, 0, 1 + ∑ j ∈ Finset.range n, b j * Real.cos (ω j * t), 0, fun _ => 0, fun _ => 0, ?_⟩
  intro z hz
  subst hz
  rw [show (spectral (part n) a b ω).v z = z 0 + (1 + part n (shear b ω) z) * z 2 from rfl,
    part_shear]
  simp

theorem heat_split (n : ℕ) (a : Seq) (z : Space) :
    ∑ j ∈ Finset.range n, a j * Real.exp (-(k j)^2 * z 0) * Real.sin (k j * (z 2 - z 0)) =
    ∑ j ∈ Finset.range n, ((a j * Real.exp (-(k j)^2 * z 0) * Real.cos (k j * z 0)) * Real.sin (k j * z 2) +
      (-(a j * Real.exp (-(k j)^2 * z 0) * Real.sin (k j * z 0))) * Real.cos (k j * z 2)) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [show k j * (z 2 - z 0) = k j * z 2 - k j * z 0 by ring, Real.sin_sub]
  ring

theorem trial_u (n : ℕ) (a b ω : Seq) : Trial n (spectral (part n) a b ω).u := by
  intro t
  refine ⟨t ^ 2 + 2 * t + ∑ j ∈ Finset.range n, b j / ω j ^ 2 * (1 - Real.cos (ω j * t)), 1,
    -3 * t - ∑ j ∈ Finset.range n, b j / ω j * Real.sin (ω j * t), 1,
    fun j => a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * t),
    fun j => -(a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * t)), ?_⟩
  intro z hz
  subst hz
  rw [show (spectral (part n) a b ω).u z = z 1 + (z 2 - z 0)^2 - (z 0 + part n (prim b ω) z) * z 2 +
    2 * z 0 + part n (twice b ω) z + part n (heat a) z from rfl, part_prim, part_twice, part_heat]
  simp only
  rw [heat_split]
  ring

theorem trial_p (n : ℕ) (a b ω : Seq) : Trial n (spectral (part n) a b ω).p := by
  intro t
  refine ⟨t ^ 2 + 2 * t + ∑ j ∈ Finset.range n, b j / ω j ^ 2 * (1 - Real.cos (ω j * t)),
    1 - (1 + ∑ j ∈ Finset.range n, b j * Real.cos (ω j * t)),
    -3 * t - ∑ j ∈ Finset.range n, b j / ω j * Real.sin (ω j * t), 1,
    fun j => a j * Real.exp (-(k j)^2 * t) * Real.cos (k j * t),
    fun j => -(a j * Real.exp (-(k j)^2 * t) * Real.sin (k j * t)), ?_⟩
  intro z hz
  subst hz
  rw [show (spectral (part n) a b ω).p z = (z 1 + (z 2 - z 0)^2 - (z 0 + part n (prim b ω) z) * z 2 +
    2 * z 0 + part n (twice b ω) z + part n (heat a) z) - (1 + part n (shear b ω) z) * z 1 from rfl,
    part_prim, part_twice, part_heat, part_shear]
  simp only
  rw [heat_split]
  ring

theorem init_n (n : ℕ) (a b ω : Seq) (z : Space) (hz : z 0 = 0) :
    (spectral (part n) a b ω).u z = z 1 + z 2 ^ 2 +
      ∑ j ∈ Finset.range n, a j * Real.sin (k j * z 2) := by
  rw [show (spectral (part n) a b ω).u z = z 1 + (z 2 - z 0)^2 - (z 0 + part n (prim b ω) z) * z 2 +
    2 * z 0 + part n (twice b ω) z + part n (heat a) z from rfl, part_prim, part_twice, part_heat]
  simp [hz]

theorem init_L (a b ω : Seq) (z : Space) (hz : z 0 = 0) :
    (spectral full a b ω).u z = z 1 + z 2 ^ 2 + ∑' j, a j * Real.sin (k j * z 2) := by
  rw [Lu]
  simp [fL, fR, fH, sL, sR, hH, hz]

end OMA.X314849

namespace OMA.X314849
open OMA.S_mo_314849 MeasureTheory Filter Topology

abbrev W5 := ℝ × ℝ × ℝ × ℝ × ℝ

theorem pass_gen (fn : ℕ → Field) (g : Field) (Φ : Space × W5 → ℝ) (hΦ : Continuous Φ)
    (Sn : ℕ → Space → W5) (S : Space → W5) (hfn : ∀ n z, fn n z = Φ (z, Sn n z))
    (hg : ∀ z, g z = Φ (z, S z)) (hSn : ∀ n, Continuous (Sn n))
    (hS : ContinuousOn S {z : Space | 0 ≤ z 0})
    (hconv : ∀ z : Space, 0 ≤ z 0 → Tendsto (fun n => Sn n z) atTop (𝓝 (S z)))
    (M : ℝ) (hM : ∀ n z, 0 ≤ z 0 → ‖Sn n z‖ ≤ M) : Pass fn g := by
  have hpt : ∀ z : Space, 0 ≤ z 0 → Tendsto (fun n => fn n z) atTop (𝓝 (g z)) := by
    intro z hz
    simp only [hfn, hg]
    exact (hΦ.tendsto (z, S z)).comp (tendsto_const_nhds.prodMk_nhds (hconv z hz))
  refine ⟨hpt, ?_, ?_⟩
  · have : g = fun z => Φ (z, S z) := funext hg
    rw [this]
    exact hΦ.comp_continuousOn (continuousOn_id.prodMk hS)
  · intro φ hφ i
    have hK : IsCompact (tsupport φ ×ˢ Metric.closedBall (0 : W5) M) :=
      hφ.2.1.isCompact.prod (isCompact_closedBall 0 M)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
    have hDc := D_cont φ hφ i
    refine tendsto_integral_of_dominated_convergence (fun z => C * ‖D i φ z‖) ?_ ?_ ?_ ?_
    · intro n
      have : Continuous (fn n) := by
        have : fn n = fun z => Φ (z, Sn n z) := funext (hfn n)
        rw [this]; exact hΦ.comp (continuous_id.prodMk (hSn n))
      exact (this.mul hDc).aestronglyMeasurable
    · exact (hDc.norm.const_smul C).integrable_of_hasCompactSupport
        ((D_supp φ hφ i).norm.smul_left)
    · intro n
      refine Filter.Eventually.of_forall (fun z => ?_)
      by_cases h0 : D i φ z = 0
      · simp [h0]
      · have hz : z ∈ tsupport (D i φ) := subset_tsupport _ h0
        have hz' : z ∈ tsupport φ := tsupport_fderiv_apply_subset ℝ _ hz
        have hpos := hφ.2.2 z hz'
        have hb := hC (z, Sn n z) ⟨hz', by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hM n z hpos.le⟩
        rw [norm_mul, hfn]
        exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    · refine Filter.Eventually.of_forall (fun z => ?_)
      by_cases hz : 0 < z 0
      · exact (hpt z hz.le).mul_const _
      · rw [D_zero φ hφ i z hz]
        simp

theorem part_bound (n : ℕ) (m : Modes) (u : ℕ → ℝ) (hu : Summable u) (z : Space)
    (h : ∀ j, |m j z| ≤ u j) : |part n m z| ≤ ∑' j, u j := by
  have hu0 : ∀ j, 0 ≤ u j := fun j => le_trans (abs_nonneg _) (h j)
  rw [part, Finset.sum_apply]
  calc |∑ j ∈ Finset.range n, m j z| ≤ ∑ j ∈ Finset.range n, |m j z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range n, u j := Finset.sum_le_sum (fun j _ => h j)
    _ ≤ ∑' j, u j := hu.sum_le_tsum _ (fun j _ => hu0 j)

theorem part_tendsto (m : Modes) (u : ℕ → ℝ) (hu : Summable u) (z : Space)
    (h : ∀ j, |m j z| ≤ u j) : Tendsto (fun n => part n m z) atTop (𝓝 (full m z)) := by
  have hs : Summable (fun j => m j z) := Summable.of_norm_bounded hu (fun j => by
    rw [Real.norm_eq_abs]; exact h j)
  have := hs.hasSum.tendsto_sum_nat
  simpa [part, Finset.sum_apply, full] using this

theorem full_cont (m : Modes) (u : ℕ → ℝ) (hu : Summable u) (hc : ∀ j, Continuous (m j))
    (h : ∀ j z, 0 ≤ z 0 → |m j z| ≤ u j) : ContinuousOn (full m) {z : Space | 0 ≤ z 0} :=
  continuousOn_tsum (fun j => (hc j).continuousOn) hu (fun j z hz => by
    rw [Real.norm_eq_abs]; exact h j z hz)

theorem part_cont (n : ℕ) (m : Modes) (hc : ∀ j, Continuous (m j)) : Continuous (part n m) := by
  have : part n m = fun z => ∑ j ∈ Finset.range n, m j z := by
    funext z; rw [part, Finset.sum_apply]
  rw [this]
  exact continuous_finsetSum _ (fun j _ => hc j)

section B
variable (a b ω : Seq) (ha : Summable fun j => |a j| * k j) (hb : Summable fun j => |b j|)
  (hw : ∀ j, 1 ≤ ω j)

theorem bd_shear (j : ℕ) (z : Space) : |shear b ω j z| ≤ |b j| := by
  unfold shear; rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

include hw in
theorem bd_prim (j : ℕ) (z : Space) : |prim b ω j z| ≤ |b j| := by
  unfold prim
  have hω : 1 ≤ ω j := hw j
  rw [abs_mul, abs_div, abs_of_pos (by linarith : (0:ℝ) < ω j)]
  have h1 := Real.abs_sin_le_one (ω j * z 0)
  have h2 : |b j| / ω j ≤ |b j| := div_le_self (abs_nonneg _) hω
  calc |b j| / ω j * |Real.sin (ω j * z 0)| ≤ |b j| / ω j * 1 := by gcongr
    _ ≤ |b j| := by rw [mul_one]; exact h2

include hw in
theorem bd_twice (j : ℕ) (z : Space) : |twice b ω j z| ≤ 2 * |b j| := by
  unfold twice
  have hω : 1 ≤ ω j := hw j
  have hω2 : 1 ≤ ω j ^ 2 := by nlinarith
  rw [abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < ω j ^ 2)]
  have h1 : |1 - Real.cos (ω j * z 0)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos (ω j * z 0), Real.cos_le_one (ω j * z 0)]
  have h2 : |b j| / ω j ^ 2 ≤ |b j| := div_le_self (abs_nonneg _) hω2
  calc |b j| / ω j ^ 2 * |1 - Real.cos (ω j * z 0)| ≤ |b j| * 2 := by gcongr
    _ = 2 * |b j| := by ring

theorem bd_heat (j : ℕ) (z : Space) (hz : 0 ≤ z 0) : |heat a j z| ≤ |a j| * k j := by
  unfold heat
  have h := bound_sin j a 0 (z 0) (z 2) hz
  have h3 := one_le_k j
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(k j)^2 * z 0) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := sq_nonneg (k j); nlinarith
  have h1 := Real.abs_sin_le_one (k j * (z 2 - z 0))
  have := abs_nonneg (a j)
  calc |a j| * Real.exp (-(k j)^2 * z 0) * |Real.sin (k j * (z 2 - z 0))| ≤ |a j| * 1 * 1 := by
        gcongr
    _ ≤ |a j| * k j := by rw [mul_one]; nlinarith

theorem bd_slope (j : ℕ) (z : Space) (hz : 0 ≤ z 0) :
    |OMA.S_mo_314849.slope a j z| ≤ |a j| * k j := by
  unfold OMA.S_mo_314849.slope
  have h3 := one_le_k j
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (show (0:ℝ) < k j by linarith)]
  have he : Real.exp (-(k j)^2 * z 0) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := sq_nonneg (k j); nlinarith
  have h1 := Real.abs_cos_le_one (k j * (z 2 - z 0))
  have := abs_nonneg (a j)
  calc |a j| * Real.exp (-(k j)^2 * z 0) * |Real.cos (k j * (z 2 - z 0))| * k j ≤ |a j| * 1 * 1 * k j := by
        gcongr
    _ = |a j| * k j := by ring

noncomputable def Sn (n : ℕ) (z : Space) : W5 :=
  (part n (shear b ω) z, part n (prim b ω) z, part n (twice b ω) z, part n (heat a) z,
    part n (OMA.S_mo_314849.slope a) z)

noncomputable def Sf (z : Space) : W5 :=
  (full (shear b ω) z, full (prim b ω) z, full (twice b ω) z, full (heat a) z,
    full (OMA.S_mo_314849.slope a) z)

theorem cont_modes :
    (∀ j, Continuous (shear b ω j)) ∧ (∀ j, Continuous (prim b ω j)) ∧
    (∀ j, Continuous (twice b ω j)) ∧ (∀ j, Continuous (heat a j)) ∧
    (∀ j, Continuous (OMA.S_mo_314849.slope a j)) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · show Continuous (fun z : Space => b j * Real.cos (ω j * z 0)); fun_prop
  · show Continuous (fun z : Space => b j / ω j * Real.sin (ω j * z 0)); fun_prop
  · show Continuous (fun z : Space => b j / ω j ^ 2 * (1 - Real.cos (ω j * z 0))); fun_prop
  · show Continuous (fun z : Space => a j * Real.exp (-(k j)^2 * z 0) * Real.sin (k j * (z 2 - z 0)))
    fun_prop
  · show Continuous (fun z : Space =>
      a j * Real.exp (-(k j)^2 * z 0) * Real.cos (k j * (z 2 - z 0)) * k j)
    fun_prop

theorem Sn_cont (n : ℕ) : Continuous (Sn a b ω n) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := cont_modes a b ω
  exact (part_cont n _ c1).prodMk ((part_cont n _ c2).prodMk ((part_cont n _ c3).prodMk
    ((part_cont n _ c4).prodMk (part_cont n _ c5))))

include ha hb hw in
theorem Sf_cont : ContinuousOn (Sf a b ω) {z : Space | 0 ≤ z 0} := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := cont_modes a b ω
  exact (full_cont _ _ hb c1 (fun j z _ => bd_shear b ω j z)).prodMk
    ((full_cont _ _ hb c2 (fun j z _ => bd_prim b ω hw j z)).prodMk
    ((full_cont _ _ (hb.mul_left 2) c3 (fun j z _ => bd_twice b ω hw j z)).prodMk
    ((full_cont _ _ ha c4 (fun j z hz => bd_heat a j z hz)).prodMk
    (full_cont _ _ ha c5 (fun j z hz => bd_slope a j z hz)))))

include ha hb hw in
theorem Sn_conv (z : Space) (hz : 0 ≤ z 0) :
    Tendsto (fun n => Sn a b ω n z) atTop (𝓝 (Sf a b ω z)) :=
  (part_tendsto _ _ hb z (fun j => bd_shear b ω j z)).prodMk_nhds
    ((part_tendsto _ _ hb z (fun j => bd_prim b ω hw j z)).prodMk_nhds
    ((part_tendsto _ _ (hb.mul_left 2) z (fun j => bd_twice b ω hw j z)).prodMk_nhds
    ((part_tendsto _ _ ha z (fun j => bd_heat a j z hz)).prodMk_nhds
    (part_tendsto _ _ ha z (fun j => bd_slope a j z hz)))))

include ha hb hw in
theorem Sn_bound : ∃ M, ∀ n z, 0 ≤ z 0 → ‖Sn a b ω n z‖ ≤ M := by
  refine ⟨2 * (∑' j, |b j|) + ∑' j, |a j| * k j, fun n z hz => ?_⟩
  have hB : 0 ≤ ∑' j, |b j| := tsum_nonneg (fun j => abs_nonneg _)
  have hA : 0 ≤ ∑' j, |a j| * k j := tsum_nonneg (fun j => mul_nonneg (abs_nonneg _) (by linarith [one_le_k j]))
  have e1 := part_bound n _ _ hb z (fun j => bd_shear b ω j z)
  have e2 := part_bound n _ _ hb z (fun j => bd_prim b ω hw j z)
  have e3 := part_bound n _ _ (hb.mul_left 2) z (fun j => bd_twice b ω hw j z)
  have e4 := part_bound n _ _ ha z (fun j => bd_heat a j z hz)
  have e5 := part_bound n _ _ ha z (fun j => bd_slope a j z hz)
  rw [tsum_mul_left] at e3
  simp only [Sn, norm_prod_le_iff, Real.norm_eq_abs]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end B

end OMA.X314849

namespace OMA.X314849
open OMA.S_mo_314849 MeasureTheory Filter Topology

theorem pass_all (a b ω : Seq) (ha : Summable fun j => |a j| * k j)
    (hb : Summable fun j => |b j|) (hw : ∀ j, 1 ≤ ω j) (Φ : Space × W5 → ℝ) (hΦ : Continuous Φ)
    (fn : ℕ → Field) (g : Field) (hfn : ∀ n z, fn n z = Φ (z, Sn a b ω n z))
    (hg : ∀ z, g z = Φ (z, Sf a b ω z)) : Pass fn g := by
  obtain ⟨M, hM⟩ := Sn_bound a b ω ha hb hw
  exact pass_gen fn g Φ hΦ (Sn a b ω) (Sf a b ω) hfn hg (Sn_cont a b ω) (Sf_cont a b ω ha hb hw)
    (Sn_conv a b ω ha hb hw) M hM

end OMA.X314849

theorem OMA.solution : type_of% @OMA.S_mo_314849.main := by
  intro a b ω ha hb hw
  refine ⟨fun n => OMA.S_mo_314849.spectral (OMA.S_mo_314849.part n) a b ω,
    OMA.S_mo_314849.spectral OMA.S_mo_314849.full a b ω,
    fun n => ⟨rfl, OMA.X314849.trial_v n a b ω, OMA.X314849.trial_p n a b ω,
      OMA.X314849.trial_u n a b ω, OMA.X314849.galerkin_fin n a b ω hw,
      OMA.X314849.weak_n n a b ω hw, OMA.X314849.init_n n a b ω⟩,
    rfl, OMA.X314849.init_L a b ω,
    OMA.X314849.pass_all a b ω ha hb hw (fun p => p.1 0 + (1 + p.2.1) * p.1 2) (by fun_prop) _ _
      (fun n z => rfl) (fun z => rfl),
    OMA.X314849.pass_all a b ω ha hb hw (fun p => p.1 1 + (p.1 2 - p.1 0)^2 -
      (p.1 0 + p.2.2.1) * p.1 2 + 2 * p.1 0 + p.2.2.2.1 + p.2.2.2.2.1) (by fun_prop) _ _
      (fun n z => rfl) (fun z => rfl),
    OMA.X314849.pass_all a b ω ha hb hw (fun p => (p.1 1 + (p.1 2 - p.1 0)^2 -
      (p.1 0 + p.2.2.1) * p.1 2 + 2 * p.1 0 + p.2.2.2.1 + p.2.2.2.2.1) - (1 + p.2.1) * p.1 1)
      (by fun_prop) _ _ (fun n z => rfl) (fun z => rfl),
    OMA.X314849.pass_all a b ω ha hb hw (fun p => 1 + p.2.1) (by fun_prop) _ _
      (fun n z => rfl) (fun z => rfl),
    OMA.X314849.pass_all a b ω ha hb hw (fun p => 2 * (p.1 2 - p.1 0) - (p.1 0 + p.2.2.1) +
      p.2.2.2.2.2) (by fun_prop) _ _ (fun n z => rfl) (fun z => rfl),
    OMA.X314849.pass_all a b ω ha hb hw (fun p => (p.1 0 + (1 + p.2.1) * p.1 2) *
      (p.1 0 + (1 + p.2.1) * p.1 2)) (by fun_prop) _ _ (fun n z => rfl) (fun z => rfl),
    OMA.X314849.pass_all a b ω ha hb hw (fun p => (p.1 0 + (1 + p.2.1) * p.1 2) *
      (p.1 1 + (p.1 2 - p.1 0)^2 - (p.1 0 + p.2.2.1) * p.1 2 + 2 * p.1 0 + p.2.2.2.1 +
        p.2.2.2.2.1)) (by fun_prop) _ _ (fun n z => rfl) (fun z => rfl),
    OMA.X314849.weak_gen a b ω hb hw (OMA.X314849.S2_of a ha), ?_, ?_⟩
  · intro v c p U
    simp only [OMA.S_mo_314849.Momentum, sub_zero]
  · have hW := OMA.X314849.weak_gen a b ω hb hw (OMA.X314849.S2_of a ha)
    have cS : Continuous (OMA.X314849.fS b ω) :=
      (OMA.X314849.cont_sS b ω hb).comp (continuous_apply 0)
    refine ⟨fun U => U + ((OMA.S_mo_314849.spectral OMA.S_mo_314849.full a b ω).p -
      (OMA.S_mo_314849.spectral OMA.S_mo_314849.full a b ω).u), ?_, ?_, ?_⟩
    · funext z; simp
    · intro U hU
      have hpu : (OMA.S_mo_314849.spectral OMA.S_mo_314849.full a b ω).p -
          (OMA.S_mo_314849.spectral OMA.S_mo_314849.full a b ω).u =
          fun z => -((1 + OMA.X314849.fS b ω z) * z 1) := by
        funext z; simp only [Pi.sub_apply]; rw [OMA.X314849.Lp]; ring
      refine ⟨hU.add ?_, ?_⟩
      · rw [hpu]
        exact (((continuous_const.add cS).mul (continuous_apply 1)).neg).continuousOn
      · have e : (U + ((OMA.S_mo_314849.spectral OMA.S_mo_314849.full a b ω).p -
            (OMA.S_mo_314849.spectral OMA.S_mo_314849.full a b ω).u)) - U =
            (OMA.S_mo_314849.spectral OMA.S_mo_314849.full a b ω).p -
            (OMA.S_mo_314849.spectral OMA.S_mo_314849.full a b ω).u := by
          funext z; simp
        unfold OMA.S_mo_314849.Momentum
        rw [e]
        exact ⟨hW.1, hW.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2.1⟩
    · intro U V
      funext z; simp
