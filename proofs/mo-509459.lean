import OMAStatements.S_mo_509459
import Mathlib

namespace OMA.W3019
open OMA.S_mo_509459 ENNReal

/-- A generic `ℓ^{1/r}`-type quantity of a nonnegative sequence. -/
noncomputable def Ln (r : ℝ) (u : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  if r = 0 then ⨆ j, u j else (∑' j, u j ^ (1 / r)) ^ r

theorem W_eq (r s : ℝ) (hr : 0 ≤ r) (x : ℤ → ℂ) :
    weightedSeqNorm r s x = Ln r (fun j => ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * s))) := by
  unfold weightedSeqNorm Ln
  split_ifs with h
  · rfl
  · congr 1
    refine tsum_congr fun j => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

theorem RI_eq (N₀ N₁ : (ℤ → ℂ) → ℝ≥0∞) (θ r : ℝ) (x : ℤ → ℂ) :
    realInterpNorm N₀ N₁ θ r x =
      Ln r (fun n => ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) * peetreK N₀ N₁ ((2 : ℝ) ^ n) x) := by
  unfold realInterpNorm Ln
  rfl

theorem le_Ln (r : ℝ) (hr : 0 ≤ r) (u : ℤ → ℝ≥0∞) (j : ℤ) : u j ≤ Ln r u := by
  unfold Ln
  split_ifs with h
  · exact le_iSup u j
  · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    calc u j = (u j ^ (1 / r)) ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel h, ENNReal.rpow_one]
      _ ≤ (∑' j, u j ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow (ENNReal.le_tsum j) hr

theorem Ln_mono (r : ℝ) (hr : 0 ≤ r) {u v : ℤ → ℝ≥0∞} (h : ∀ j, u j ≤ v j) :
    Ln r u ≤ Ln r v := by
  unfold Ln
  split_ifs with h0
  · exact iSup_mono h
  · exact ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun j =>
      ENNReal.rpow_le_rpow (h j) (by positivity)) hr

theorem Ln_mono_r {r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (u : ℤ → ℝ≥0∞) : Ln r u ≤ Ln r' u := by
  by_cases h0 : r = 0
  · subst h0
    have : Ln 0 u = ⨆ j, u j := by simp [Ln]
    rw [this]
    exact iSup_le fun j => le_Ln r' hrr u j
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    have hr'pos : 0 < r' := lt_of_lt_of_le hrpos hrr
    have hB : Ln r' u = (∑' j, u j ^ (1 / r')) ^ r' := by simp [Ln, hr'pos.ne']
    have hub : ∀ j, u j ≤ Ln r' u := fun j => le_Ln r' hr'pos.le u j
    have hd : 0 ≤ 1 / r - 1 / r' := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hrpos hrr
    have key : ∑' j, u j ^ (1 / r) ≤ Ln r' u ^ (1 / r) := by
      calc ∑' j, u j ^ (1 / r) = ∑' j, u j ^ (1 / r') * u j ^ (1 / r - 1 / r') := by
            refine tsum_congr fun j => ?_
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hd]
            congr 1; ring
        _ ≤ ∑' j, u j ^ (1 / r') * Ln r' u ^ (1 / r - 1 / r') :=
            ENNReal.tsum_le_tsum fun j => by gcongr; exact hub j
        _ = (∑' j, u j ^ (1 / r')) * Ln r' u ^ (1 / r - 1 / r') := ENNReal.tsum_mul_right
        _ = Ln r' u ^ (1 / r') * Ln r' u ^ (1 / r - 1 / r') := by
            have hS : ∑' j, u j ^ (1 / r') = Ln r' u ^ (1 / r') := by
              rw [hB, ← ENNReal.rpow_mul, mul_one_div_cancel hr'pos.ne', ENNReal.rpow_one]
            rw [hS]
        _ = Ln r' u ^ (1 / r) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hd]
            congr 1; ring
    unfold Ln
    rw [if_neg h0]
    calc (∑' j, u j ^ (1 / r)) ^ r ≤ (Ln r' u ^ (1 / r)) ^ r := ENNReal.rpow_le_rpow key hrpos.le
      _ = Ln r' u := by rw [← ENNReal.rpow_mul, one_div_mul_cancel h0, ENNReal.rpow_one]

theorem Ln_one (u : ℤ → ℝ≥0∞) : Ln 1 u = ∑' j, u j := by
  simp [Ln]

theorem Ln_le_tsum {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (u : ℤ → ℝ≥0∞) : Ln r u ≤ ∑' j, u j := by
  rw [← Ln_one]; exact Ln_mono_r hr hr1 u

theorem Ln_const_mul {r : ℝ} (hr : 0 ≤ r) (c : ℝ≥0∞) (u : ℤ → ℝ≥0∞) :
    Ln r (fun j => c * u j) = c * Ln r u := by
  unfold Ln
  split_ifs with h0
  · exact (ENNReal.mul_iSup _ _).symm
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / r)]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul,
      one_div_mul_cancel h0, ENNReal.rpow_one]

theorem Ln_comp_equiv (r : ℝ) (e : ℤ ≃ ℤ) (u : ℤ → ℝ≥0∞) : Ln r (fun j => u (e j)) = Ln r u := by
  unfold Ln
  split_ifs
  · exact e.iSup_comp (g := u)
  · rw [e.tsum_eq (fun j => u j ^ (1 / r))]

theorem Ln_zero_fun (r : ℝ) (hr : 0 ≤ r) : Ln r (fun _ => 0) = 0 := by
  unfold Ln
  split_ifs with h0
  · simp
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
    simp [hrpos]


theorem holder_fin (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (J : Finset ℤ) (a w : ℤ → ℝ≥0∞)
    (hw : ∑ j ∈ J, w j ≤ 1) : ∑ j ∈ J, a j * w j ^ (1 - r) ≤ Ln r a := by
  rcases eq_or_lt_of_le hr0 with h0 | h0
  · subst h0
    have hL : Ln 0 a = ⨆ j, a j := by simp [Ln]
    rw [hL]
    calc ∑ j ∈ J, a j * w j ^ (1 - (0 : ℝ)) ≤ ∑ j ∈ J, (⨆ i, a i) * w j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [sub_zero, ENNReal.rpow_one]
          gcongr
          exact le_iSup a j
      _ = (⨆ i, a i) * ∑ j ∈ J, w j := (Finset.mul_sum _ _ _).symm
      _ ≤ (⨆ i, a i) * 1 := by gcongr
      _ = ⨆ i, a i := mul_one _
  rcases eq_or_lt_of_le hr1 with h1 | h1
  · subst h1
    rw [Ln_one]
    calc ∑ j ∈ J, a j * w j ^ (1 - (1 : ℝ)) = ∑ j ∈ J, a j := by simp
      _ ≤ ∑' j, a j := ENNReal.sum_le_tsum J
  · have hpq : (1 / r).HolderConjugate (1 / (1 - r)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, ?_⟩
      · rw [lt_one_div (by norm_num) h0]; simpa using h1
      · field_simp; ring
    have hne : r ≠ 0 := h0.ne'
    have h1r : (1 : ℝ) - r ≠ 0 := by linarith
    calc ∑ j ∈ J, a j * w j ^ (1 - r)
        ≤ (∑ j ∈ J, a j ^ (1 / r)) ^ (1 / (1 / r)) *
            (∑ j ∈ J, (w j ^ (1 - r)) ^ (1 / (1 - r))) ^ (1 / (1 / (1 - r))) :=
          ENNReal.inner_le_Lp_mul_Lq J a (fun j => w j ^ (1 - r)) hpq
      _ = (∑ j ∈ J, a j ^ (1 / r)) ^ r * (∑ j ∈ J, w j) ^ (1 - r) := by
          congr 1
          · rw [one_div_one_div]
          · rw [one_div_one_div]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← ENNReal.rpow_mul, mul_one_div_cancel h1r, ENNReal.rpow_one]
      _ ≤ (∑' j, a j ^ (1 / r)) ^ r * 1 := by
          gcongr
          · exact ENNReal.sum_le_tsum J
          · calc (∑ j ∈ J, w j) ^ (1 - r) ≤ (1 : ℝ≥0∞) ^ (1 - r) :=
                  ENNReal.rpow_le_rpow hw (by linarith)
              _ = 1 := ENNReal.one_rpow _
      _ = Ln r a := by simp [Ln, hne]

theorem TL (F : ℂ → ℂ) (hd : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1))
    (hB : ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ B) (m : ℝ) (hm : 0 ≤ m)
    (h0 : ∀ t : ℝ, ‖F (Complex.I * t)‖ ≤ m) (h1 : ∀ t : ℝ, ‖F (1 + Complex.I * t)‖ ≤ m)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : ‖F α‖ ≤ m := by
  have hz : (α : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [Complex.HadamardThreeLines.verticalClosedStrip, hα0, hα1]
  have hBdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    obtain ⟨B, hB⟩ := hB
    refine ⟨B, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage,
      Set.mem_Icc] at hz
    exact hB z hz.1 hz.2
  have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hd hBdd
    (a := m) (b := m) ?_ ?_
  · simp only [Complex.ofReal_re] at key
    calc ‖F α‖ ≤ m ^ (1 - α) * m ^ α := key
      _ = m := by rw [← Real.rpow_add' hm (by norm_num), sub_add_cancel, Real.rpow_one]
  · intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hz]
    rw [this]; exact h0 _
  · intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have : z = 1 + Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [hz]
    rw [this]; exact h1 _

theorem dcl_sum (J : Finset ℤ) (g : ℤ → ℂ → ℂ) (s : Set ℂ) (h : ∀ j, DiffContOnCl ℂ (g j) s) :
    DiffContOnCl ℂ (fun z => ∑ j ∈ J, g j z) s := by
  induction J using Finset.induction_on with
  | empty => simpa using (diffContOnCl_const (c := (0 : ℂ)))
  | insert a J ha ih =>
    have : (fun z => ∑ j ∈ insert a J, g j z) = fun z => g a z + ∑ j ∈ J, g j z :=
      funext fun z => Finset.sum_insert ha
    rw [this]
    exact (h a).add ih

theorem norm_exp_mul (μ : ℝ) (z : ℂ) (α : ℝ) :
    ‖Complex.exp ((μ : ℂ) * (z - α))‖ = Real.exp (μ * (z.re - α)) := by
  rw [Complex.norm_exp]
  congr 1
  simp

theorem TLcomb (f : ℂ → ℤ → ℂ)
    (hd : ∀ j : ℤ, DiffContOnCl ℂ (fun z => f z j) (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1))
    (hb : ∀ j : ℤ, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z j‖ ≤ B)
    (J : Finset ℤ) (c : ℤ → ℂ) (μ : ℤ → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (m : ℝ) (hm : 0 ≤ m)
    (h0 : ∀ t : ℝ, ∑ j ∈ J, ‖f (Complex.I * t) j‖ * (‖c j‖ * Real.exp (-(μ j * α))) ≤ m)
    (h1 : ∀ t : ℝ, ∑ j ∈ J, ‖f (1 + Complex.I * t) j‖ * (‖c j‖ * Real.exp (μ j * (1 - α))) ≤ m) :
    ‖∑ j ∈ J, f α j * c j‖ ≤ m := by
  set F : ℂ → ℂ := fun z => ∑ j ∈ J, f z j * (c j * Complex.exp ((μ j : ℂ) * (z - α))) with hF
  have hFα : F α = ∑ j ∈ J, f α j * c j := by simp [F]
  have hnF : ∀ z : ℂ, ‖F z‖ ≤ ∑ j ∈ J, ‖f z j‖ * (‖c j‖ * Real.exp (μ j * (z.re - α))) := by
    intro z
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_mul, norm_mul, norm_exp_mul]
  rw [← hFα]
  refine TL F ?_ ?_ m hm ?_ ?_ α hα0 hα1
  · refine dcl_sum J (fun j z => f z j * (c j * Complex.exp ((μ j : ℂ) * (z - α)))) _ fun j => ?_
    have hg : DiffContOnCl ℂ (fun z : ℂ => c j * Complex.exp ((μ j : ℂ) * (z - α)))
        (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1) := by
      apply Differentiable.diffContOnCl
      fun_prop
    exact (hd j).smul hg
  · choose B hB using hb
    refine ⟨∑ j ∈ J, B j * (‖c j‖ * Real.exp |μ j|), fun z hz0 hz1 => (hnF z).trans ?_⟩
    refine Finset.sum_le_sum fun j _ => ?_
    have hBj : 0 ≤ B j := (norm_nonneg _).trans (hB j z hz0 hz1)
    gcongr
    · exact hB j z hz0 hz1
    · have : |z.re - α| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc μ j * (z.re - α) ≤ |μ j * (z.re - α)| := le_abs_self _
        _ = |μ j| * |z.re - α| := abs_mul _ _
        _ ≤ |μ j| * 1 := by gcongr
        _ = |μ j| := mul_one _
  · intro t
    refine (hnF _).trans (le_of_eq_of_le ?_ (h0 t))
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 3
    simp
  · intro t
    refine (hnF _).trans (le_of_eq_of_le ?_ (h1 t))
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 3
    simp

theorem two_rpow (a : ℝ) : (2 : ℝ) ^ a = Real.exp (Real.log 2 * a) :=
  Real.rpow_def_of_pos two_pos a

theorem real_holder (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (J : Finset ℤ) (u v : ℤ → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (hvs : ∑ j ∈ J, v j ≤ 1) (m : ℝ) (hm : 0 ≤ m)
    (hL : Ln r (fun j => ENNReal.ofReal (u j)) ≤ ENNReal.ofReal m) :
    ∑ j ∈ J, u j * v j ^ (1 - r) ≤ m := by
  rw [← ENNReal.ofReal_le_ofReal_iff hm]
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hu j) (Real.rpow_nonneg (hv j) _))]
  have hw : ∑ j ∈ J, ENNReal.ofReal (v j) ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hv j)]
    simpa using ENNReal.ofReal_le_ofReal hvs
  refine le_trans (le_of_eq ?_) ((holder_fin r hr0 hr1 J (fun j => ENNReal.ofReal (u j))
    (fun j => ENNReal.ofReal (v j)) hw).trans hL)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_mul (hu j), ENNReal.ofReal_rpow_of_nonneg (hv j) (by linarith)]

theorem lower_bound (r0 r1 s0 s1 α : ℝ) (hr0 : 0 ≤ r0) (hr0' : r0 ≤ 1) (hr1 : 0 ≤ r1)
    (hr1' : r1 ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (M : ℝ≥0∞) (f : ℂ → ℤ → ℂ)
    (hd : ∀ j : ℤ, DiffContOnCl ℂ (fun z => f z j) (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1))
    (hb : ∀ j : ℤ, ∃ B : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z j‖ ≤ B)
    (h0 : ∀ t : ℝ, weightedSeqNorm r0 s0 (f (Complex.I * (t : ℂ))) ≤ M)
    (h1 : ∀ t : ℝ, weightedSeqNorm r1 s1 (f (1 + Complex.I * (t : ℂ))) ≤ M) :
    weightedSeqNorm ((1 - α) * r0 + α * r1) ((1 - α) * s0 + α * s1) (f (α : ℂ)) ≤ M := by
  rcases eq_or_ne M ⊤ with hM | hM
  · rw [hM]; exact le_top
  set m := M.toReal with hm_def
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hMm : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hM).symm
  have A0 : ∀ (t : ℝ) (j : ℤ), ‖f (Complex.I * t) j‖ * (2 : ℝ) ^ ((j : ℝ) * s0) ≤ m := by
    intro t j
    have := (le_Ln r0 hr0 _ j).trans ((W_eq r0 s0 hr0 _).symm.le.trans (h0 t))
    rw [hMm] at this
    exact (ENNReal.ofReal_le_ofReal_iff hm).1 this
  have A1 : ∀ (t : ℝ) (j : ℤ), ‖f (1 + Complex.I * t) j‖ * (2 : ℝ) ^ ((j : ℝ) * s1) ≤ m := by
    intro t j
    have := (le_Ln r1 hr1 _ j).trans ((W_eq r1 s1 hr1 _).symm.le.trans (h1 t))
    rw [hMm] at this
    exact (ENNReal.ofReal_le_ofReal_iff hm).1 this
  have hcoord : ∀ j : ℤ, ‖f α j‖ * (2 : ℝ) ^ ((j : ℝ) * ((1 - α) * s0 + α * s1)) ≤ m := by
    intro j
    have key := TLcomb f hd hb {j}
      (fun _ => (((2 : ℝ) ^ ((j : ℝ) * ((1 - α) * s0 + α * s1)) : ℝ) : ℂ))
      (fun _ => (j : ℝ) * (s1 - s0) * Real.log 2) α hα0.le hα1.le m hm ?_ ?_
    · rw [Finset.sum_singleton, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        at key
      exact key
    · intro t
      rw [Finset.sum_singleton]
      convert A0 t j using 2
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), two_rpow, two_rpow,
        ← Real.exp_add]
      congr 1; ring
    · intro t
      rw [Finset.sum_singleton]
      convert A1 t j using 2
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), two_rpow, two_rpow,
        ← Real.exp_add]
      congr 1; ring
  have hra0 : 0 ≤ (1 - α) * r0 + α * r1 :=
    add_nonneg (mul_nonneg (by linarith) hr0) (mul_nonneg hα0.le hr1)
  rcases eq_or_lt_of_le hra0 with hz | hpos
  · rw [W_eq _ _ hra0, ← hz]
    have : Ln 0 (fun j => ENNReal.ofReal (‖f (α : ℂ) j‖ * (2 : ℝ) ^ ((j : ℝ) *
        ((1 - α) * s0 + α * s1)))) = ⨆ j, ENNReal.ofReal (‖f (α : ℂ) j‖ * (2 : ℝ) ^ ((j : ℝ) *
        ((1 - α) * s0 + α * s1))) := by simp [Ln]
    rw [this, hMm]
    exact iSup_le fun j => ENNReal.ofReal_le_ofReal (hcoord j)
  -- the case of positive exponent
  set ra := (1 - α) * r0 + α * r1 with hra_def
  set sa := (1 - α) * s0 + α * s1 with hsa_def
  set p := 1 / ra with hp_def
  have hp : p * ra = 1 := one_div_mul_cancel hpos.ne'
  have hp1 : 1 ≤ p := by
    rw [hp_def, le_one_div (by norm_num) hpos]
    simp only [div_one]
    nlinarith
  have hp0 : 0 < p := by linarith
  set Y : ℤ → ℝ := fun j => ‖f (α : ℂ) j‖ * (2 : ℝ) ^ ((j : ℝ) * sa) with hY_def
  have hY0 : ∀ j, 0 ≤ Y j := fun j => by positivity
  have fin_bound : ∀ J : Finset ℤ, ∑ j ∈ J, Y j ^ p ≤ m ^ p := by
    intro J
    set T := ∑ j ∈ J, Y j ^ p with hT_def
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hY0 j) _
    rcases eq_or_lt_of_le hT0 with hT | hT
    · rw [← hT]; exact Real.rpow_nonneg hm _
    set S := T ^ ra with hS_def
    have hS : 0 < S := Real.rpow_pos_of_pos hT _
    have hSp : S ^ p = T := by
      rw [hS_def, ← Real.rpow_mul hT0, mul_comm, hp, Real.rpow_one]
    have hsumw : ∑ j ∈ J, (Y j / S) ^ p = 1 := by
      have : ∀ j ∈ J, (Y j / S) ^ p = Y j ^ p / T := fun j _ => by
        rw [Real.div_rpow (hY0 j) hS.le, hSp]
      rw [Finset.sum_congr rfl this, ← Finset.sum_div, div_self hT.ne']
    have hSm : S ≤ m := by
      set c : ℤ → ℂ := fun j => (starRingEnd ℂ (f (α : ℂ) j) / (‖f (α : ℂ) j‖ : ℂ)) *
        (((2 : ℝ) ^ ((j : ℝ) * sa) * (Y j / S) ^ (p - 1) : ℝ) : ℂ) with hc_def
      set μ : ℤ → ℝ := fun j => -((r1 - r0) * p) * Real.log (Y j / S) +
        (j : ℝ) * (s1 - s0) * Real.log 2 with hμ_def
      -- norms of the coefficients
      have hcn : ∀ j, ‖c j‖ ≤ (2 : ℝ) ^ ((j : ℝ) * sa) * (Y j / S) ^ (p - 1) ∧
          (f (α : ℂ) j ≠ 0 → ‖c j‖ = (2 : ℝ) ^ ((j : ℝ) * sa) * (Y j / S) ^ (p - 1)) := by
        intro j
        have hρ : 0 ≤ (2 : ℝ) ^ ((j : ℝ) * sa) * (Y j / S) ^ (p - 1) := by positivity
        by_cases hx : f (α : ℂ) j = 0
        · refine ⟨?_, fun h => absurd hx h⟩
          simp [c, hx, hρ]
        · have : ‖c j‖ = (2 : ℝ) ^ ((j : ℝ) * sa) * (Y j / S) ^ (p - 1) := by
            simp only [c, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg hρ, Complex.norm_real, norm_norm]
            rw [div_self (norm_ne_zero_iff.2 hx), one_mul]
          exact ⟨this.le, fun _ => this⟩
      have hxc : ∀ j, f (α : ℂ) j * c j = ((S * (Y j / S) ^ p : ℝ) : ℂ) := by
        intro j
        by_cases hx : f (α : ℂ) j = 0
        · have hYj : Y j = 0 := by simp [Y, hx]
          simp [hx, hYj, Real.zero_rpow hp0.ne']
        · have hn : (‖f (α : ℂ) j‖ : ℂ) ≠ 0 := by
            exact_mod_cast norm_ne_zero_iff.2 hx
          have hYp : 0 < Y j := by
            have := norm_pos_iff.2 hx
            positivity
          have h1 : f (α : ℂ) j * c j = ((‖f (α : ℂ) j‖ * ((2 : ℝ) ^ ((j : ℝ) * sa) *
              (Y j / S) ^ (p - 1)) : ℝ) : ℂ) := by
            simp only [c]
            rw [← mul_assoc, mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast
            field_simp
          rw [h1]
          congr 1
          have hYS : 0 < Y j / S := div_pos hYp hS
          rw [Real.rpow_sub_one hYS.ne', ← mul_assoc]
          change Y j * _ = _
          field_simp
      have key := TLcomb f hd hb J c μ α hα0.le hα1.le m hm ?_ ?_
      · rw [Finset.sum_congr rfl fun j _ => hxc j, ← Complex.ofReal_sum, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => by positivity),
          ← Finset.mul_sum, hsumw, mul_one] at key
        exact key
      · intro t
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) (real_holder r0 hr0 hr0' J
          (fun j => ‖f (Complex.I * t) j‖ * (2 : ℝ) ^ ((j : ℝ) * s0)) (fun j => (Y j / S) ^ p)
          (fun j => by positivity) (fun j => by positivity) hsumw.le m hm ?_)
        · rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          by_cases hx : f (α : ℂ) j = 0
          · have hc0 : ‖c j‖ = 0 := by simp [c, hx]
            rw [hc0, zero_mul]; positivity
          · rw [(hcn j).2 hx]
            have hYp : 0 < Y j := by
              have := norm_pos_iff.2 hx
              positivity
            have hYS : 0 < Y j / S := div_pos hYp hS
            apply le_of_eq
            rw [← Real.rpow_mul hYS.le, two_rpow, two_rpow, Real.rpow_def_of_pos hYS,
              Real.rpow_def_of_pos hYS, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            simp only [μ]
            linear_combination (Real.log (Y j / S)) * hp
        · rw [← W_eq r0 s0 hr0, ← hMm]; exact h0 t
      · intro t
        refine le_trans (Finset.sum_le_sum fun j _ => ?_) (real_holder r1 hr1 hr1' J
          (fun j => ‖f (1 + Complex.I * t) j‖ * (2 : ℝ) ^ ((j : ℝ) * s1))
          (fun j => (Y j / S) ^ p)
          (fun j => by positivity) (fun j => by positivity) hsumw.le m hm ?_)
        · rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          by_cases hx : f (α : ℂ) j = 0
          · have hc0 : ‖c j‖ = 0 := by simp [c, hx]
            rw [hc0, zero_mul]; positivity
          · rw [(hcn j).2 hx]
            have hYp : 0 < Y j := by
              have := norm_pos_iff.2 hx
              positivity
            have hYS : 0 < Y j / S := div_pos hYp hS
            apply le_of_eq
            rw [← Real.rpow_mul hYS.le, two_rpow, two_rpow, Real.rpow_def_of_pos hYS,
              Real.rpow_def_of_pos hYS, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1
            simp only [μ]
            linear_combination (Real.log (Y j / S)) * hp
        · rw [← W_eq r1 s1 hr1, ← hMm]; exact h1 t
    rw [← hSp]
    exact Real.rpow_le_rpow hS.le hSm hp0.le
  unfold weightedSeqNorm
  rw [if_neg hpos.ne']
  have hsum : ∑' j, ENNReal.ofReal ((‖f (α : ℂ) j‖ * (2 : ℝ) ^ ((j : ℝ) * sa)) ^ (1 / ra)) ≤
      ENNReal.ofReal (m ^ p) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun J => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (fin_bound J)
  calc _ ≤ (ENNReal.ofReal (m ^ p)) ^ ra := ENNReal.rpow_le_rpow hsum hpos.le
    _ = M := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpos.le, ← Real.rpow_mul hm, hp,
        Real.rpow_one, hMm]

theorem upper_of_lambda (r0 r1 s0 s1 α : ℝ) (hr0 : 0 ≤ r0) (hr1 : 0 ≤ r1) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (x : ℤ → ℂ)
    (lam : ℤ → ℝ) (M : ℝ≥0∞)
    (h0 : Ln r0 (fun j => ENNReal.ofReal (‖x j‖ * Real.exp (-(lam j * α)) *
      (2 : ℝ) ^ ((j : ℝ) * s0))) ≤ M)
    (h1 : Ln r1 (fun j => ENNReal.ofReal (‖x j‖ * Real.exp (lam j * (1 - α)) *
      (2 : ℝ) ^ ((j : ℝ) * s1))) ≤ M) :
    calderonNorm (weightedSeqNorm r0 s0) (weightedSeqNorm r1 s1) α x ≤ M := by
  refine sInf_le ⟨fun z j => x j * Complex.exp ((lam j : ℂ) * (z - α)), ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply Differentiable.diffContOnCl
    fun_prop
  · intro j
    refine ⟨‖x j‖ * Real.exp |lam j|, fun z hz0 hz1 => ?_⟩
    rw [norm_mul, norm_exp_mul]
    gcongr
    have : |z.re - α| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc lam j * (z.re - α) ≤ |lam j * (z.re - α)| := le_abs_self _
      _ = |lam j| * |z.re - α| := abs_mul _ _
      _ ≤ |lam j| * 1 := by gcongr
      _ = |lam j| := mul_one _
  · intro t
    rw [W_eq _ _ hr0]
    refine le_trans (le_of_eq ?_) h0
    congr 1; funext j; congr 1
    rw [norm_mul, norm_exp_mul]
    congr 2
    simp
  · intro t
    rw [W_eq _ _ hr1]
    refine le_trans (le_of_eq ?_) h1
    congr 1; funext j; congr 1
    rw [norm_mul, norm_exp_mul]
    congr 2
    simp
  · funext j; simp

theorem pow_seq (ρ σ : ℝ) (hρ : 0 < ρ) (hσ : 0 ≤ σ) (y : ℤ → ℝ≥0∞) (hA0 : Ln ρ y ≠ 0)
    (hAt : Ln ρ y ≠ ⊤) :
    Ln σ (fun j => Ln ρ y * (y j / Ln ρ y) ^ (σ * (1 / ρ))) ≤ Ln ρ y := by
  set A := Ln ρ y with hA_def
  rcases eq_or_lt_of_le hσ with h | h
  · subst h
    simp [Ln]
  · have hA : A = (∑' j, y j ^ (1 / ρ)) ^ ρ := by simp [A, Ln, hρ.ne']
    have hsum : ∑' j, y j ^ (1 / ρ) = A ^ (1 / ρ) := by
      rw [hA, ← ENNReal.rpow_mul, mul_one_div_cancel hρ.ne', ENNReal.rpow_one]
    have hA1 : A ^ (1 / ρ) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hA0, hρ, hρ.le]
    have hA2 : A ^ (1 / ρ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hAt
    unfold Ln
    rw [if_neg h.ne']
    apply le_of_eq
    have he : σ * (1 / ρ) * (1 / σ) = 1 / ρ := by field_simp
    have : ∀ j, (A * (y j / A) ^ (σ * (1 / ρ))) ^ (1 / σ) =
        A ^ (1 / σ) * (y j ^ (1 / ρ) * (A ^ (1 / ρ))⁻¹) := by
      intro j
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, he,
        ENNReal.div_rpow_of_nonneg _ _ (by positivity), div_eq_mul_inv (y j ^ (1 / ρ))]
    rw [tsum_congr this, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hsum,
      ENNReal.mul_inv_cancel hA1 hA2, mul_one, ← ENNReal.rpow_mul, one_div_mul_cancel h.ne',
      ENNReal.rpow_one]


theorem part1_upper (r0 r1 s0 s1 α : ℝ) (hr0 : 0 ≤ r0) (hr0' : r0 ≤ 1) (hr1 : 0 ≤ r1)
    (hr1' : r1 ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (x : ℤ → ℂ) :
    calderonNorm (weightedSeqNorm r0 s0) (weightedSeqNorm r1 s1) α x ≤
      weightedSeqNorm ((1 - α) * r0 + α * r1) ((1 - α) * s0 + α * s1) x := by
  have hra0 : 0 ≤ (1 - α) * r0 + α * r1 :=
    add_nonneg (mul_nonneg (by linarith) hr0) (mul_nonneg hα0.le hr1)
  by_cases hr : r0 = r1
  · subst hr
    have hrr : (1 - α) * r0 + α * r0 = r0 := by ring
    rw [hrr]
    refine upper_of_lambda r0 r0 s0 s1 α hr0 hr0 hα0.le hα1.le x
      (fun j => -((j : ℝ) * (s1 - s0) * Real.log 2)) _ ?_ ?_
    · rw [W_eq _ _ hr0]
      apply le_of_eq; congr 1; funext j; congr 1
      rw [mul_assoc, two_rpow, two_rpow, ← Real.exp_add]; congr 2; ring
    · rw [W_eq _ _ hr0]
      apply le_of_eq; congr 1; funext j; congr 1
      rw [mul_assoc, two_rpow, two_rpow, ← Real.exp_add]; congr 2; ring
  have hpos : 0 < (1 - α) * r0 + α * r1 := by
    rcases eq_or_lt_of_le hra0 with h | h
    · exfalso
      have e1 : (1 - α) * r0 = 0 := by
        have := mul_nonneg (show (0 : ℝ) ≤ 1 - α by linarith) hr0
        have := mul_nonneg hα0.le hr1
        linarith
      have e2 : α * r1 = 0 := by linarith
      have h0 : r0 = 0 := by
        rcases mul_eq_zero.1 e1 with h | h
        · linarith
        · exact h
      have h1 : r1 = 0 := by
        rcases mul_eq_zero.1 e2 with h | h
        · linarith
        · exact h
      exact hr (h0.trans h1.symm)
    · exact h
  set ra := (1 - α) * r0 + α * r1 with hra_def
  set sa := (1 - α) * s0 + α * s1 with hsa_def
  set p := 1 / ra with hp_def
  have hp : p * ra = 1 := one_div_mul_cancel hpos.ne'
  set y : ℤ → ℝ≥0∞ := fun j => ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * sa)) with hy_def
  rw [W_eq _ _ hra0]
  change _ ≤ Ln ra y
  set A := Ln ra y with hA_def
  rcases eq_or_ne A ⊤ with hAt | hAt
  · rw [hAt]; exact le_top
  rcases eq_or_ne A 0 with hA0 | hA0
  · have hx : ∀ j, x j = 0 := by
      intro j
      have := le_Ln ra hra0 y j
      rw [← hA_def, hA0, nonpos_iff_eq_zero, hy_def, ENNReal.ofReal_eq_zero] at this
      have h2 : 0 < (2 : ℝ) ^ ((j : ℝ) * sa) := by positivity
      have : ‖x j‖ ≤ 0 := by
        rcases le_or_gt ‖x j‖ 0 with hc | hc
        · exact hc
        · have := mul_pos hc h2
          linarith
      exact norm_le_zero_iff.1 this
    refine upper_of_lambda r0 r1 s0 s1 α hr0 hr1 hα0.le hα1.le x (fun _ => 0) _ ?_ ?_
    · refine le_trans (le_of_eq ?_) zero_le
      rw [← Ln_zero_fun r0 hr0]
      congr 1; funext j; simp [hx j]
    · refine le_trans (le_of_eq ?_) zero_le
      rw [← Ln_zero_fun r1 hr1]
      congr 1; funext j; simp [hx j]
  set a := A.toReal with ha_def
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAt
  have hAa : ENNReal.ofReal a = A := ENNReal.ofReal_toReal hAt
  set Y : ℤ → ℝ := fun j => ‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * sa) with hY_def
  set lam : ℤ → ℝ := fun j => (r1 - r0) * p * Real.log (Y j / a) -
    (j : ℝ) * (s1 - s0) * Real.log 2 with hlam_def
  have conv : ∀ (j : ℤ) (e : ℝ), x j ≠ 0 →
      ENNReal.ofReal (a * (Y j / a) ^ e) = A * (y j / A) ^ e := by
    intro j e hx
    have hYp : 0 < Y j := by
      have := norm_pos_iff.2 hx
      positivity
    rw [ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_rpow_of_pos (div_pos hYp ha),
      ENNReal.ofReal_div_of_pos ha, hAa]
  have hLq : ∀ j, x j ≠ 0 → Real.log (Y j / a) =
      Real.log ‖x j‖ + Real.log 2 * ((j : ℝ) * sa) - Real.log a := by
    intro j hx
    have h2 : 0 < (2 : ℝ) ^ ((j : ℝ) * sa) := by positivity
    rw [Real.log_div (by positivity) ha.ne', Real.log_mul (norm_ne_zero_iff.2 hx) h2.ne',
      Real.log_rpow two_pos]
    ring
  refine upper_of_lambda r0 r1 s0 s1 α hr0 hr1 hα0.le hα1.le x lam _ ?_ ?_
  · refine le_trans (Ln_mono r0 hr0 (v := fun j => A * (y j / A) ^ (r0 * (1 / ra))) fun j => ?_)
      (pow_seq ra r0 hpos hr0 y hA0 hAt)
    by_cases hx : x j = 0
    · simp [hx]
    apply le_of_eq
    rw [← conv j _ hx]
    congr 1
    have hYp : 0 < Y j := by
      have := norm_pos_iff.2 hx
      positivity
    have key : ∀ L : ℝ, a * Real.exp L = Real.exp (Real.log a + L) := fun L => by
      rw [Real.exp_add, Real.exp_log ha]
    rw [Real.rpow_def_of_pos (div_pos hYp ha), two_rpow,
      ← Real.exp_log (norm_pos_iff.2 hx), ← Real.exp_add, ← Real.exp_add, key]
    congr 1
    have := hLq j hx
    simp only [lam]
    linear_combination (-Real.log (Y j / a)) * hp - this
  · refine le_trans (Ln_mono r1 hr1 (v := fun j => A * (y j / A) ^ (r1 * (1 / ra))) fun j => ?_)
      (pow_seq ra r1 hpos hr1 y hA0 hAt)
    by_cases hx : x j = 0
    · simp [hx]
    apply le_of_eq
    rw [← conv j _ hx]
    congr 1
    have hYp : 0 < Y j := by
      have := norm_pos_iff.2 hx
      positivity
    have key : ∀ L : ℝ, a * Real.exp L = Real.exp (Real.log a + L) := fun L => by
      rw [Real.exp_add, Real.exp_log ha]
    rw [Real.rpow_def_of_pos (div_pos hYp ha), two_rpow,
      ← Real.exp_log (norm_pos_iff.2 hx), ← Real.exp_add, ← Real.exp_add, key]
    congr 1
    have := hLq j hx
    simp only [lam]
    linear_combination (-Real.log (Y j / a)) * hp - this

theorem part1 (r0 r1 s0 s1 α : ℝ) (hr0 : 0 ≤ r0) (hr0' : r0 ≤ 1) (hr1 : 0 ≤ r1)
    (hr1' : r1 ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) (x : ℤ → ℂ) :
    calderonNorm (weightedSeqNorm r0 s0) (weightedSeqNorm r1 s1) α x =
      weightedSeqNorm ((1 - α) * r0 + α * r1) ((1 - α) * s0 + α * s1) x := by
  refine le_antisymm (part1_upper r0 r1 s0 s1 α hr0 hr0' hr1 hr1' hα0 hα1 x) (le_sInf ?_)
  rintro M ⟨f, hd, hb, h0, h1, rfl⟩
  exact lower_bound r0 r1 s0 s1 α hr0 hr0' hr1 hr1' hα0 hα1 M f hd hb h0 h1

theorem tsum_holder (f g : ℤ → ℝ≥0∞) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∑' j, f j * g j ≤ (∑' j, f j ^ p) ^ (1 / p) * (∑' j, g j ^ q) ^ (1 / q) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => (ENNReal.inner_le_Lp_mul_Lq s f g hpq).trans ?_
  gcongr
  · exact ENNReal.sum_le_tsum s
  · exact ENNReal.sum_le_tsum s

theorem jensen (a b : ℤ → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑' j, a j * b j) ^ p ≤ (∑' j, b j) ^ (p - 1) * ∑' j, a j ^ p * b j := by
  rcases eq_or_lt_of_le hp with h | h
  · subst h; simp
  set q := p / (p - 1) with hq_def
  have hp1 : 0 < p - 1 := by linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨h, ?_⟩
    rw [hq_def]; field_simp; ring
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by positivity
  have hsplit : ∀ j, a j * b j = (a j * b j ^ (1 / p)) * b j ^ (1 / q) := by
    intro j
    rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have : 1 / p + 1 / q = 1 := by
      have := hpq.inv_add_inv_eq_one
      simpa [one_div] using this
    rw [this, ENNReal.rpow_one]
  have h1 := tsum_holder (fun j => a j * b j ^ (1 / p)) (fun j => b j ^ (1 / q)) hpq
  rw [← tsum_congr hsplit] at h1
  have e1 : ∀ j, (a j * b j ^ (1 / p)) ^ p = a j ^ p * b j := by
    intro j
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have e2 : ∀ j, (b j ^ (1 / q)) ^ q = b j := by
    intro j
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  simp only [e1, e2] at h1
  calc (∑' j, a j * b j) ^ p
      ≤ ((∑' j, a j ^ p * b j) ^ (1 / p) * (∑' j, b j) ^ (1 / q)) ^ p :=
        ENNReal.rpow_le_rpow h1 hp0.le
    _ = (∑' j, b j) ^ (p - 1) * ∑' j, a j ^ p * b j := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
        congr 2
        rw [hq_def]; field_simp

theorem young (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y κ : ℤ → ℝ≥0∞) (hK0 : ∑' m, κ m ≠ 0)
    (hKt : ∑' m, κ m ≠ ⊤) :
    Ln r (fun n => ∑' j, y j * κ (n + j)) ≤ (∑' m, κ m) * Ln r y := by
  set K := ∑' m, κ m with hK_def
  have shift : ∀ n : ℤ, ∑' j, κ (n + j) = K := fun n => (Equiv.addLeft n).tsum_eq κ
  rcases eq_or_lt_of_le hr0 with h | h
  · subst h
    simp only [Ln, if_pos rfl]
    refine iSup_le fun n => ?_
    calc ∑' j, y j * κ (n + j) ≤ ∑' j, (⨆ i, y i) * κ (n + j) :=
          ENNReal.tsum_le_tsum fun j => by gcongr; exact le_iSup y j
      _ = K * ⨆ i, y i := by rw [ENNReal.tsum_mul_left, shift, mul_comm]
  · set p := 1 / r with hp_def
    have hp1 : 1 ≤ p := by rw [hp_def, le_one_div (by norm_num) h]; simpa using hr1
    have hp0 : 0 < p := by linarith
    simp only [Ln, if_neg h.ne']
    have step : ∑' n, (∑' j, y j * κ (n + j)) ^ p ≤ K ^ p * ∑' j, y j ^ p := by
      calc ∑' n, (∑' j, y j * κ (n + j)) ^ p
          ≤ ∑' n, K ^ (p - 1) * ∑' j, y j ^ p * κ (n + j) := by
            refine ENNReal.tsum_le_tsum fun n => ?_
            have := jensen y (fun j => κ (n + j)) hp1
            rw [shift] at this
            exact this
        _ = K ^ (p - 1) * ∑' j, y j ^ p * K := by
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
            congr 1
            refine tsum_congr fun j => ?_
            rw [ENNReal.tsum_mul_left]
            congr 1
            exact (Equiv.addRight j).tsum_eq κ
        _ = K ^ p * ∑' j, y j ^ p := by
            rw [ENNReal.tsum_mul_right, ← mul_assoc, mul_comm _ K, ← mul_assoc]
            congr 1
            nth_rewrite 1 [← ENNReal.rpow_one K]
            rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)]
            congr 1; ring
    calc (∑' n, (∑' j, y j * κ (n + j)) ^ p) ^ r ≤ (K ^ p * ∑' j, y j ^ p) ^ r :=
          ENNReal.rpow_le_rpow step h.le
      _ = K * (∑' j, y j ^ p) ^ r := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h.le, ← ENNReal.rpow_mul, hp_def,
            one_div_mul_cancel h.ne', ENNReal.rpow_one]

noncomputable def kap (θ : ℝ) (m : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (if 0 ≤ m then (2 : ℝ) ^ (-(m : ℝ) * θ) else (2 : ℝ) ^ ((m : ℝ) * (1 - θ)))

theorem kap_ne_top (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) : ∑' m, kap θ m ≠ ⊤ := by
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · have hq : (2 : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have : ∀ n : ℕ, kap θ n = ENNReal.ofReal (((2 : ℝ) ^ (-θ)) ^ n) := by
      intro n
      simp only [kap]
      rw [if_pos (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [tsum_congr this, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by positivity) hq)]
    exact ENNReal.ofReal_ne_top
  · have hq : (2 : ℝ) ^ (-(1 - θ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have : ∀ n : ℕ, kap θ (-(n + 1)) =
        ENNReal.ofReal (((2 : ℝ) ^ (-(1 - θ))) ^ n * (2 : ℝ) ^ (-(1 - θ))) := by
      intro n
      simp only [kap]
      rw [if_neg (by omega)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [tsum_congr this, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_right _)]
    exact ENNReal.ofReal_ne_top

theorem kap_ne_zero (θ : ℝ) : ∑' m, kap θ m ≠ 0 := by
  have h : kap θ 0 = 1 := by simp [kap]
  intro h0
  have := ENNReal.le_tsum (f := kap θ) 0
  rw [h0, h] at this
  exact absurd this (by norm_num)

theorem key3 (u a b c d : ℝ) (h : a + b = c + d) :
    (2 : ℝ) ^ a * (u * (2 : ℝ) ^ b) = u * (2 : ℝ) ^ c * (2 : ℝ) ^ d := by
  have : Real.exp (Real.log 2 * a) * Real.exp (Real.log 2 * b) =
      Real.exp (Real.log 2 * c) * Real.exp (Real.log 2 * d) := by
    rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, h]
  rw [two_rpow, two_rpow, two_rpow, two_rpow]
  linear_combination u * this

theorem key4 (u a e b c d : ℝ) (h : a + e + b = c + d) :
    (2 : ℝ) ^ a * ((2 : ℝ) ^ e * (u * (2 : ℝ) ^ b)) = u * (2 : ℝ) ^ c * (2 : ℝ) ^ d := by
  have : Real.exp (Real.log 2 * a) * Real.exp (Real.log 2 * e) * Real.exp (Real.log 2 * b) =
      Real.exp (Real.log 2 * c) * Real.exp (Real.log 2 * d) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, ← mul_add, h]
  rw [two_rpow, two_rpow, two_rpow, two_rpow, two_rpow]
  linear_combination u * this

theorem upperK (rp θ : ℝ) (hrp0 : 0 ≤ rp) (hrp1 : rp ≤ 1) (n : ℤ) (x : ℤ → ℂ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
      peetreK (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) ((2 : ℝ) ^ n) x ≤
      ∑' j, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ)) * kap θ (n + j) := by
  set x0 : ℤ → ℂ := fun j => if -n ≤ j then x j else 0 with hx0
  set x1 : ℤ → ℂ := fun j => if -n ≤ j then 0 else x j with hx1
  have hK : peetreK (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) ((2 : ℝ) ^ n) x ≤
      weightedSeqNorm rp 0 x0 + ENNReal.ofReal ((2 : ℝ) ^ n) * weightedSeqNorm rp 1 x1 := by
    refine sInf_le ⟨x0, x1, fun j => ?_, rfl⟩
    simp only [x0, x1]
    split_ifs <;> simp
  have h0 : weightedSeqNorm rp 0 x0 ≤ ∑' j, ENNReal.ofReal (‖x0 j‖ * (2 : ℝ) ^ ((j : ℝ) * 0)) := by
    rw [W_eq _ _ hrp0]; exact Ln_le_tsum hrp0 hrp1 _
  have h1 : weightedSeqNorm rp 1 x1 ≤ ∑' j, ENNReal.ofReal (‖x1 j‖ * (2 : ℝ) ^ ((j : ℝ) * 1)) := by
    rw [W_eq _ _ hrp0]; exact Ln_le_tsum hrp0 hrp1 _
  calc ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
        peetreK (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) ((2 : ℝ) ^ n) x
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
        (∑' j, ENNReal.ofReal (‖x0 j‖ * (2 : ℝ) ^ ((j : ℝ) * 0)) + ENNReal.ofReal ((2 : ℝ) ^ n) *
          ∑' j, ENNReal.ofReal (‖x1 j‖ * (2 : ℝ) ^ ((j : ℝ) * 1))) := by
        gcongr
        exact hK.trans (by gcongr)
    _ = ∑' j, (ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) *
          ENNReal.ofReal (‖x0 j‖ * (2 : ℝ) ^ ((j : ℝ) * 0)) +
          ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ) * θ)) * (ENNReal.ofReal ((2 : ℝ) ^ n) *
          ENNReal.ofReal (‖x1 j‖ * (2 : ℝ) ^ ((j : ℝ) * 1)))) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          mul_add]
    _ = ∑' j, ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ)) * kap θ (n + j) := by
        refine tsum_congr fun j => ?_
        simp only [x0, x1, kap]
        by_cases hj : -n ≤ j
        · rw [if_pos hj, if_pos hj, if_pos (by omega)]
          simp only [norm_zero, zero_mul, ENNReal.ofReal_zero, mul_zero, add_zero]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          apply key3
          push_cast; ring
        · rw [if_neg hj, if_neg hj, if_neg (by omega)]
          simp only [norm_zero, zero_mul, ENNReal.ofReal_zero, mul_zero, zero_add]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.rpow_intCast]
          apply key4
          push_cast; ring

theorem lowerK (rp : ℝ) (hrp0 : 0 ≤ rp) (j : ℤ) (x : ℤ → ℂ) :
    ENNReal.ofReal ‖x j‖ ≤
      peetreK (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) ((2 : ℝ) ^ (-j)) x := by
  refine le_sInf ?_
  rintro v ⟨x0, x1, hx, rfl⟩
  have a0 : ENNReal.ofReal ‖x0 j‖ ≤ weightedSeqNorm rp 0 x0 := by
    rw [W_eq _ _ hrp0]
    have := le_Ln rp hrp0 (fun j => ENNReal.ofReal (‖x0 j‖ * (2 : ℝ) ^ ((j : ℝ) * 0))) j
    simpa using this
  have a1 : ENNReal.ofReal ‖x1 j‖ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-j)) * weightedSeqNorm rp 1 x1 := by
    calc ENNReal.ofReal ‖x1 j‖ = ENNReal.ofReal ((2 : ℝ) ^ (-j)) *
          ENNReal.ofReal (‖x1 j‖ * (2 : ℝ) ^ ((j : ℝ) * 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← Real.rpow_intCast, mul_one, mul_left_comm, ← Real.rpow_add two_pos]
          push_cast
          simp
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-j)) * weightedSeqNorm rp 1 x1 := by
          gcongr
          rw [W_eq _ _ hrp0]
          exact le_Ln rp hrp0 _ j
  calc ENNReal.ofReal ‖x j‖ ≤ ENNReal.ofReal (‖x0 j‖ + ‖x1 j‖) :=
        ENNReal.ofReal_le_ofReal (by rw [hx j]; exact norm_add_le _ _)
    _ = ENNReal.ofReal ‖x0 j‖ + ENNReal.ofReal ‖x1 j‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := add_le_add a0 a1

theorem part2 (rp θ rq : ℝ) (hrp0 : 0 ≤ rp) (hrp1 : rp ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrq0 : 0 ≤ rq) (hrq1 : rq ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ → ℂ,
      weightedSeqNorm rq θ x ≤
        realInterpNorm (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) θ rq x ∧
      realInterpNorm (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) θ rq x ≤
        ENNReal.ofReal C * weightedSeqNorm rq θ x := by
  have hKt := kap_ne_top θ hθ0 hθ1
  have hK0 := kap_ne_zero θ
  refine ⟨(∑' m, kap θ m).toReal, ENNReal.toReal_pos hK0 hKt, fun x => ⟨?_, ?_⟩⟩
  · rw [W_eq _ _ hrq0, RI_eq]
    conv_rhs => rw [← Ln_comp_equiv rq (Equiv.neg ℤ)]
    refine Ln_mono rq hrq0 fun j => ?_
    simp only [Equiv.neg_apply]
    calc ENNReal.ofReal (‖x j‖ * (2 : ℝ) ^ ((j : ℝ) * θ)) =
          ENNReal.ofReal ((2 : ℝ) ^ (-((-j : ℤ) : ℝ) * θ)) * ENNReal.ofReal ‖x j‖ := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
          congr 3
          push_cast; ring
      _ ≤ _ := by
          gcongr
          exact lowerK rp hrp0 j x
  · rw [RI_eq, W_eq _ _ hrq0, ENNReal.ofReal_toReal hKt]
    exact (Ln_mono rq hrq0 fun n => upperK rp θ hrp0 hrp1 n x).trans
      (young rq hrq0 hrq1 _ _ hK0 hKt)

theorem cal_mono (N0 N1 N0' N1' : (ℤ → ℂ) → ℝ≥0∞) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h0 : ∀ y, N0 y ≤ c * N0' y) (h1 : ∀ y, N1 y ≤ c * N1' y) (α : ℝ) (x : ℤ → ℂ) :
    calderonNorm N0 N1 α x ≤ c * calderonNorm N0' N1' α x := by
  have key : calderonNorm N0 N1 α x / c ≤ calderonNorm N0' N1' α x := by
    refine le_sInf ?_
    rintro M ⟨f, hd, hb, hf0, hf1, hfx⟩
    refine ENNReal.div_le_of_le_mul (sInf_le ⟨f, hd, hb, fun t => ?_, fun t => ?_, hfx⟩)
    · calc N0 (f (Complex.I * t)) ≤ c * N0' (f (Complex.I * t)) := h0 _
        _ ≤ c * M := by gcongr; exact hf0 t
        _ = M * c := mul_comm _ _
    · calc N1 (f (1 + Complex.I * t)) ≤ c * N1' (f (1 + Complex.I * t)) := h1 _
        _ ≤ c * M := by gcongr; exact hf1 t
        _ = M * c := mul_comm _ _
  rw [ENNReal.div_le_iff hc0 hct] at key
  rwa [mul_comm]

noncomputable def CNmix (rp θ0 θ1 α r0 : ℝ) (x : ℤ → ℂ) : ℝ≥0∞ :=
  calderonNorm (realInterpNorm (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) θ0 r0)
    (calderonNorm (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) θ1) α x

noncomputable def RIp (rp θ r : ℝ) (x : ℤ → ℂ) : ℝ≥0∞ :=
  realInterpNorm (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) θ r x

theorem sandwich (rp θ0 θ1 α r0 : ℝ) (hrp0 : 0 ≤ rp) (hrp1 : rp ≤ 1) (hθ0 : 0 < θ0)
    (hθ0' : θ0 < 1) (hθ1 : 0 < θ1) (hθ1' : θ1 < 1) (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 ≤ r0)
    (hr0' : r0 ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℤ → ℂ,
      weightedSeqNorm ((1 - α) * r0 + α * rp) ((1 - α) * θ0 + α * θ1) x ≤ CNmix rp θ0 θ1 α r0 x ∧
      CNmix rp θ0 θ1 α r0 x ≤
        ENNReal.ofReal C * weightedSeqNorm ((1 - α) * r0 + α * rp) ((1 - α) * θ0 + α * θ1) x := by
  obtain ⟨C0, hC0, hC⟩ := part2 rp θ0 r0 hrp0 hrp1 hθ0 hθ0' hr0 hr0'
  have hN1 : calderonNorm (weightedSeqNorm rp 0) (weightedSeqNorm rp 1) θ1 =
      weightedSeqNorm rp θ1 := by
    funext y
    rw [part1 rp rp 0 1 θ1 hrp0 hrp1 hrp0 hrp1 hθ1 hθ1' y]
    have e1 : (1 - θ1) * rp + θ1 * rp = rp := by ring
    have e2 : (1 - θ1) * 0 + θ1 * 1 = θ1 := by ring
    rw [e1, e2]
  have hP := part1 r0 rp θ0 θ1 α hr0 hr0' hrp0 hrp1 hα0 hα1
  refine ⟨max C0 1, by positivity, fun x => ⟨?_, ?_⟩⟩
  · rw [← hP x]
    calc calderonNorm (weightedSeqNorm r0 θ0) (weightedSeqNorm rp θ1) α x
        ≤ 1 * CNmix rp θ0 θ1 α r0 x := by
          unfold CNmix
          refine cal_mono _ _ _ _ 1 one_ne_zero ENNReal.one_ne_top (fun y => ?_) (fun y => ?_) α x
          · rw [one_mul]; exact (hC y).1
          · rw [one_mul, hN1]
      _ = CNmix rp θ0 θ1 α r0 x := one_mul _
  · rw [← hP x]
    unfold CNmix
    refine cal_mono _ _ _ _ _ (by simp) ENNReal.ofReal_ne_top (fun y => ?_) (fun y => ?_) α x
    · refine (hC y).2.trans ?_
      gcongr
      exact le_max_left _ _
    · rw [hN1]
      calc weightedSeqNorm rp θ1 y = 1 * weightedSeqNorm rp θ1 y := (one_mul _).symm
        _ ≤ ENNReal.ofReal (max C0 1) * weightedSeqNorm rp θ1 y := by
          gcongr
          exact ENNReal.one_le_ofReal.2 (le_max_right _ _)

theorem W_mono_r (r r' s : ℝ) (hr : 0 ≤ r) (hrr : r ≤ r') (x : ℤ → ℂ) :
    weightedSeqNorm r s x ≤ weightedSeqNorm r' s x := by
  rw [W_eq _ _ hr, W_eq _ _ (hr.trans hrr)]
  exact Ln_mono_r hr hrr _

theorem part3 (rp θ0 θ1 α r0 : ℝ) (hrp0 : 0 ≤ rp) (hrp1 : rp ≤ 1) (hθ0 : 0 < θ0)
    (hθ0' : θ0 < 1) (hθ1 : 0 < θ1) (hθ1' : θ1 < 1) (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r0)
    (hr0' : r0 ≤ 1) :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
      ENNReal.ofReal c₁ * weightedSeqNorm ((1 - α) * r0 + α * rp) ((1 - α) * θ0 + α * θ1) x ≤
        CNmix rp θ0 θ1 α r0 x ∧
      CNmix rp θ0 θ1 α r0 x ≤
        ENNReal.ofReal c₂ * weightedSeqNorm ((1 - α) * r0 + α * rp) ((1 - α) * θ0 + α * θ1) x) ∧
    (∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ x : ℤ → ℂ,
      ENNReal.ofReal d₁ * RIp rp ((1 - α) * θ0 + α * θ1) ((1 - α) * r0) x ≤
        CNmix rp θ0 θ1 α r0 x ∧
      CNmix rp θ0 θ1 α r0 x ≤
        ENNReal.ofReal d₂ * RIp rp ((1 - α) * θ0 + α * θ1) ((1 - α) * r0 + α) x) := by
  obtain ⟨C, hC, hS⟩ := sandwich rp θ0 θ1 α r0 hrp0 hrp1 hθ0 hθ0' hθ1 hθ1' hα0 hα1 hr0.le hr0'
  have hθa0 : 0 < (1 - α) * θ0 + α * θ1 := by
    have := mul_pos hα0 hθ1
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - α by linarith) hθ0.le
    linarith
  have hθa1 : (1 - α) * θ0 + α * θ1 < 1 := by
    have := mul_lt_mul_of_pos_left hθ0' (show (0 : ℝ) < 1 - α by linarith)
    have := mul_lt_mul_of_pos_left hθ1' hα0
    linarith
  have hhi0 : 0 ≤ (1 - α) * r0 := mul_nonneg (by linarith) hr0.le
  have hhi1 : (1 - α) * r0 ≤ 1 := by nlinarith
  have hlo1 : (1 - α) * r0 + α ≤ 1 := by nlinarith
  have hhia : (1 - α) * r0 ≤ (1 - α) * r0 + α * rp := by nlinarith
  have hal : (1 - α) * r0 + α * rp ≤ (1 - α) * r0 + α := by nlinarith
  refine ⟨⟨1, C, one_pos, hC, fun x => ⟨?_, (hS x).2⟩⟩, ?_⟩
  · rw [ENNReal.ofReal_one, one_mul]; exact (hS x).1
  obtain ⟨Chi, hChi, hhi⟩ := part2 rp ((1 - α) * θ0 + α * θ1) ((1 - α) * r0) hrp0 hrp1 hθa0 hθa1
    hhi0 hhi1
  obtain ⟨Clo, hClo, hlo⟩ := part2 rp ((1 - α) * θ0 + α * θ1) ((1 - α) * r0 + α) hrp0 hrp1 hθa0
    hθa1 (by linarith) hlo1
  refine ⟨Chi⁻¹, C, inv_pos.2 hChi, hC, fun x => ⟨?_, ?_⟩⟩
  · calc ENNReal.ofReal Chi⁻¹ * RIp rp ((1 - α) * θ0 + α * θ1) ((1 - α) * r0) x
        ≤ ENNReal.ofReal Chi⁻¹ * (ENNReal.ofReal Chi *
            weightedSeqNorm ((1 - α) * r0) ((1 - α) * θ0 + α * θ1) x) := by
          gcongr; exact (hhi x).2
      _ = weightedSeqNorm ((1 - α) * r0) ((1 - α) * θ0 + α * θ1) x := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hChi).le, inv_mul_cancel₀ hChi.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ weightedSeqNorm ((1 - α) * r0 + α * rp) ((1 - α) * θ0 + α * θ1) x :=
          W_mono_r _ _ _ hhi0 hhia x
      _ ≤ CNmix rp θ0 θ1 α r0 x := (hS x).1
  · calc CNmix rp θ0 θ1 α r0 x
        ≤ ENNReal.ofReal C * weightedSeqNorm ((1 - α) * r0 + α * rp) ((1 - α) * θ0 + α * θ1) x :=
          (hS x).2
      _ ≤ ENNReal.ofReal C * weightedSeqNorm ((1 - α) * r0 + α) ((1 - α) * θ0 + α * θ1) x := by
          gcongr
          exact W_mono_r _ _ _ (by nlinarith) hal x
      _ ≤ ENNReal.ofReal C * RIp rp ((1 - α) * θ0 + α * θ1) ((1 - α) * r0 + α) x := by
          gcongr
          exact (hlo x).1

noncomputable def xN (θ : ℝ) (N : ℕ) : ℤ → ℂ := fun j =>
  if 1 ≤ j ∧ j ≤ (N : ℤ) then (((2 : ℝ) ^ (-(j : ℝ) * θ) : ℝ) : ℂ) else 0

theorem W_xN (r θ : ℝ) (hr0 : 0 ≤ r) (N : ℕ) (hN : 1 ≤ N) :
    weightedSeqNorm r θ (xN θ N) = (N : ℝ≥0∞) ^ r := by
  rw [W_eq _ _ hr0]
  have hu : (fun j : ℤ => ENNReal.ofReal (‖xN θ N j‖ * (2 : ℝ) ^ ((j : ℝ) * θ))) =
      fun j => if 1 ≤ j ∧ j ≤ (N : ℤ) then (1 : ℝ≥0∞) else 0 := by
    funext j
    simp only [xN]
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_add two_pos]
      have : -(j : ℝ) * θ + (j : ℝ) * θ = 0 := by ring
      rw [this, Real.rpow_zero, ENNReal.ofReal_one]
    · simp
  rw [hu]
  have hmem : ∀ j : ℤ, j ∉ Finset.Icc (1 : ℤ) N → ¬ (1 ≤ j ∧ j ≤ (N : ℤ)) := by
    intro j hj h
    exact hj (Finset.mem_Icc.2 h)
  have hcard : ∑ j ∈ Finset.Icc (1 : ℤ) N, (if 1 ≤ j ∧ j ≤ (N : ℤ) then (1 : ℝ≥0∞) else 0) =
      (N : ℝ≥0∞) := by
    rw [Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_Icc.1 hj)), Finset.sum_const,
      Int.card_Icc, nsmul_eq_mul, mul_one]
    simp
  rcases eq_or_lt_of_le hr0 with h | h
  · subst h
    simp only [Ln, if_pos rfl, ENNReal.rpow_zero]
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le (1 : ℤ) ?_)
    · split_ifs <;> simp
    · rw [if_pos ⟨le_refl _, by exact_mod_cast hN⟩]
  · simp only [Ln, if_neg h.ne']
    congr 1
    have : ∀ j : ℤ, (if 1 ≤ j ∧ j ≤ (N : ℤ) then (1 : ℝ≥0∞) else 0) ^ (1 / r) =
        if 1 ≤ j ∧ j ≤ (N : ℤ) then (1 : ℝ≥0∞) else 0 := by
      intro j
      split_ifs
      · exact ENNReal.one_rpow _
      · exact ENNReal.zero_rpow_of_pos (by positivity)
    rw [tsum_congr this, tsum_eq_sum (s := Finset.Icc (1 : ℤ) N) (fun j hj => if_neg (hmem j hj)),
      hcard]

theorem exps_le (a b r r' : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ∀ N : ℕ, 1 ≤ N → ENNReal.ofReal a * (N : ℝ≥0∞) ^ r ≤ ENNReal.ofReal b * (N : ℝ≥0∞) ^ r') :
    r ≤ r' := by
  by_contra hlt
  have hlt : r' < r := lt_of_not_ge hlt
  have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (r - r')) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.2 hlt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hgt, hge⟩ := ((ht.eventually_gt_atTop (b / a)).and (Filter.eventually_ge_atTop 1)).exists
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hge
    linarith
  have hh := h N hge
  rw [show ((N : ℝ≥0∞)) = ENNReal.ofReal (N : ℝ) from (ENNReal.ofReal_natCast N).symm,
    ENNReal.ofReal_rpow_of_pos hNpos, ENNReal.ofReal_rpow_of_pos hNpos,
    ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul hb.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  have e : (N : ℝ) ^ r = (N : ℝ) ^ (r - r') * (N : ℝ) ^ r' := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have h1 : b < a * (N : ℝ) ^ (r - r') := by
    rw [div_lt_iff₀ ha] at hgt; linarith
  have hpos' : 0 < (N : ℝ) ^ r' := Real.rpow_pos_of_pos hNpos _
  have h2 : b * (N : ℝ) ^ r' < a * (N : ℝ) ^ r := by
    rw [e, ← mul_assoc]
    exact mul_lt_mul_of_pos_right h1 hpos'
  linarith

theorem forces (rp θ0 θ1 α r0 r : ℝ) (hrp0 : 0 ≤ rp) (hrp1 : rp ≤ 1) (hθ0 : 0 < θ0)
    (hθ0' : θ0 < 1) (hθ1 : 0 < θ1) (hθ1' : θ1 < 1) (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 ≤ r0)
    (hr0' : r0 ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (h : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
      ENNReal.ofReal c₁ * RIp rp ((1 - α) * θ0 + α * θ1) r x ≤ CNmix rp θ0 θ1 α r0 x ∧
      CNmix rp θ0 θ1 α r0 x ≤ ENNReal.ofReal c₂ * RIp rp ((1 - α) * θ0 + α * θ1) r x) :
    r = (1 - α) * r0 + α * rp := by
  obtain ⟨c1, c2, hc1, hc2, hh⟩ := h
  obtain ⟨C, hC, hS⟩ := sandwich rp θ0 θ1 α r0 hrp0 hrp1 hθ0 hθ0' hθ1 hθ1' hα0 hα1 hr0 hr0'
  have hθa0 : 0 < (1 - α) * θ0 + α * θ1 := by
    have := mul_pos hα0 hθ1
    have := mul_nonneg (show (0 : ℝ) ≤ 1 - α by linarith) hθ0.le
    linarith
  have hθa1 : (1 - α) * θ0 + α * θ1 < 1 := by
    have := mul_lt_mul_of_pos_left hθ0' (show (0 : ℝ) < 1 - α by linarith)
    have := mul_lt_mul_of_pos_left hθ1' hα0
    linarith
  obtain ⟨Cr, hCr, hR⟩ := part2 rp ((1 - α) * θ0 + α * θ1) r hrp0 hrp1 hθa0 hθa1 hr hr'
  have hra0 : 0 ≤ (1 - α) * r0 + α * rp :=
    add_nonneg (mul_nonneg (by linarith) hr0) (mul_nonneg hα0.le hrp0)
  apply le_antisymm
  · apply exps_le c1 C r ((1 - α) * r0 + α * rp) hc1 hC
    intro N hN
    rw [← W_xN r ((1 - α) * θ0 + α * θ1) hr N hN,
      ← W_xN ((1 - α) * r0 + α * rp) ((1 - α) * θ0 + α * θ1) hra0 N hN]
    calc ENNReal.ofReal c1 * weightedSeqNorm r ((1 - α) * θ0 + α * θ1) (xN ((1 - α) * θ0 + α * θ1) N)
        ≤ ENNReal.ofReal c1 * RIp rp ((1 - α) * θ0 + α * θ1) r (xN ((1 - α) * θ0 + α * θ1) N) := by
          gcongr; exact (hR _).1
      _ ≤ CNmix rp θ0 θ1 α r0 (xN ((1 - α) * θ0 + α * θ1) N) := (hh _).1
      _ ≤ _ := (hS _).2
  · apply exps_le 1 (c2 * Cr) ((1 - α) * r0 + α * rp) r one_pos (mul_pos hc2 hCr)
    intro N hN
    rw [← W_xN r ((1 - α) * θ0 + α * θ1) hr N hN,
      ← W_xN ((1 - α) * r0 + α * rp) ((1 - α) * θ0 + α * θ1) hra0 N hN, ENNReal.ofReal_one,
      one_mul]
    calc weightedSeqNorm ((1 - α) * r0 + α * rp) ((1 - α) * θ0 + α * θ1)
          (xN ((1 - α) * θ0 + α * θ1) N)
        ≤ CNmix rp θ0 θ1 α r0 (xN ((1 - α) * θ0 + α * θ1) N) := (hS _).1
      _ ≤ ENNReal.ofReal c2 * RIp rp ((1 - α) * θ0 + α * θ1) r (xN ((1 - α) * θ0 + α * θ1) N) :=
          (hh _).2
      _ ≤ ENNReal.ofReal c2 * (ENNReal.ofReal Cr *
            weightedSeqNorm r ((1 - α) * θ0 + α * θ1) (xN ((1 - α) * θ0 + α * θ1) N)) := by
          gcongr; exact (hR _).2
      _ = _ := by rw [ENNReal.ofReal_mul hc2.le, mul_assoc]

theorem part4 (θ0 θ1 α r0 : ℝ) (hθ0 : 0 < θ0) (hθ0' : θ0 < 1) (hθ1 : 0 < θ1) (hθ1' : θ1 < 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hr0 : 0 < r0) (hr0' : r0 ≤ 1) :
    (∀ rp : ℝ, 0 ≤ rp → rp ≤ 1 → rp ≠ r0 →
      ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
        ENNReal.ofReal c₁ * RIp rp ((1 - α) * θ0 + α * θ1) r0 x ≤ CNmix rp θ0 θ1 α r0 x ∧
        CNmix rp θ0 θ1 α r0 x ≤ ENNReal.ofReal c₂ * RIp rp ((1 - α) * θ0 + α * θ1) r0 x) ∧
    ¬ ∃ rs : ℝ, 0 ≤ rs ∧ rs ≤ 1 ∧ ∀ rp : ℝ, 0 ≤ rp → rp ≤ 1 →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℤ → ℂ,
        ENNReal.ofReal c₁ * RIp rp ((1 - α) * θ0 + α * θ1) rs x ≤ CNmix rp θ0 θ1 α r0 x ∧
        CNmix rp θ0 θ1 α r0 x ≤ ENNReal.ofReal c₂ * RIp rp ((1 - α) * θ0 + α * θ1) rs x := by
  refine ⟨fun rp hrp0 hrp1 hne h => hne ?_, ?_⟩
  · have := forces rp θ0 θ1 α r0 r0 hrp0 hrp1 hθ0 hθ0' hθ1 hθ1' hα0 hα1 hr0.le hr0' hr0.le hr0' h
    have h2 : α * (rp - r0) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  · rintro ⟨rs, hrs0, hrs1, hall⟩
    have e0 := forces 0 θ0 θ1 α r0 rs le_rfl zero_le_one hθ0 hθ0' hθ1 hθ1' hα0 hα1 hr0.le hr0'
      hrs0 hrs1 (hall 0 le_rfl zero_le_one)
    have e1 := forces 1 θ0 θ1 α r0 rs zero_le_one le_rfl hθ0 hθ0' hθ1 hθ1' hα0 hα1 hr0.le hr0'
      hrs0 hrs1 (hall 1 zero_le_one le_rfl)
    linarith

theorem aux : type_of% @OMA.S_mo_509459.main :=
  ⟨fun r0 r1 s0 s1 α h1 h2 h3 h4 h5 h6 x => part1 r0 r1 s0 s1 α h1 h2 h3 h4 h5 h6 x,
    fun rp θ rq h1 h2 h3 h4 h5 h6 => part2 rp θ rq h1 h2 h3 h4 h5 h6,
    fun rp θ0 θ1 α r0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      part3 rp θ0 θ1 α r0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
    fun θ0 θ1 α r0 h1 h2 h3 h4 h5 h6 h7 h8 => part4 θ0 θ1 α r0 h1 h2 h3 h4 h5 h6 h7 h8⟩
end OMA.W3019
theorem OMA.solution : type_of% @OMA.S_mo_509459.main := OMA.W3019.aux
