import OMAStatements.S_mo_421001
import Mathlib

namespace W200B
open MeasureTheory Filter Topology OMA.S_mo_421001

lemma hasDerivA (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) : HasDerivAt (A a) (a t) t :=
  (ha.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma contA (a : ℝ → ℝ) (ha : Continuous a) : Continuous (A a) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivA a ha t).continuousAt

lemma contG (C : ℝ) (a : ℝ → ℝ) (ha : Continuous a) :
    Continuous (fun s => Real.exp (C * A a s)) := by
  have := contA a ha
  fun_prop

lemma hasDerivF (C T : ℝ) (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) :
    HasDerivAt (F C T a) (-Real.exp (C * A a t)) t := by
  have h : F C T a = fun t => -∫ s in T..t, Real.exp (C * A a s) := by
    funext t; unfold F; rw [intervalIntegral.integral_symm]
  rw [h]
  exact ((contG C a ha).integral_hasStrictDerivAt T t).hasDerivAt.neg

lemma Fpos (C T : ℝ) (a : ℝ → ℝ) (ha : Continuous a) (t : ℝ) (ht : t < T) : 0 < F C T a t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((contG C a ha).intervalIntegrable _ _) (fun _ _ => Real.exp_pos _) ht

lemma FT (C T : ℝ) (a : ℝ → ℝ) : F C T a T = 0 := by
  simp [F]

end W200B

open W200B Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_421001.main := by
  intro C T a hC ha
  constructor
  · intro t ht
    have hg : HasDerivAt (fun s => Real.exp (C * OMA.S_mo_421001.A a s))
        (Real.exp (C * OMA.S_mo_421001.A a t) * (C * a t)) t :=
      ((hasDerivA a ha t).const_mul C).exp
    have hF := (hasDerivF C T a ha t).const_mul C
    have hFp := Fpos C T a ha t ht
    have hne : C * OMA.S_mo_421001.F C T a t ≠ 0 := by positivity
    have hd := hg.div hF hne
    have hX : OMA.S_mo_421001.X C T a = (fun s => Real.exp (C * OMA.S_mo_421001.A a s)) /
        (fun y => C * OMA.S_mo_421001.F C T a y) := rfl
    rw [hX]
    refine hd.congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  · have hcF : Continuous (fun t => C * OMA.S_mo_421001.F C T a t) :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivF C T a ha t).continuousAt)
    have h1 : Tendsto (fun t => C * OMA.S_mo_421001.F C T a t) (𝓝[<] T) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := (hcF.tendsto T).mono_left (nhdsWithin_le_nhds (s := Set.Iio T))
        simpa [FT] using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_pos hC (Fpos C T a ha t ht)
    have h2 := h1.inv_tendsto_nhdsGT_zero
    have h3 : Tendsto (fun t => Real.exp (C * OMA.S_mo_421001.A a t)) (𝓝[<] T)
        (𝓝 (Real.exp (C * OMA.S_mo_421001.A a T))) :=
      ((contG C a ha).tendsto T).mono_left nhdsWithin_le_nhds
    have h4 := h3.pos_mul_atTop (Real.exp_pos _) h2
    refine h4.congr fun t => ?_
    simp [OMA.S_mo_421001.X, div_eq_mul_inv]
