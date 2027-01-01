import OMAStatements.S_arxiv_2010_00648_c2
import Mathlib

namespace P2010
open OMA.S_arxiv_2010_00648_c2
open scoped ContDiff

lemma pd {j : Fin 3} {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {d : ℝ}
    (h : HasDerivAt (fun h : ℝ => f (Function.update x j h)) d (x j)) : partialDeriv j f x = d := h.deriv

lemma hd {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (y : ℝ) : HasDerivAt f (deriv f y) y :=
  (hf.differentiable (by simp) y).hasDerivAt

lemma shear_y {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) (x : Fin 3 → ℝ) :
    partialDeriv 1 (fun y => shear f g t y 2) x =
      deriv g (x 0 - t * f (x 1)) * (-(t * deriv f (x 1))) := by
  apply pd
  have h1 : HasDerivAt (fun h => x 0 - t * f h) (-(t * deriv f (x 1))) (x 1) :=
    ((hd hf (x 1)).const_mul t).const_sub (x 0)
  have h2 := (hd hg (x 0 - t * f (x 1))).comp (x 1) h1
  simpa [shear, Function.comp_def] using h2

lemma shear_sol {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    SolvesEuler Set.univ (shear f g) (fun _ _ => 0) := by
  refine ⟨ContDiff.contDiffOn ?_, contDiffOn_const, fun t _ x => ?_⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => f (q.2 1)
      fun_prop
    · change ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => (0 : ℝ)
      fun_prop
    · change ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) => g (q.2 0 - q.1 * f (q.2 1))
      fun_prop
  · have z : ∀ i : Fin 3, partialDeriv i (fun _ => (0 : ℝ)) x = 0 := fun i => by simp [partialDeriv]
    have a0 : partialDeriv 0 (fun y => shear f g t y 0) x = 0 := by simp [partialDeriv, shear]
    have b : ∀ j, partialDeriv j (fun y => shear f g t y 1) x = 0 := fun j => by simp [partialDeriv, shear]
    have c2 : partialDeriv 2 (fun y => shear f g t y 2) x = 0 := by simp [partialDeriv, shear]
    have c0 : partialDeriv 0 (fun y => shear f g t y 2) x = deriv g (x 0 - t * f (x 1)) := by
      apply pd
      have h2 := (hd hg (x 0 - t * f (x 1))).comp (x 0) ((hasDerivAt_id (x 0)).sub_const (t * f (x 1)))
      simpa [shear, Function.comp_def] using h2
    have ct : deriv (fun s => shear f g s x 2) t = deriv g (x 0 - t * f (x 1)) * (-f (x 1)) := by
      have h1 : HasDerivAt (fun s => x 0 - s * f (x 1)) (-f (x 1)) t := by
        simpa using ((hasDerivAt_id t).mul_const (f (x 1))).const_sub (x 0)
      have h2 := (hd hg (x 0 - t * f (x 1))).comp t h1
      exact h2.deriv
    have v0 : shear f g t x 0 = f (x 1) := rfl
    have v1 : shear f g t x 1 = 0 := rfl
    have v2 : shear f g t x 2 = g (x 0 - t * f (x 1)) := rfl
    constructor
    · intro i
      rw [z, Fin.sum_univ_three, v0, v1]
      fin_cases i
      · have t0 : deriv (fun s => shear f g s x 0) t = 0 := by simp [shear]
        have a2 : partialDeriv 2 (fun y => shear f g t y 0) x = 0 := by simp [partialDeriv, shear]
        change deriv (fun s => shear f g s x 0) t + _ + 0 = 0
        simp only [Fin.zero_eta]
        rw [t0, a0, a2]; ring
      · have t0 : deriv (fun s => shear f g s x 1) t = 0 := by simp [shear]
        change deriv (fun s => shear f g s x 1) t + _ + 0 = 0
        simp only [Fin.mk_one]
        rw [t0, b, b, b]; ring
      · change deriv (fun s => shear f g s x 2) t + (_ * partialDeriv 0 (fun y => shear f g t y 2) x + _ +
          _ * partialDeriv 2 (fun y => shear f g t y 2) x) + 0 = 0
        rw [ct, c0, c2]; ring
    · rw [Fin.sum_univ_three, a0, b, c2]; ring

lemma nonconst {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h : ∃ a b, f a ≠ f b) : ∃ y, deriv f y ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, b, hab⟩ := h
  exact hab (is_const_of_deriv_eq_zero (hf.differentiable (by simp)) hc a b)

lemma lin_sol (I : Set ℝ) (hI : IsOpen I) (a a' : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a I)
    (ha' : ContDiffOn ℝ ∞ a' I) (hd : ∀ t ∈ I, HasDerivAt a (a' t) t) :
    SolvesEuler I (fun t x => ![a t * x 0, a t * x 1, -2 * a t * x 2])
      (fun t x => -((a' t + a t ^ 2) * (x 0 ^ 2 + x 1 ^ 2) / 2 + (-2 * a' t + 4 * a t ^ 2) * x 2 ^ 2 / 2)) := by
  have hA : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => a q.1) (I ×ˢ Set.univ) :=
    ha.comp contDiff_fst.contDiffOn fun q hq => hq.1
  have hA' : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => a' q.1) (I ×ˢ Set.univ) :=
    ha'.comp contDiff_fst.contDiffOn fun q hq => hq.1
  have hx : ∀ i : Fin 3, ContDiffOn ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => q.2 i) (I ×ˢ Set.univ) := fun i =>
    ContDiff.contDiffOn (by fun_prop)
  have hk : ∀ r : ℝ, ContDiffOn ℝ ∞ (fun _ : ℝ × (Fin 3 → ℝ) => r) (I ×ˢ Set.univ) := fun r => contDiffOn_const
  refine ⟨?_, ?_, fun t ht x => ?_⟩
  · rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact hA.mul (hx 0)
    · exact hA.mul (hx 1)
    · exact ((hk (-2)).mul hA).mul (hx 2)
  · exact ((((hA'.add (hA.pow 2)).mul (((hx 0).pow 2).add ((hx 1).pow 2))).div_const 2).add
      ((((hk (-2)).mul hA').add ((hk 4).mul (hA.pow 2))).mul ((hx 2).pow 2) |>.div_const 2)).neg
  · have lin : ∀ r y : ℝ, HasDerivAt (fun h : ℝ => r * h) r y := fun r y => by
      simpa using (hasDerivAt_id y).const_mul r
    have sq : ∀ r s y : ℝ, HasDerivAt (fun h : ℝ => -(r * h ^ 2 / 2 + s)) (-(r * y)) y := fun r s y => by
      have := ((((hasDerivAt_pow 2 y).const_mul r).div_const 2).add_const s).fun_neg
      refine this.congr_deriv ?_
      push_cast; ring
    have tm : ∀ r : ℝ, HasDerivAt (fun s => a s * r) (a' t * r) t := fun r => (hd t ht).mul_const r
    have d00 : partialDeriv 0 (fun y : Fin 3 → ℝ => a t * y 0) x = a t := pd (by simpa using lin (a t) (x 0))
    have d11 : partialDeriv 1 (fun y : Fin 3 → ℝ => a t * y 1) x = a t := pd (by simpa using lin (a t) (x 1))
    have d22 : partialDeriv 2 (fun y : Fin 3 → ℝ => -2 * a t * y 2) x = -2 * a t :=
      pd (by simpa using lin (-2 * a t) (x 2))
    have d01 : partialDeriv 1 (fun y : Fin 3 → ℝ => a t * y 0) x = 0 := by simp [partialDeriv]
    have d02 : partialDeriv 2 (fun y : Fin 3 → ℝ => a t * y 0) x = 0 := by simp [partialDeriv]
    have d10 : partialDeriv 0 (fun y : Fin 3 → ℝ => a t * y 1) x = 0 := by simp [partialDeriv]
    have d12 : partialDeriv 2 (fun y : Fin 3 → ℝ => a t * y 1) x = 0 := by simp [partialDeriv]
    have d20 : partialDeriv 0 (fun y : Fin 3 → ℝ => -2 * a t * y 2) x = 0 := by simp [partialDeriv]
    have d21 : partialDeriv 1 (fun y : Fin 3 → ℝ => -2 * a t * y 2) x = 0 := by simp [partialDeriv]
    constructor
    · intro i
      rw [Fin.sum_univ_three]
      fin_cases i
      · have e : partialDeriv 0 (fun x : Fin 3 → ℝ => -((a' t + a t ^ 2) * (x 0 ^ 2 + x 1 ^ 2) / 2 +
            (-2 * a' t + 4 * a t ^ 2) * x 2 ^ 2 / 2)) x = -((a' t + a t ^ 2) * x 0) := by
          apply pd
          refine (sq (a' t + a t ^ 2) ((a' t + a t ^ 2) * x 1 ^ 2 / 2 +
            (-2 * a' t + 4 * a t ^ 2) * x 2 ^ 2 / 2) (x 0)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun h => ?_)
          simp; ring
        have e2 := (tm (x 0)).deriv
        change deriv (fun s => a s * x 0) t + (a t * x 0 * partialDeriv 0 (fun y : Fin 3 → ℝ => a t * y 0) x +
          a t * x 1 * partialDeriv 1 (fun y : Fin 3 → ℝ => a t * y 0) x +
          -2 * a t * x 2 * partialDeriv 2 (fun y : Fin 3 → ℝ => a t * y 0) x) + partialDeriv 0 _ x = 0
        rw [e, e2, d00, d01, d02]; ring
      · have e : partialDeriv 1 (fun x : Fin 3 → ℝ => -((a' t + a t ^ 2) * (x 0 ^ 2 + x 1 ^ 2) / 2 +
            (-2 * a' t + 4 * a t ^ 2) * x 2 ^ 2 / 2)) x = -((a' t + a t ^ 2) * x 1) := by
          apply pd
          refine (sq (a' t + a t ^ 2) ((a' t + a t ^ 2) * x 0 ^ 2 / 2 +
            (-2 * a' t + 4 * a t ^ 2) * x 2 ^ 2 / 2) (x 1)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun h => ?_)
          simp; ring
        have e2 := (tm (x 1)).deriv
        change deriv (fun s => a s * x 1) t + (a t * x 0 * partialDeriv 0 (fun y : Fin 3 → ℝ => a t * y 1) x +
          a t * x 1 * partialDeriv 1 (fun y : Fin 3 → ℝ => a t * y 1) x +
          -2 * a t * x 2 * partialDeriv 2 (fun y : Fin 3 → ℝ => a t * y 1) x) + partialDeriv 1 _ x = 0
        rw [e, e2, d10, d11, d12]; ring
      · have e : partialDeriv 2 (fun x : Fin 3 → ℝ => -((a' t + a t ^ 2) * (x 0 ^ 2 + x 1 ^ 2) / 2 +
            (-2 * a' t + 4 * a t ^ 2) * x 2 ^ 2 / 2)) x = -((-2 * a' t + 4 * a t ^ 2) * x 2) := by
          apply pd
          refine (sq (-2 * a' t + 4 * a t ^ 2) ((a' t + a t ^ 2) * (x 0 ^ 2 + x 1 ^ 2) / 2)
            (x 2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun h => ?_)
          simp; ring
        have e2 : deriv (fun s => -2 * a s * x 2) t = -2 * a' t * x 2 :=
          (((hd t ht).const_mul (-2)).mul_const (x 2)).deriv
        change deriv (fun s => -2 * a s * x 2) t +
          (a t * x 0 * partialDeriv 0 (fun y : Fin 3 → ℝ => -2 * a t * y 2) x +
          a t * x 1 * partialDeriv 1 (fun y : Fin 3 → ℝ => -2 * a t * y 2) x +
          -2 * a t * x 2 * partialDeriv 2 (fun y : Fin 3 → ℝ => -2 * a t * y 2) x) + partialDeriv 2 _ x = 0
        rw [e, e2, d20, d21, d22]; ring
    · rw [Fin.sum_univ_three]
      change partialDeriv 0 (fun y : Fin 3 → ℝ => a t * y 0) x + partialDeriv 1 (fun y : Fin 3 → ℝ => a t * y 1) x +
        partialDeriv 2 (fun y : Fin 3 → ℝ => -2 * a t * y 2) x = 0
      rw [d00, d11, d22]; ring

end P2010

open OMA.S_arxiv_2010_00648_c2 P2010
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_00648_c2.main := by
  refine ⟨fun f g hf hg => ⟨shear_sol hf hg, ?_, ?_⟩, ⟨_, _, lin_sol (Set.Iio 1) isOpen_Iio
    (fun t => (1 - t)⁻¹) (fun t => ((1 - t) ^ 2)⁻¹) ?_ ?_ ?_, ?_, ?_⟩,
    ⟨_, _, lin_sol Set.univ isOpen_univ (fun _ => 1) (fun _ => 0) contDiffOn_const contDiffOn_const
      (fun t _ => hasDerivAt_const t 1), ?_⟩⟩
  · intro pf pg t x j
    have pg' : ∀ r s : ℝ, g (r + 1 - s) = g (r - s) := fun r s => by
      rw [show r + 1 - s = r - s + 1 by ring]; exact pg _
    have pf' : ∀ r : ℝ, f (r + 1) = f r := pf
    fin_cases j <;> simp [shear, pf', pg']
  · intro h1 h2
    obtain ⟨y, hy⟩ := nonconst hf h1
    obtain ⟨r, hr⟩ := nonconst hg h2
    refine ⟨|deriv g r| * |deriv f y|, mul_pos (abs_pos.2 hr) (abs_pos.2 hy), fun t ht => ?_⟩
    refine ⟨![r + t * f y, y, 0], ?_⟩
    rw [shear_y hf hg]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_right]
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg ht]
    exact le_of_eq (by ring)
  · exact (contDiffOn_const.sub contDiffOn_id).inv fun t ht => (sub_pos.2 (Set.mem_Iio.1 ht)).ne'
  · exact ((contDiffOn_const.sub contDiffOn_id).pow 2).inv fun t ht => (pow_pos (sub_pos.2 (Set.mem_Iio.1 ht)) 2).ne'
  · intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := (hasDerivAt_id t).const_sub 1
    refine (h1.fun_inv (sub_pos.2 (Set.mem_Iio.1 ht)).ne').congr_deriv ?_
    rw [neg_neg, one_div]
  · funext x i; fin_cases i <;> simp [stagnation]
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    have h0 : Filter.Tendsto (fun t : ℝ => 1 - t) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Filter.Tendsto (fun t : ℝ => 1 - t) (nhds 1) (nhds (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (Set.mem_Iio.1 ht)
    have h1 := (tendsto_inv_nhdsGT_zero.comp h0).atTop_mul_const (abs_pos.2 hi)
    refine Filter.tendsto_atTop_mono' _ ?_ h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < (1 - t)⁻¹ := inv_pos.2 (sub_pos.2 (Set.mem_Iio.1 ht))
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rw [Real.norm_eq_abs]
    fin_cases i
    · simp [abs_mul, abs_of_pos hp]
    · simp [abs_mul, abs_of_pos hp]
    · simp [abs_mul, abs_of_pos hp]
      have : 0 ≤ (1 - t)⁻¹ * |x 2| := by positivity
      linarith
  · funext x i; fin_cases i <;> simp [stagnation]
