import OMAStatements.S_mo_359913
import Mathlib

namespace OMA_H_S

open OMA.S_mo_359913

lemma nsq (w : ℂ) : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

lemma quad (A B C : ℝ) :
    deriv (deriv (fun t : ℝ => A + B * t + C * t ^ 2)) 0 = 2 * C := by
  have h : deriv (fun t : ℝ => A + B * t + C * t ^ 2) = fun t => B + C * (2 * t) := by
    funext t
    have := (((hasDerivAt_id t).const_mul B).const_add A).add ((hasDerivAt_pow 2 t).const_mul C)
    have h2 : HasDerivAt (fun t : ℝ => A + B * t + C * t ^ 2) (B + C * (2 * t)) t :=
      this.congr_deriv (by simp)
    exact h2.deriv
  rw [h]
  have := (((hasDerivAt_id (0:ℝ)).const_mul 2).const_mul C).const_add B
  simp only [id, mul_one] at this
  rw [this.deriv]; ring

lemma expand {n : ℕ} (x v : HKSpace n) (t : ℝ) :
    -hklrMoment (x + t • v) = (1/2 * ∑ k, ‖x.2 k‖ ^ 2) +
      (∑ k, ((x.2 k).re * (v.2 k).re + (x.2 k).im * (v.2 k).im)) * t +
      (1/2 * ∑ k, ‖v.2 k‖ ^ 2) * t ^ 2 := by
  unfold hklrMoment
  rw [neg_mul, neg_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, nsq,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma sdd {n : ℕ} (x v : HKSpace n) :
    secondDirDeriv (fun y => -hklrMoment y) x v = ∑ k, ‖v.2 k‖ ^ 2 := by
  unfold secondDirDeriv
  simp only [expand]
  rw [quad]; ring

lemma line (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z d : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + (s:ℂ) * d)) (deriv f (z + (t:ℂ) * d) * d) t := by
  have h1 : HasDerivAt (fun w : ℂ => z + w * d) d (t:ℂ) := by
    simpa using ((hasDerivAt_id (t:ℂ)).mul_const d).const_add z
  exact ((hf _).hasDerivAt.comp (t:ℂ) h1).comp_ofReal

lemma reD {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => (g s).re) g'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

lemma imD {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' t) :
    HasDerivAt (fun s => (g s).im) g'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

lemma second (N : ℕ) (f : Fin N → ℂ → ℂ) (hf : ∀ k, Differentiable ℂ (f k)) (z d : ℂ) :
    deriv (deriv (fun t : ℝ => ∑ k, ‖f k (z + (t:ℂ) * d)‖ ^ 2)) 0 =
      ∑ k, 2 * (‖deriv (f k) z * d‖ ^ 2 +
        ((f k z).re * (deriv (deriv (f k)) z * d * d).re +
         (f k z).im * (deriv (deriv (f k)) z * d * d).im)) := by
  have hf' : ∀ k, Differentiable ℂ (deriv (f k)) := fun k w =>
    ((hf k).analyticAt w).deriv.differentiableAt
  have h1 : deriv (fun t : ℝ => ∑ k, ‖f k (z + (t:ℂ) * d)‖ ^ 2) = fun t : ℝ =>
      ∑ k, 2 * ((f k (z + (t:ℂ) * d)).re * (deriv (f k) (z + (t:ℂ) * d) * d).re +
        (f k (z + (t:ℂ) * d)).im * (deriv (f k) (z + (t:ℂ) * d) * d).im) := by
    funext t
    simp only [nsq]
    refine HasDerivAt.deriv (HasDerivAt.fun_sum (fun k _ => ?_))
    have a := line (f k) (hf k) z d t
    refine (((reD a).mul (reD a)).add ((imD a).mul (imD a))).congr_deriv ?_
    ring
  rw [h1]
  refine HasDerivAt.deriv (HasDerivAt.fun_sum (fun k _ => ?_))
  have a := line (f k) (hf k) z d 0
  have b := (line (deriv (f k)) (hf' k) z d 0).mul_const d
  refine ((((reD a).mul (reD b)).add ((imD a).mul (imD b))).const_mul 2).congr_deriv ?_
  simp only [Complex.ofReal_zero, zero_mul, add_zero, nsq]
  ring

end OMA_H_S

open OMA.S_mo_359913 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_359913.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n x u v lam
    have hlam : ‖lam‖ = 1 → lam.re * lam.re + lam.im * lam.im = 1 := by
      intro h; rw [← nsq, h]; norm_num
    refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · ext k <;> simp [hkI, ← mul_assoc]
    · ext k <;> simp [hkJ]
    · ext k <;> simp [hkK, hkI, hkJ, ← mul_assoc]
    · ext k <;> simp [hkK, hkI, hkJ]
    · intro h
      unfold omegaI hkMetric
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [u1Act, hkI, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.I_re, Complex.I_im]
      linear_combination ((u.2 k).re * (v.2 k).im - (u.2 k).im * (v.2 k).re) * hlam h
    · intro _
      have key : ∀ a b : HKSpace n, OmegaI a b = ∑ k, (a.1 k * b.2 k - a.2 k * b.1 k) := by
        intro a b
        unfold OmegaI omegaJ omegaK hkMetric
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        apply Complex.ext <;>
        · simp [hkK, hkI, hkJ]
          ring
      rw [key, key, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [u1Act]
      ring
    · have e : (fun t : ℝ => hklrMoment (x + t • v)) = fun t : ℝ =>
          -(1/2 * ∑ k, ‖x.2 k‖ ^ 2) +
          (-(∑ k, ((x.2 k).re * (v.2 k).re + (x.2 k).im * (v.2 k).im))) * t +
          (-(1/2 * ∑ k, ‖v.2 k‖ ^ 2)) * t ^ 2 := by
        funext t
        have := expand x v t
        linear_combination -this
      rw [e]
      have := (((hasDerivAt_id (0:ℝ)).const_mul
        (-(∑ k, ((x.2 k).re * (v.2 k).re + (x.2 k).im * (v.2 k).im)))).const_add
        (-(1/2 * ∑ k, ‖x.2 k‖ ^ 2))).add
        ((hasDerivAt_pow 2 (0:ℝ)).const_mul (-(1/2 * ∑ k, ‖v.2 k‖ ^ 2)))
      refine Eq.trans this.deriv ?_
      unfold omegaI hkMetric
      simp only [Nat.cast_ofNat, mul_one, pow_one, mul_zero, add_zero, Nat.add_one_sub_one]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [u1Vec, hkI]
      ring
  · intro n x v
    have hJ : leviForm hkJ (fun y => -hklrMoment y) x v = (1 / 4 : ℝ) * hkMetric v v := by
      unfold leviForm
      rw [sdd, sdd]
      unfold hkMetric
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [hkJ, norm_star, nsq, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    refine ⟨hJ, ?_, ?_⟩
    · unfold leviForm
      rw [sdd, sdd]
      have : ∑ k, ‖(hkI v).2 k‖ ^ 2 = ∑ k, ‖v.2 k‖ ^ 2 :=
        Finset.sum_congr rfl (fun k _ => by simp [hkI])
      rw [this]; ring
    · intro hv
      rw [hJ]
      apply mul_pos (by norm_num)
      have e : hkMetric v v = ∑ k, (‖v.1 k‖ ^ 2 + ‖v.2 k‖ ^ 2) := by
        unfold hkMetric
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp only [nsq, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [e]
      refine lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => by positivity)) (fun h => hv ?_)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).1 h.symm
      have h1 : ∀ k, v.1 k = 0 ∧ v.2 k = 0 := by
        intro k
        have := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 (h0 k (Finset.mem_univ _))
        simpa using this
      exact Prod.ext (funext fun k => (h1 k).1) (funext fun k => (h1 k).2)
  · intro N γ hγ z₀
    unfold realLaplacian stdExhaustion
    have a := second N (fun k ζ => γ ζ k) hγ z₀ 1
    have b := second N (fun k ζ => γ ζ k) hγ z₀ Complex.I
    simp only [mul_one] at a
    rw [a, b, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [mul_assoc, Complex.I_mul_I, mul_neg, mul_one, Complex.neg_re, Complex.neg_im,
      norm_mul, Complex.norm_I]
    ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro N X hX R
      have hc : Continuous (stdExhaustion N) := by
        unfold stdExhaustion; fun_prop
      apply Metric.isCompact_of_isClosed_isBounded
      · exact hX.inter (isClosed_le hc continuous_const)
      · refine (Metric.isBounded_closedBall (x := (0 : Fin N → ℂ)) (r := Real.sqrt R)).subset ?_
        intro z hz
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro k
        apply Real.le_sqrt_of_sq_le
        refine le_trans ?_ hz.2
        exact Finset.single_le_sum (f := fun k => ‖z k‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ k)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · simp [a1Cone]
    · intro v
      have e : (fun t : ℝ => (t • v) 0 * (t • v) 1 - ((t • v) 2) ^ 2) =
          fun t : ℝ => t ^ 2 • (v 0 * v 1 - (v 2) ^ 2) := by
        funext t
        simp only [Pi.smul_apply, Complex.real_smul]
        push_cast; ring
      rw [e]
      have := (hasDerivAt_pow 2 (0:ℝ)).smul_const (v 0 * v 1 - (v 2) ^ 2)
      simpa using this.deriv
  · refine ⟨?_, ?_⟩
    · intro p _ hp
      simp [naiveBadFn, hp]
    · intro r hr hr1 ζ hζ
      have h0 : ζ ≠ 0 := by
        intro h; rw [h, norm_zero] at hζ; linarith
      refine ⟨by simp [axesSpace], ?_⟩
      have : (ζ, (0:ℂ)) ≠ (0, 0) := fun h => h0 (Prod.ext_iff.1 h).1
      simp only [naiveBadFn, if_neg this, if_true, norm_zero, hζ]
      nlinarith
