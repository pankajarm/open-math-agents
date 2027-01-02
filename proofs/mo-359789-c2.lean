import OMAStatements.S_mo_359789_c2
import Mathlib

namespace OMA.W5b
open OMA.S_mo_359789_c2 Complex

lemma conj_exp_mul (a : ℝ) : starRingEnd ℂ (exp (a * I)) * exp (a * I) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  simp

lemma pair (x y : ℂ) (a : ℝ) :
    starRingEnd ℂ (x * exp (a * I)) * (y * exp (a * I)) = starRingEnd ℂ x * y := by
  rw [map_mul]
  calc starRingEnd ℂ x * starRingEnd ℂ (exp (a * I)) * (y * exp (a * I))
      = starRingEnd ℂ x * y * (starRingEnd ℂ (exp (a * I)) * exp (a * I)) := by ring
    _ = starRingEnd ℂ x * y := by rw [conj_exp_mul, mul_one]

noncomputable def connL (v : ℂ × ℂ) : (ℂ × ℂ) →ₗ[ℝ] ℝ where
  toFun w := conn w v
  map_add' a b := by
    simp only [conn, Prod.fst_add, Prod.snd_add, map_add]
    simp only [add_mul, Complex.add_im]; ring
  map_smul' c a := by
    simp only [conn, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    simp [Complex.real_smul, Complex.mul_im, Complex.add_im]; ring

lemma fderiv_conn (z u v : ℂ × ℂ) : fderiv ℝ (fun w => conn w v) z u = conn u v := by
  have h := (LinearMap.toContinuousLinearMap (connL v)).hasFDerivAt (x := z)
  have h2 : (fun w => conn w v) = ⇑(LinearMap.toContinuousLinearMap (connL v)) := by
    funext w; rfl
  rw [h2, h.fderiv]; rfl

lemma curv_eq (z u v : ℂ × ℂ) :
    curv z u v = 4 * (starRingEnd ℂ u.1 * v.1 + starRingEnd ℂ u.2 * v.2).im := by
  rw [curv, fderiv_conn, fderiv_conn]
  simp only [conn, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma conn_smooth : ContDiff ℝ ⊤ (fun p : (ℂ × ℂ) × (ℂ × ℂ) => conn p.1 p.2) := by
  have hf : ContDiff ℝ ⊤ (fun p : (ℂ × ℂ) × (ℂ × ℂ) =>
      starRingEnd ℂ p.1.1 * p.2.1 + starRingEnd ℂ p.1.2 * p.2.2) := by
    apply ContDiff.add
    · exact (Complex.conjCLE.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
        (contDiff_fst.comp contDiff_snd)
    · exact (Complex.conjCLE.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
        (contDiff_snd.comp contDiff_snd)
  exact contDiff_const.mul (Complex.imCLM.contDiff.comp hf)

lemma hd_exp (c : ℂ) (g : ℝ → ℝ) (g' s : ℝ) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun t : ℝ => c * exp ((g t : ℂ) * I))
      ((c * ((g' : ℂ) * I)) * exp ((g s : ℂ) * I)) s := by
  have h2 := ((hg.ofReal_comp).mul_const I).cexp.const_mul c
  exact h2.congr_deriv (by ring)

lemma hd_cos (e : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.cos (t / 2) : ℂ) * e) (((-Real.sin (θ / 2) / 2 : ℝ) : ℂ) * e) θ := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (θ / 2) / 2) θ := by
    exact (((hasDerivAt_id' θ).div_const 2).cos).congr_deriv (by ring)
  exact h1.ofReal_comp.mul_const e

lemma hd_sin (e : ℂ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sin (t / 2) : ℂ) * e) (((Real.cos (θ / 2) / 2 : ℝ) : ℂ) * e) θ := by
  have h1 : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (θ / 2) / 2) θ := by
    exact (((hasDerivAt_id' θ).div_const 2).sin).congr_deriv (by ring)
  exact h1.ofReal_comp.mul_const e

noncomputable def ea (φ ψ : ℝ) : ℂ := exp ((((ψ + φ) / 2 : ℝ) : ℂ) * I)
noncomputable def eb (φ ψ : ℝ) : ℂ := exp ((((ψ - φ) / 2 : ℝ) : ℂ) * I)

lemma dθ (θ φ ψ : ℝ) : deriv (fun t => euler t φ ψ) θ =
    ((((-Real.sin (θ / 2) / 2 : ℝ) : ℂ)) * ea φ ψ, (((Real.cos (θ / 2) / 2 : ℝ) : ℂ)) * eb φ ψ) :=
  ((hd_cos (ea φ ψ) θ).prodMk (hd_sin (eb φ ψ) θ)).deriv

lemma dφ (θ φ ψ : ℝ) : deriv (fun t => euler θ t ψ) φ =
    (((Real.cos (θ / 2) : ℂ) * (((1 / 2 : ℝ) : ℂ) * I)) * ea φ ψ,
      ((Real.sin (θ / 2) : ℂ) * (((-1 / 2 : ℝ) : ℂ) * I)) * eb φ ψ) := by
  have h1 : HasDerivAt (fun t : ℝ => (ψ + t) / 2) (1 / 2) φ := by
    simpa using ((hasDerivAt_id φ).const_add ψ).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => (ψ - t) / 2) (-1 / 2) φ := by
    exact (((hasDerivAt_id' φ).const_sub ψ).div_const 2).congr_deriv (by ring)
  exact ((hd_exp (Real.cos (θ / 2) : ℂ) _ _ _ h1).prodMk
    (hd_exp (Real.sin (θ / 2) : ℂ) _ _ _ h2)).deriv

lemma dψ (θ φ ψ : ℝ) : deriv (fun t => euler θ φ t) ψ =
    (((Real.cos (θ / 2) : ℂ) * (((1 / 2 : ℝ) : ℂ) * I)) * ea φ ψ,
      ((Real.sin (θ / 2) : ℂ) * (((1 / 2 : ℝ) : ℂ) * I)) * eb φ ψ) := by
  have h1 : HasDerivAt (fun t : ℝ => (t + φ) / 2) (1 / 2) ψ := by
    simpa using ((hasDerivAt_id ψ).add_const φ).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => (t - φ) / 2) (1 / 2) ψ := by
    simpa using ((hasDerivAt_id ψ).sub_const φ).div_const 2
  exact ((hd_exp (Real.cos (θ / 2) : ℂ) _ _ _ h1).prodMk
    (hd_exp (Real.sin (θ / 2) : ℂ) _ _ _ h2)).deriv

lemma euler_eq (θ φ ψ : ℝ) :
    euler θ φ ψ = ((Real.cos (θ / 2) : ℂ) * ea φ ψ, (Real.sin (θ / 2) : ℂ) * eb φ ψ) := rfl

lemma conn_E (θ φ ψ : ℝ) (x y : ℂ) :
    conn (euler θ φ ψ) (x * ea φ ψ, y * eb φ ψ) =
      2 * (starRingEnd ℂ (Real.cos (θ / 2) : ℂ) * x + starRingEnd ℂ (Real.sin (θ / 2) : ℂ) * y).im := by
  rw [euler_eq, conn]
  simp only [ea, eb, pair]

lemma curv_E (z : ℂ × ℂ) (φ ψ : ℝ) (x y x' y' : ℂ) :
    curv z (x * ea φ ψ, y * eb φ ψ) (x' * ea φ ψ, y' * eb φ ψ) =
      4 * (starRingEnd ℂ x * x' + starRingEnd ℂ y * y').im := by
  rw [curv_eq]
  simp only [ea, eb, pair]

end OMA.W5b

theorem OMA.solution : type_of% @OMA.S_mo_359789_c2.main := by
  refine ⟨OMA.W5b.conn_smooth, OMA.W5b.curv_eq, ?_, ?_⟩
  · intro t z v
    simp only [OMA.S_mo_359789_c2.conn]
    have h1 := OMA.W5b.pair z.1 v.1 t
    have h2 := OMA.W5b.pair z.2 v.2 t
    rw [mul_comm (Complex.exp _) z.1, mul_comm (Complex.exp _) z.2, mul_comm (Complex.exp _) v.1,
      mul_comm (Complex.exp _) v.2, h1, h2]
  intro θ φ ψ
  have hs := Real.sin_sq_add_cos_sq (θ / 2)
  have hc2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul']; ring_nf
  have hs2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hn1 : ‖(OMA.S_mo_359789_c2.euler θ φ ψ).1‖ ^ 2 = Real.cos (θ / 2) ^ 2 := by
    simp only [OMA.S_mo_359789_c2.euler, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
  have hn2 : ‖(OMA.S_mo_359789_c2.euler θ φ ψ).2‖ ^ 2 = Real.sin (θ / 2) ^ 2 := by
    simp only [OMA.S_mo_359789_c2.euler, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
  refine ⟨by rw [hn1, hn2]; linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : ‖(OMA.S_mo_359789_c2.euler θ φ ψ).1‖ ^ 2 +
        ‖(OMA.S_mo_359789_c2.euler θ φ ψ).2‖ ^ 2 = 1 := by rw [hn1, hn2]; linarith
    rw [OMA.S_mo_359789_c2.hopfMap]
    rw [hd, Complex.ofReal_one, div_one, div_one, hn1, hn2, hc2]
    refine Prod.ext ?_ rfl
    have he : Complex.exp ((((ψ + φ) / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((ψ - φ) / 2 : ℝ) : ℂ) * -Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    show (2 : ℂ) * ((Real.cos (θ / 2) : ℂ) * Complex.exp ((((ψ + φ) / 2 : ℝ) : ℂ) * Complex.I)) *
        starRingEnd ℂ ((Real.sin (θ / 2) : ℂ) * Complex.exp ((((ψ - φ) / 2 : ℝ) : ℂ) * Complex.I)) = _
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    calc (2 : ℂ) * ((Real.cos (θ / 2) : ℂ) * Complex.exp ((((ψ + φ) / 2 : ℝ) : ℂ) * Complex.I)) *
          ((Real.sin (θ / 2) : ℂ) * Complex.exp ((((ψ - φ) / 2 : ℝ) : ℂ) * -Complex.I))
        = (2 * Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) *
          (Complex.exp ((((ψ + φ) / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((ψ - φ) / 2 : ℝ) : ℂ) * -Complex.I)) := by push_cast; ring
      _ = _ := by rw [he, ← hs2]
  · rw [OMA.W5b.dθ, OMA.W5b.conn_E]
    simp only [Complex.conj_ofReal, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [OMA.W5b.dφ, OMA.W5b.conn_E]
    simp only [Complex.conj_ofReal, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [hc2]; ring
  · rw [OMA.W5b.dψ, OMA.W5b.conn_E]
    simp only [Complex.conj_ofReal, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination hs
  · rw [OMA.W5b.dθ, OMA.W5b.dφ, OMA.W5b.curv_E]
    simp only [Complex.conj_ofReal, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [hs2]; ring
  · rw [OMA.W5b.dθ, OMA.W5b.dψ, OMA.W5b.curv_E]
    simp only [Complex.conj_ofReal, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · rw [OMA.W5b.dφ, OMA.W5b.dψ, OMA.W5b.curv_E]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_im, Complex.mul_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im]
    ring
