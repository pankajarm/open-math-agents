import OMAStatements.S_mo_285103
import Mathlib

namespace OMA.H297_285103

theorem fd_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × ℝ × ℝ → F}
    {p v : ℝ × ℝ × ℝ} {c : F} (hg : DifferentiableAt ℝ g p)
    (h : HasDerivAt (fun t : ℝ => g (p + t • v)) c 0) : fderiv ℝ g p v = c := by
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have hg' : HasFDerivAt g (fderiv ℝ g p) (p + (0:ℝ) • v) := by simpa using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt (0:ℝ) hl).unique h

end OMA.H297_285103

open OMA.H297_285103 in
theorem OMA.solution : type_of% @OMA.S_mo_285103.main := by
  have hof : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => (p.1 : ℂ)) := hof.comp contDiff_fst
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => (p.2.1 : ℂ)) :=
    hof.comp (contDiff_fst.comp contDiff_snd)
  refine ⟨fun p => (p.2.1 : ℂ) + Complex.I * (p.1 : ℂ), ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro h
    have := congrFun h (1, 0, 0)
    simp at this
  · refine ⟨fun p => Complex.I * ((p.1 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2), by fun_prop, ?_⟩
    have hx' : Differentiable ℝ (fun p : ℝ × ℝ × ℝ => (p.1 : ℂ)) := hx.differentiable (by simp)
    have hy' : Differentiable ℝ (fun p : ℝ × ℝ × ℝ => (p.2.1 : ℂ)) := hy.differentiable (by simp)
    intro p
    have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ => Complex.I * ((p.1 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2)) p := by
      fun_prop
    have h1 : fderiv ℝ (fun p : ℝ × ℝ × ℝ => Complex.I * ((p.1 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2)) p (1, 0, 0)
        = Complex.I * (2 * (p.1 : ℂ)) := by
      apply fd_eq hd
      have e : (fun t : ℝ => Complex.I * (((p + t • ((1:ℝ), (0:ℝ), (0:ℝ))).1 : ℂ) ^ 2
          + ((p + t • ((1:ℝ), (0:ℝ), (0:ℝ))).2.1 : ℂ) ^ 2))
          = fun t : ℝ => Complex.I * ((((p.1 + t : ℝ)) : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2) := by
        funext t
        simp
      rw [e]
      have h3 : HasDerivAt (fun t : ℝ => (((p.1 + t : ℝ)) : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).const_add p.1).ofReal_comp
      have h4 := ((h3.pow 2).add_const ((p.2.1 : ℂ) ^ 2)).const_mul Complex.I
      refine h4.congr_deriv ?_
      norm_num
    have h2 : fderiv ℝ (fun p : ℝ × ℝ × ℝ => Complex.I * ((p.1 : ℂ) ^ 2 + (p.2.1 : ℂ) ^ 2)) p (0, 1, 0)
        = Complex.I * (2 * (p.2.1 : ℂ)) := by
      apply fd_eq hd
      have e : (fun t : ℝ => Complex.I * (((p + t • ((0:ℝ), (1:ℝ), (0:ℝ))).1 : ℂ) ^ 2
          + ((p + t • ((0:ℝ), (1:ℝ), (0:ℝ))).2.1 : ℂ) ^ 2))
          = fun t : ℝ => Complex.I * ((p.1 : ℂ) ^ 2 + (((p.2.1 + t : ℝ)) : ℂ) ^ 2) := by
        funext t
        simp
      rw [e]
      have h3 : HasDerivAt (fun t : ℝ => (((p.2.1 + t : ℝ)) : ℂ)) 1 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).const_add p.2.1).ofReal_comp
      have h4 := ((h3.pow 2).const_add ((p.1 : ℂ) ^ 2)).const_mul Complex.I
      refine h4.congr_deriv ?_
      norm_num
    unfold OMA.S_mo_285103.wirtingerDeriv
    rw [h1, h2]
    ring_nf
    rw [Complex.I_sq]
    ring
  · intro U hU hUne
    rintro ⟨ψ, hψ, hw⟩
    obtain ⟨p, hp⟩ := hUne
    -- first-order identities on U
    have hfirst : ∀ q ∈ U, fderiv ℝ ψ q (1, 0, 0) = 2 * q.2.1 ∧ fderiv ℝ ψ q (0, 1, 0) = -2 * q.1 := by
      intro q hq
      have hdq : DifferentiableAt ℝ ψ q :=
        (hψ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)
      have hc : fderiv ℝ (fun x => (ψ x : ℂ)) q = Complex.ofRealCLM.comp (fderiv ℝ ψ q) :=
        (Complex.ofRealCLM.hasFDerivAt.comp q hdq.hasFDerivAt).fderiv
      have := hw q hq
      unfold OMA.S_mo_285103.wirtingerDeriv at this
      rw [hc] at this
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at this
      have hre := congrArg Complex.re this
      have him := congrArg Complex.im this
      simp at hre him
      constructor <;> linarith
    have hca : ContDiffAt ℝ 2 ψ p := hψ.contDiffAt (hU.mem_nhds hp)
    have hD : DifferentiableAt ℝ (fderiv ℝ ψ) p :=
      (hca.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsymm := hca.isSymmSndFDerivAt (by simp)
    have key : ∀ (u w : ℝ × ℝ × ℝ),
        fderiv ℝ (fun q => fderiv ℝ ψ q u) p w = fderiv ℝ (fderiv ℝ ψ) p w u := by
      intro u w
      rw [fderiv_clm_apply hD (differentiableAt_const u)]
      simp
    have ev1 : (fun q => fderiv ℝ ψ q (1, 0, 0)) =ᶠ[nhds p] (fun q : ℝ × ℝ × ℝ => 2 * q.2.1) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) (fun q hq => (hfirst q hq).1)
    have ev2 : (fun q => fderiv ℝ ψ q (0, 1, 0)) =ᶠ[nhds p] (fun q : ℝ × ℝ × ℝ => -2 * q.1) :=
      Filter.eventually_of_mem (hU.mem_nhds hp) (fun q hq => (hfirst q hq).2)
    have a1 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => 2 * q.2.1) p (0, 1, 0) = 2 := by
      apply fd_eq (by fun_prop)
      have e : (fun t : ℝ => 2 * (p + t • ((0:ℝ), (1:ℝ), (0:ℝ))).2.1) = fun t => 2 * (p.2.1 + t) := by
        funext t
        simp
      rw [e]
      simpa using ((hasDerivAt_id (0:ℝ)).const_add p.2.1).const_mul 2
    have a2 : fderiv ℝ (fun q : ℝ × ℝ × ℝ => -2 * q.1) p (1, 0, 0) = -2 := by
      apply fd_eq (by fun_prop)
      have e : (fun t : ℝ => -2 * (p + t • ((1:ℝ), (0:ℝ), (0:ℝ))).1) = fun t => -2 * (p.1 + t) := by
        funext t
        simp
      rw [e]
      simpa using ((hasDerivAt_id (0:ℝ)).const_add p.1).const_mul (-2)
    have b1 := key (1, 0, 0) (0, 1, 0)
    have b2 := key (0, 1, 0) (1, 0, 0)
    rw [ev1.fderiv_eq, a1] at b1
    rw [ev2.fderiv_eq, a2] at b2
    have := hsymm (0, 1, 0) (1, 0, 0)
    linarith
