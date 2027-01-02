import OMAStatements.S_mo_219706_c2
import Mathlib

namespace P219706

/-- Iterated spinning; the last coordinate stays positive because of the exponential. -/
noncomputable def E : (n : ℕ) → (Fin n → ℂ) → Fin (n + 1) → ℝ
  | 0, _ => fun _ => 1
  | n + 1, z =>
    let w := E n (fun i => z i.castSucc)
    Fin.snoc (Fin.snoc (fun i : Fin n => w i.castSucc) (w (Fin.last n) * (z (Fin.last n)).re))
      (Real.exp (w (Fin.last n) * (z (Fin.last n)).im))

lemma E_last (n : ℕ) (z : Fin (n + 1) → ℂ) : E (n + 1) z (Fin.last (n + 1)) =
    Real.exp (E n (fun i => z i.castSucc) (Fin.last n) * (z (Fin.last n)).im) := by
  simp [E]

lemma E_mid (n : ℕ) (z : Fin (n + 1) → ℂ) : E (n + 1) z (Fin.last n).castSucc =
    E n (fun i => z i.castSucc) (Fin.last n) * (z (Fin.last n)).re := by
  simp only [E]; rw [Fin.snoc_castSucc, Fin.snoc_last]

lemma E_low (n : ℕ) (z : Fin (n + 1) → ℂ) (i : Fin n) : E (n + 1) z i.castSucc.castSucc =
    E n (fun i => z i.castSucc) i.castSucc := by
  simp only [E]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]

lemma E_pos : ∀ (n : ℕ) (z : Fin n → ℂ), 0 < E n z (Fin.last n)
  | 0, _ => one_pos
  | n + 1, z => by rw [E_last]; exact Real.exp_pos _

lemma E_smooth : ∀ (n : ℕ) (j : Fin (n + 1)), ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → ℂ => E n z j)
  | 0, _ => contDiff_const
  | n + 1, j => by
    have ih (k) : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin (n + 1) → ℂ => E n (fun i => z i.castSucc) k) :=
      (E_smooth n k).comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℂ i.castSucc)
    have hz : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin (n + 1) → ℂ => z (Fin.last n)) := contDiff_apply ℝ ℂ _
    have hre : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin (n + 1) → ℂ => (z (Fin.last n)).re) :=
      Complex.reCLM.contDiff.comp hz
    have him : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin (n + 1) → ℂ => (z (Fin.last n)).im) :=
      Complex.imCLM.contDiff.comp hz
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) j
    · simp only [E_last]; exact ((ih _).mul him).exp
    · simp only [E_mid]; exact (ih _).mul hre
    · simp only [E_low]; exact ih _

lemma E_inj : ∀ (n : ℕ) (z w : Fin n → ℂ), (∀ i, ‖z i‖ = 1) → (∀ i, ‖w i‖ = 1) → E n z = E n w → z = w
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | n + 1, z, w, hz, hw, h => by
    have h1 := congrFun h (Fin.last (n + 1))
    have h2 := congrFun h (Fin.last n).castSucc
    have h3 (i : Fin n) := congrFun h i.castSucc.castSucc
    simp only [E_last, E_mid, E_low] at h1 h2 h3
    rw [Real.exp_eq_exp] at h1
    have pz := E_pos n (fun i => z i.castSucc)
    have pw := E_pos n (fun i => w i.castSucc)
    have nz : (z (Fin.last n)).re ^ 2 + (z (Fin.last n)).im ^ 2 = 1 := by
      have := Complex.sq_norm (z (Fin.last n)); rw [hz, Complex.normSq_apply] at this; linarith
    have nw : (w (Fin.last n)).re ^ 2 + (w (Fin.last n)).im ^ 2 = 1 := by
      have := Complex.sq_norm (w (Fin.last n)); rw [hw, Complex.normSq_apply] at this; linarith
    generalize hρ : E n (fun i => z i.castSucc) (Fin.last n) = ρ at *
    generalize hσ : E n (fun i => w i.castSucc) (Fin.last n) = σ at *
    have hsq : ρ ^ 2 = σ ^ 2 := by
      calc ρ ^ 2 = (ρ * (z (Fin.last n)).re) ^ 2 + (ρ * (z (Fin.last n)).im) ^ 2 := by
            linear_combination (-ρ ^ 2) * nz
        _ = σ ^ 2 := by rw [h1, h2]; linear_combination (σ ^ 2) * nw
    have hρσ : ρ = σ := (pow_left_inj₀ pz.le pw.le two_ne_zero).1 hsq
    subst hρσ
    have hlast : z (Fin.last n) = w (Fin.last n) :=
      Complex.ext (mul_left_cancel₀ pz.ne' h2) (mul_left_cancel₀ pz.ne' h1)
    have hinit := E_inj n (fun i => z i.castSucc) (fun i => w i.castSucc) (fun i => hz _) (fun i => hw _)
      (by
        funext j
        refine Fin.lastCases ?_ (fun i => h3 i) j
        rw [hρ, hσ])
    funext j
    exact Fin.lastCases hlast (fun i => congrFun hinit i) j

/-- The spinning map in angle coordinates. -/
noncomputable def G (n : ℕ) (θ : Fin n → ℝ) : Fin (n + 1) → ℝ := E n (fun i => (Circle.exp (θ i) : ℂ))

lemma exp_re (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
lemma exp_im (t : ℝ) : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

lemma G_smooth (n : ℕ) (j) : ContDiff ℝ (⊤ : ℕ∞) (fun θ => G n θ j) := by
  refine (E_smooth n j).comp (contDiff_pi.2 fun i => ?_)
  simp only [Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)).mul contDiff_const).cexp

/-- No nonzero direction is killed by the derivative. -/
lemma G_imm : ∀ (n : ℕ) (θ v : Fin n → ℝ),
    (∀ j, HasDerivAt (fun t : ℝ => G n (θ + t • v) j) 0 0) → v = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | n + 1, θ, v, h => by
    let θ' : Fin n → ℝ := fun i => θ i.castSucc
    let v' : Fin n → ℝ := fun i => v i.castSucc
    let ρ : ℝ → ℝ := fun t => G n (θ' + t • v') (Fin.last n)
    let a : ℝ → ℝ := fun t => θ (Fin.last n) + t * v (Fin.last n)
    have h1 : HasDerivAt (fun t => Real.exp (ρ t * Real.sin (a t))) 0 0 := by
      have := h (Fin.last (n + 1))
      simp only [G, E_last, exp_im] at this
      exact this
    have h2 : HasDerivAt (fun t => ρ t * Real.cos (a t)) 0 0 := by
      have := h (Fin.last n).castSucc
      simp only [G, E_mid, exp_re] at this
      exact this
    have h3 (i : Fin n) : HasDerivAt (fun t : ℝ => G n (θ' + t • v') i.castSucc) 0 0 := by
      have := h i.castSucc.castSucc
      simp only [G, E_low] at this
      exact this
    have h1' : HasDerivAt (fun t => ρ t * Real.sin (a t)) 0 0 := by
      have := h1.log (Real.exp_pos _).ne'
      simpa using this
    have hline : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => θ' + t • v') :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hρd : DifferentiableAt ℝ ρ 0 :=
      (((G_smooth n (Fin.last n)).comp hline).differentiable (by simp)).differentiableAt
    have hρ := hρd.hasDerivAt
    have ha : HasDerivAt a (v (Fin.last n)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (v (Fin.last n))).const_add (θ (Fin.last n))
      rw [one_mul] at this; exact this
    have e1 := h1'.unique (hρ.mul ha.sin)
    have e2 := h2.unique (hρ.mul ha.cos)
    have hp : 0 < ρ 0 := E_pos n _
    have hsc := Real.sin_sq_add_cos_sq (a 0)
    have hρ0 : deriv ρ 0 = 0 := by
      linear_combination (-Real.sin (a 0)) * e1 - Real.cos (a 0) * e2 - deriv ρ 0 * hsc
    have hv0 : ρ 0 * v (Fin.last n) = 0 := by
      linear_combination (-Real.cos (a 0)) * e1 + Real.sin (a 0) * e2 - ρ 0 * v (Fin.last n) * hsc
    have hv := (mul_eq_zero.1 hv0).resolve_left hp.ne'
    have hv' := G_imm n θ' v' (fun j => by
      refine Fin.lastCases ?_ (fun i => h3 i) j
      rw [hρ0] at hρ; exact hρ)
    funext j
    exact Fin.lastCases hv (fun i => congrFun hv' i) j

lemma goal : type_of% @OMA.S_mo_219706_c2.main := by
  intro n
  let L := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun θ => L (G n θ)) :=
    L.contDiff.comp (contDiff_pi.2 (G_smooth n))
  refine ⟨fun z => L (E n (fun i => (z i : ℂ))), ?_, hsm, fun θ => ?_⟩
  · have hc : Continuous (fun z : Fin n → Circle => L (E n (fun i => (z i : ℂ)))) := by
      refine L.continuous.comp (continuous_pi fun j => (E_smooth n j).continuous.comp ?_)
      exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    refine (hc.isClosedEmbedding ?_).isEmbedding
    intro z w h
    have := E_inj n _ _ (fun i => Circle.norm_coe _) (fun i => Circle.norm_coe _) (L.injective h)
    funext i; exact Circle.ext (congrFun this i)
  · have hd : HasFDerivAt (fun θ => L (G n θ)) (fderiv ℝ (fun θ => L (G n θ)) θ) θ :=
      (hsm.differentiable (by simp) θ).hasFDerivAt
    refine (injective_iff_map_eq_zero _).2 fun v hv => G_imm n θ v fun j => ?_
    have hl : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have h1 : HasDerivAt (fun t : ℝ => L (G n (θ + t • v))) 0 0 := by
      have hd' : HasFDerivAt (fun θ => L (G n θ)) (fderiv ℝ (fun θ => L (G n θ)) θ) (θ + (0 : ℝ) • v) := by
        simpa using hd
      have := hd'.comp_hasDerivAt (0 : ℝ) hl
      change HasDerivAt _ (fderiv ℝ (fun θ => L (G n θ)) θ v) 0 at this
      erw [hv] at this; exact this
    have h2 := L.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 := hasDerivAt_pi.1 h2 j
    simpa using h3

end P219706

theorem OMA.solution : type_of% @OMA.S_mo_219706_c2.main := P219706.goal
