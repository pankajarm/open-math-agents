import OMAStatements.S_mo_342363_c2
import Mathlib

/-!
Differentiate `ω(X_f, ·) = df` and use that second derivatives are symmetric; Dirac's rule is then the curvature identity.
-/

namespace Prequant
open OMA.S_mo_342363_c2
open scoped ContDiff

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Flipping the arguments, as a continuous linear map. -/
noncomputable def flipC : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toLinearIsometry.toContinuousLinearMap

lemma flip_smooth : ContDiff ℝ ∞ (flipC : (E →L[ℝ] E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ)) := by
  apply ContinuousLinearMap.contDiff

/-- `ω` as a map to linear maps. -/
noncomputable def Om (θ : E → E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ θ x - flipC (fderiv ℝ θ x)

lemma Om_apply (θ : E → E →L[ℝ] ℝ) (x u v : E) : Om θ x u v = om θ x u v := rfl

lemma om_anti (θ : E → E →L[ℝ] ℝ) (x u v : E) : om θ x u v = -om θ x v u := by simp [om]

lemma ham_spec {θ : E → E →L[ℝ] ℝ} (f : E → ℝ) (x : E) (h : ∃ u, ∀ v, om θ x u v = fderiv ℝ f x v) (v : E) :
    om θ x (ham θ f x) v = fderiv ℝ f x v := Classical.epsilon_spec h v

lemma unique {θ : E → E →L[ℝ] ℝ} (hθ : IsSymplectic θ) {x u u' : E} (h : ∀ v, om θ x u v = om θ x u' v) : u = u' := by
  rw [← sub_eq_zero]
  refine hθ.2 x _ fun v => ?_
  have := h v
  simp only [om, map_sub, sub_apply] at this ⊢
  linarith

lemma ham_eq {θ : E → E →L[ℝ] ℝ} (hθ : IsSymplectic θ) {f : E → ℝ} {x u : E} (h : ∀ v, om θ x u v = fderiv ℝ f x v) :
    ham θ f x = u := unique hθ fun v => by rw [ham_spec f x ⟨u, h⟩, h]

lemma smooth_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)

lemma smooth_Om {θ : E → E →L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (Om θ) :=
  (smooth_fderiv hθ).sub (flip_smooth.comp (smooth_fderiv hθ))

lemma df {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) : DifferentiableAt ℝ f x :=
  (hf.differentiable (by simp)) x

lemma symm2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (x u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  second_derivative_symmetric (fun y => (df hf y).hasFDerivAt) (df (smooth_fderiv hf) x).hasFDerivAt u v

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {θ : E → E →L[ℝ] ℝ}

lemma exists_equiv (hθ : IsSymplectic θ) (x : E) : ∃ e : E ≃L[ℝ] (E →L[ℝ] ℝ), (e : E →L[ℝ] E →L[ℝ] ℝ) = Om θ x := by
  have hinj : Function.Injective (Om θ x).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    exact hθ.2 x u fun v => by
      exact congrArg (fun L : E →L[ℝ] ℝ => L v) hu
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj hdim).toContinuousLinearEquiv, by ext u v; rfl⟩

lemma ham_formula (hθ : IsSymplectic θ) (f : E → ℝ) (x : E) : ham θ f x = (Om θ x).inverse (fderiv ℝ f x) := by
  obtain ⟨e, he⟩ := exists_equiv hθ x
  rw [← he, ContinuousLinearMap.inverse_equiv]
  refine ham_eq hθ fun v => ?_
  rw [← Om_apply, ← he]
  simp

lemma spec (hθ : IsSymplectic θ) (f : E → ℝ) (x v : E) : om θ x (ham θ f x) v = fderiv ℝ f x v := by
  obtain ⟨e, he⟩ := exists_equiv hθ x
  refine ham_spec f x ⟨e.symm (fderiv ℝ f x), fun v => ?_⟩ v
  rw [← Om_apply, ← he]
  simp

lemma smooth_ham (hθ : IsSymplectic θ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (ham θ f) := by
  rw [show ham θ f = fun x => (Om θ x).inverse (fderiv ℝ f x) from funext (ham_formula hθ f)]
  refine ContDiff.clm_apply ?_ (smooth_fderiv hf)
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨e, he⟩ := exists_equiv hθ x
  have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (Om θ x) := he ▸ contDiffAt_map_inverse e
  exact h1.comp x (smooth_Om hθ.1).contDiffAt

lemma smooth_poisson (hθ : IsSymplectic θ) {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (poisson θ f g) := (smooth_fderiv hg).clm_apply (smooth_ham hθ hf)

lemma poisson_anti (hθ : IsSymplectic θ) (f g : E → ℝ) : poisson θ f g = -poisson θ g f := by
  ext x
  rw [Pi.neg_apply, poisson, poisson, ← spec hθ g, ← spec hθ f, om_anti]

lemma fderiv_Om (hθ : IsSymplectic θ) (x a b c : E) : fderiv ℝ (Om θ) x a b c =
    fderiv ℝ (fderiv ℝ θ) x a b c - fderiv ℝ (fderiv ℝ θ) x a c b := by
  have h1 := (df (smooth_fderiv hθ.1) x).hasFDerivAt
  have h2 := ((df (smooth_Om hθ.1) x).hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)
  have h3 := ((h1.clm_apply (hasFDerivAt_const b x)).clm_apply (hasFDerivAt_const c x)).sub
    ((h1.clm_apply (hasFDerivAt_const c x)).clm_apply (hasFDerivAt_const b x))
  have h4 := congrArg (fun L : E →L[ℝ] ℝ => L a) (h2.unique h3)
  simpa using h4

lemma dham (hθ : IsSymplectic θ) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x a b : E) :
    om θ x (fderiv ℝ (ham θ f) x a) b = fderiv ℝ (fderiv ℝ f) x a b - fderiv ℝ (Om θ) x a (ham θ f x) b := by
  have h0 : (fun y => Om θ y (ham θ f y)) = fderiv ℝ f := by
    ext y v; exact spec hθ f y v
  have h1 := fderiv_clm_apply (df (smooth_Om hθ.1) x) (df (smooth_ham hθ hf) x)
  rw [h0] at h1
  rw [h1]
  simp [Om_apply]

lemma ham_poisson (hθ : IsSymplectic θ) {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ham θ (poisson θ f g) = VectorField.lieBracket ℝ (ham θ f) (ham θ g) := by
  ext1 x
  refine ham_eq hθ fun v => ?_
  have h1 : fderiv ℝ (poisson θ f g) x v = fderiv ℝ (fderiv ℝ g) x v (ham θ f x) + fderiv ℝ g x (fderiv ℝ (ham θ f) x v) := by
    have := fderiv_clm_apply (df (smooth_fderiv hg) x) (df (smooth_ham hθ hf) x)
    change fderiv ℝ (fun y => fderiv ℝ g y (ham θ f y)) x v = _
    rw [this]; simp [add_comm]
  rw [h1, ← spec hθ g x (fderiv ℝ (ham θ f) x v), om_anti θ x (ham θ g x), dham hθ hf]
  have h2 : om θ x (VectorField.lieBracket ℝ (ham θ f) (ham θ g) x) v =
      om θ x (fderiv ℝ (ham θ g) x (ham θ f x)) v - om θ x (fderiv ℝ (ham θ f) x (ham θ g x)) v := by
    simp only [VectorField.lieBracket, om, map_sub, sub_apply]; ring
  rw [h2, dham hθ hg, dham hθ hf]
  simp only [fderiv_Om hθ]
  have e1 := symm2 hg x (ham θ f x) v
  have e2 := symm2 hf x (ham θ g x) v
  have e3 := fun a b c => congrArg (fun L : E →L[ℝ] ℝ => L c) (symm2 hθ.1 x a b)
  rw [e1, e2, e3 (ham θ f x) (ham θ g x) v, e3 (ham θ f x) v, e3 (ham θ g x) v]
  ring

lemma fderiv_Q (hθ : IsSymplectic θ) (c : ℂ) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {ψ : E → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x u : E) :
    fderiv ℝ (Q c θ g ψ) x u = fderiv ℝ (fderiv ℝ ψ) x u (ham θ g x) + fderiv ℝ ψ x (fderiv ℝ (ham θ g) x u) +
      c * ((fderiv ℝ θ x u (ham θ g x) + θ x (fderiv ℝ (ham θ g) x u) + fderiv ℝ g x u : ℝ) : ℂ) * ψ x +
      c * ((θ x (ham θ g x) + g x : ℝ) : ℂ) * fderiv ℝ ψ x u := by
  have hX := (df (smooth_ham hθ hg) x).hasFDerivAt
  have h1 := (df (smooth_fderiv hψ) x).hasFDerivAt.clm_apply hX
  have h2 := ((df hθ.1 x).hasFDerivAt.clm_apply hX).add (df hg x).hasFDerivAt
  have h3 := ((Complex.ofRealCLM.hasFDerivAt.comp x h2).const_mul c).mul (df hψ x).hasFDerivAt
  have h4 : HasFDerivAt (Q c θ g ψ) _ x := h1.add h3
  rw [h4.fderiv]
  simp
  ring

lemma dirac (hθ : IsSymplectic θ) (c : ℂ) {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {ψ : E → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) : Q c θ f (Q c θ g ψ) - Q c θ g (Q c θ f ψ) = Q c θ (poisson θ f g) ψ := by
  ext x
  rw [Pi.sub_apply]
  have e0 : ham θ (poisson θ f g) x = fderiv ℝ (ham θ g) x (ham θ f x) - fderiv ℝ (ham θ f) x (ham θ g x) := by
    rw [ham_poisson hθ hf hg]; rfl
  have e1 : fderiv ℝ θ x (ham θ f x) (ham θ g x) - fderiv ℝ θ x (ham θ g x) (ham θ f x) = fderiv ℝ f x (ham θ g x) :=
    spec hθ f x (ham θ g x)
  have e1' := congrArg (fun r : ℝ => (r : ℂ)) e1
  have e2 := symm2 hψ x (ham θ f x) (ham θ g x)
  have h1 : Q c θ f (Q c θ g ψ) x = fderiv ℝ (Q c θ g ψ) x (ham θ f x) + c * ((θ x (ham θ f x) + f x : ℝ) : ℂ) * Q c θ g ψ x := rfl
  have h2 : Q c θ g (Q c θ f ψ) x = fderiv ℝ (Q c θ f ψ) x (ham θ g x) + c * ((θ x (ham θ g x) + g x : ℝ) : ℂ) * Q c θ f ψ x := rfl
  rw [h1, h2, fderiv_Q hθ c hg hψ, fderiv_Q hθ c hf hψ]
  simp only [Q, e0, poisson, map_sub]
  push_cast at e1' ⊢
  linear_combination e2 + c * ψ x * e1'

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : E → E →L[ℝ] ℝ}

lemma om_gauge (hθ : ContDiff ℝ ∞ θ) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (x u v : E) :
    om (fun x => θ x + fderiv ℝ χ x) x u v = om θ x u v := by
  have h : fderiv ℝ (fun x => θ x + fderiv ℝ χ x) x = fderiv ℝ θ x + fderiv ℝ (fderiv ℝ χ) x :=
    fderiv_add (df hθ x) (df (smooth_fderiv hχ) x)
  simp only [om, h, add_apply]
  rw [symm2 hχ x u v]; ring

lemma ham_gauge (hθ : ContDiff ℝ ∞ θ) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (f : E → ℝ) (x : E) :
    ham (fun x => θ x + fderiv ℝ χ x) f x = ham θ f x := by
  simp only [ham, om_gauge hθ hχ]

lemma gauge (hθ : ContDiff ℝ ∞ θ) (c : ℂ) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (f : E → ℝ) {ψ : E → ℂ} (hψ : ContDiff ℝ ∞ ψ) (x : E) :
    Q c (fun x => θ x + fderiv ℝ χ x) f ψ x = Complex.exp (-c * χ x) * Q c θ f (fun y => Complex.exp (c * χ y) * ψ y) x := by
  have h1 : HasFDerivAt (fun y => Complex.exp (c * χ y) * ψ y) _ x :=
    ((Complex.ofRealCLM.hasFDerivAt.comp x (df hχ x).hasFDerivAt).const_mul c).cexp.mul (df hψ x).hasFDerivAt
  have h2 : Complex.exp (-c * χ x) * Complex.exp (c * χ x) = 1 := by rw [← Complex.exp_add]; simp
  simp only [Q, ham_gauge hθ hχ, h1.fderiv]
  simp
  have h2' : Complex.exp (-(c * χ x)) * Complex.exp (c * χ x) = 1 := by rw [← Complex.exp_add]; simp
  linear_combination (-(fderiv ℝ ψ x (ham θ f x) + c * ψ x * fderiv ℝ χ x (ham θ f x) + c * (θ x (ham θ f x) + f x) * ψ x)) * h2'

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : F → E}

lemma om_pull (hθ : ContDiff ℝ ∞ θ) (hΦ : ContDiff ℝ ∞ Φ) (y u v : F) :
    om (fun y => (θ (Φ y)).comp (fderiv ℝ Φ y)) y u v = om θ (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v) := by
  have h1 := ((df hθ (Φ y)).hasFDerivAt.comp y (df hΦ y).hasFDerivAt).clm_comp (df (smooth_fderiv hΦ) y).hasFDerivAt
  have h2 : HasFDerivAt (fun y => (θ (Φ y)).comp (fderiv ℝ Φ y)) _ y := h1
  simp only [om, h2.fderiv]
  simp
  rw [symm2 hΦ y u v]; ring

lemma pull_sympl (hθ : IsSymplectic θ) (hΦ : ContDiff ℝ ∞ Φ) (hb : ∀ y, Function.Bijective (fderiv ℝ Φ y)) :
    IsSymplectic (fun y => (θ (Φ y)).comp (fderiv ℝ Φ y)) := by
  refine ⟨(hθ.1.comp hΦ).clm_comp (smooth_fderiv hΦ), fun y u hu => (hb y).1 ?_⟩
  rw [map_zero]
  refine hθ.2 (Φ y) _ fun v => ?_
  obtain ⟨w, rfl⟩ := (hb y).2 v
  rw [← om_pull hθ.1 hΦ]; exact hu w

lemma covariant [FiniteDimensional ℝ E] (hθ : IsSymplectic θ) (c : ℂ) (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ y, Function.Bijective (fderiv ℝ Φ y)) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {ψ : E → ℂ} (hψ : ContDiff ℝ ∞ ψ) (y : F) :
    Q c (fun y => (θ (Φ y)).comp (fderiv ℝ Φ y)) (f ∘ Φ) (ψ ∘ Φ) y = Q c θ f ψ (Φ y) := by
  obtain ⟨u, hu⟩ := (hb y).2 (ham θ f (Φ y))
  have h1 : ham (fun y => (θ (Φ y)).comp (fderiv ℝ Φ y)) (f ∘ Φ) y = u := by
    refine ham_eq (pull_sympl hθ hΦ hb) fun v => ?_
    rw [om_pull hθ.1 hΦ, hu, spec hθ, fderiv_comp y (df hf _) (df hΦ y)]
    rfl
  simp only [Q, h1, fderiv_comp y (df hψ _) (df hΦ y), ContinuousLinearMap.comp_apply, hu, Function.comp_apply]

end

lemma om_pdq (x u v : ℝ × ℝ) : om pdq x u v = u.2 * v.1 - v.2 * u.1 := by
  have h1 : HasFDerivAt pdq ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
  simp [om, h1.fderiv]

lemma pdq_sympl : IsSymplectic pdq := by
  refine ⟨((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff, fun x u h => ?_⟩
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  rw [om_pdq] at h1 h2
  ext <;> simp at h1 h2 ⊢ <;> assumption

lemma ham_q (x : ℝ × ℝ) : ham pdq Prod.fst x = (0, 1) := ham_eq pdq_sympl fun v => by rw [om_pdq, fderiv_fst]; simp

lemma ham_p (x : ℝ × ℝ) : ham pdq Prod.snd x = (-1, 0) := ham_eq pdq_sympl fun v => by rw [om_pdq, fderiv_snd]; simp

lemma plane (c : ℂ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (q p : ℝ) :
    Q c pdq Prod.fst (fun x => ψ x.1) (q, p) = c * q * ψ q ∧ Q c pdq Prod.snd (fun x => ψ x.1) (q, p) = -deriv ψ q := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => ψ x.1) _ (q, p) :=
    (df hψ q).hasFDerivAt.comp (q, p) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  constructor
  · rw [Q, ham_q, h1.fderiv]; simp [pdq]
  · rw [Q, ham_p, h1.fderiv]; simp [pdq]

end Prequant

open OMA.S_mo_342363_c2 Prequant in
theorem OMA.solution : type_of% @OMA.S_mo_342363_c2.main := by
  refine ⟨fun E _ _ _ θ hθ c => ⟨fun f hf => ⟨smooth_ham hθ hf, fun x u => ⟨fun h => (ham_eq hθ h).symm, ?_⟩⟩,
    fun f g hf hg => ⟨smooth_poisson hθ hf hg, poisson_anti hθ f g, ham_poisson hθ hf hg⟩,
    fun f g hf hg ψ hψ => dirac hθ c hf hg hψ, fun ψ => ?_, fun χ hχ => ⟨⟨hθ.1.add (smooth_fderiv hχ), fun x u hu => ?_⟩,
      fun f ψ hψ x => gauge hθ.1 c hχ f hψ x⟩,
    fun F _ _ Φ hΦ hb => ⟨pull_sympl hθ hΦ hb, fun f hf ψ hψ y => covariant hθ c hΦ hb hf hψ y⟩⟩,
    pdq_sympl, fun x => ?_, fun c ψ hψ q p => plane c hψ q p⟩
  · rintro rfl; exact spec hθ f x
  · ext x
    have h : ham θ (fun _ => 1) x = 0 := ham_eq hθ fun v => by simp [om]
    simp [Q, h]
  · exact hθ.2 x u fun v => by rw [← om_gauge hθ.1 hχ]; exact hu v
  · rw [poisson, ham_q, fderiv_snd]; simp
