import OMAStatements.S_mo_331556_c2
import Mathlib

namespace K331556
open OMA.S_mo_331556_c2

lemma one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (F : ℝ → E → E) (g : E → E) (hu : ODEUnique X) (hF : IsFlow X F)
    (hg : Differentiable ℝ g) :
    (∀ t x, F t (g x) = g (F t x)) ↔ ∀ x, fderiv ℝ g x (X x) = X (g x) := by
  have key : ∀ x t, HasDerivAt (fun t => g (F t x)) (fderiv ℝ g (F t x) (X (F t x))) t := fun x t =>
    (hg (F t x)).hasFDerivAt.comp_hasDerivAt t ((hF x).2 t)
  constructor
  · intro h x
    have h1 := key x 0
    have h2 := (hF (g x)).2 0
    have e : (fun t => F t (g x)) = fun t => g (F t x) := funext fun t => h t x
    simp only [e] at h2
    have h3 := h1.unique h2
    simpa [(hF x).1, (hF (g x)).1] using h3
  · intro h t x
    have := hu (fun t => F t (g x)) (fun t => g (F t x)) (hF (g x)).2
      (fun t => by have := key x t; rwa [h] at this) (by simp [(hF x).1, (hF (g x)).1])
    exact congrFun this t

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma dexp (A : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t :=
  hasDerivAt_exp_smul_const' A t

lemma expadd (A : E →L[ℝ] E) (s h : ℝ) :
    NormedSpace.exp ((h + s) • A) = NormedSpace.exp (h • A) * NormedSpace.exp (s • A) := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left h).smul_right s)

lemma expneg (A : E →L[ℝ] E) (s : ℝ) (v : E) :
    NormedSpace.exp ((-s) • A) (NormedSpace.exp (s • A) v) = v := by
  have := expadd A s (-s)
  rw [neg_add_cancel, zero_smul, NormedSpace.exp_zero] at this
  simpa using (DFunLike.congr_fun this v).symm

/-- linear flows are the exponential -/
lemma flow_lin (A : E →L[ℝ] E) (G : ℝ → E → E) (hG : IsFlow (fun x => A x) G) (s : ℝ) (x : E) :
    G s x = NormedSpace.exp (s • A) x := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) (G (-u) x)) 0 u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => G (-u) x) (-(A (G (-u) x))) u := by
      have := ((hG x).2 (-u)).scomp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using this
    have h2 := (hasDerivAt_exp_smul_const A u).clm_apply h1
    simpa using h2
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv)
    (-s) 0
  simp only [neg_neg, neg_zero, zero_smul, NormedSpace.exp_zero, (hG x).1] at hc
  have h3 := expneg A (-s) (G s x)
  rw [hc] at h3
  simpa using h3.symm

lemma inv (X : E → E) (A : E →L[ℝ] E) (h : BracketZero X A) (s : ℝ) (x : E) :
    X (NormedSpace.exp (s • A) x) = NormedSpace.exp (s • A) (X x) := by
  have hX : ∀ s : ℝ, HasDerivAt (fun s : ℝ => X (NormedSpace.exp (s • A) x))
      (A (X (NormedSpace.exp (s • A) x))) s := by
    intro s
    have h0 := h (NormedSpace.exp (s • A) x)
    have h0' : HasDerivAt (fun r : ℝ => X (NormedSpace.exp (r • A) (NormedSpace.exp (s • A) x)))
      (A (X (NormedSpace.exp (s • A) x))) (s - s) := by rwa [sub_self]
    have h1 := h0'.comp_sub_const s s
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    have := expadd A s (r - s)
    rw [sub_add_cancel] at this
    simp [this]
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • A)
      (X (NormedSpace.exp (u • A) x))) 0 u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • A))
        (-(NormedSpace.exp ((-u) • A) * A)) u := by
      have := (hasDerivAt_exp_smul_const A (-u)).scomp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using this
    have h2 := h1.clm_apply (hX u)
    simpa using h2
  have hc := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) s 0
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hc
  have h3 := expneg A (-s) (X (NormedSpace.exp (s • A) x))
  rw [hc] at h3
  simpa using h3.symm
end

noncomputable def XX (p : ℝ × ℝ) : ℝ × ℝ := (0, Real.sqrt |p.1|)

noncomputable def AA : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma AA_apply (p : ℝ × ℝ) : AA p = (0, p.1) := by simp [AA]

lemma fst_const (γ : ℝ → ℝ × ℝ) (γ' : ℝ → ℝ × ℝ) (h : ∀ t, HasDerivAt γ (γ' t) t)
    (h0 : ∀ t, (γ' t).1 = 0) (t : ℝ) : (γ t).1 = (γ 0).1 := by
  have hd : ∀ t, HasDerivAt (fun t => (γ t).1) 0 t := fun t => by
    have := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (h t)
    simpa [h0, Function.comp_def] using this
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0

lemma exA : ∃ (X : ℝ × ℝ → ℝ × ℝ) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (F : ℝ → ℝ × ℝ → ℝ × ℝ),
      Continuous X ∧ (¬ ∃ K, LipschitzWith K X) ∧ ODEUnique X ∧ IsFlow X F ∧ A ≠ 0 ∧ BracketZero X A := by
  refine ⟨XX, AA, fun t p => (p.1, p.2 + t * Real.sqrt |p.1|), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold XX; fun_prop
  · rintro ⟨K, hK⟩
    have hp : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h := hK.dist_le_mul ((1 / ((K : ℝ) + 1)) ^ 2, 0) (0, 0)
    have e : Real.sqrt |(1 / ((K : ℝ) + 1)) ^ 2| = 1 / ((K : ℝ) + 1) := by
      rw [abs_of_nonneg (by positivity), Real.sqrt_sq (by positivity)]
    simp only [XX, e, Prod.dist_eq, dist_self, Real.dist_eq, abs_zero, Real.sqrt_zero, sub_zero] at h
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / ((K : ℝ) + 1)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 / ((K : ℝ) + 1)) ^ 2),
      max_eq_right (by positivity), max_eq_left (by positivity)] at h
    have h2 : 1 / ((K : ℝ) + 1) * ((K : ℝ) + 1) = 1 := by field_simp
    have h3 : 0 < 1 / ((K : ℝ) + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  · intro γ δ hγ hδ h0
    have hg := fst_const γ _ hγ (fun t => rfl)
    have hd := fst_const δ _ hδ (fun t => rfl)
    have : ∀ t, HasDerivAt (fun t => γ t - δ t) 0 t := fun t => by
      have := (hγ t).sub (hδ t)
      have e : XX (γ t) - XX (δ t) = 0 := by simp [XX, hg t, hd t, h0]
      rw [e] at this
      exact this
    have hc := fun t => is_const_of_deriv_eq_zero (fun u => (this u).differentiableAt)
      (fun u => (this u).deriv) t 0
    funext t
    have := hc t
    simp only [h0, sub_self] at this
    exact sub_eq_zero.mp this
  · intro p
    refine ⟨by simp, fun t => ?_⟩
    have h1 : HasDerivAt (fun t : ℝ => p.2 + t * Real.sqrt |p.1|) (Real.sqrt |p.1|) t := by
      simpa using ((hasDerivAt_id t).mul_const (Real.sqrt |p.1|)).const_add p.2
    exact (hasDerivAt_const t p.1).prodMk h1
  · intro h
    have := DFunLike.congr_fun h (1, 0)
    simp [AA_apply] at this
  · intro p
    have hf := fst_const (fun s : ℝ => NormedSpace.exp (s • AA) p)
      (fun s => AA (NormedSpace.exp (s • AA) p))
      (fun s => by simpa using (dexp AA s).clm_apply (hasDerivAt_const s p))
      (fun s => by simp [AA_apply])
    have e : (fun s : ℝ => XX (NormedSpace.exp (s • AA) p)) = fun _ => XX p := by
      funext s
      have := hf s
      simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at this
      simp only [XX, this]
    rw [e, AA_apply]
    exact hasDerivAt_const _ _

end K331556

theorem OMA.solution : type_of% @OMA.S_mo_331556_c2.main := by
  refine ⟨?_, ?_, K331556.exA⟩
  · intro E _ _ _ X Y F G hu hF _ hd
    exact ⟨fun h s => (K331556.one X F (G s) hu hF (hd s)).1 (h s),
      fun h s => (K331556.one X F (G s) hu hF (hd s)).2 (h s)⟩
  · intro E _ _ _ X A F G hu hF hG hb s
    have e : G s = fun x => NormedSpace.exp (s • A) x := funext (K331556.flow_lin A G hG s)
    rw [e]
    refine (K331556.one X F _ hu hF (NormedSpace.exp (s • A)).differentiable).2 fun x => ?_
    rw [ContinuousLinearMap.fderiv]
    exact (K331556.inv X A hb s x).symm
