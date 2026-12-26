import OMAStatements.S_mo_151345
import Mathlib

open Polynomial OMA.S_mo_151345

namespace OMA_H_S

theorem part1 (X V : Type) [MulAction ℂˣ X] [AddCommGroup V] [Module ℂ V]
      (ev : X → V →ₗ[ℂ] ℂ) (D : V →ₗ[ℂ] V)
      (sep : ∀ f, (∀ x, ev x f=0) → f=0) (gen : generates ev D) (μ : ℂ) :
      Disjoint (LinearMap.ker (boundary D μ)) (LinearMap.range (boundary D μ)) ∧
        ((∀ n : ℤ, μ ≠ (n : ℂ)) → LinearMap.ker (boundary D μ) = ⊥) := by
  have madd : ∀ s t : ℂ, mult (s + t) = mult s * mult t := by
    intro s t
    apply Units.ext
    simp [mult, Complex.exp_add]
  have mper : mult (2 * Real.pi * Complex.I) = 1 := by
    apply Units.ext
    simp [mult, Complex.exp_two_pi_mul_I]
  have m0 : mult 0 = 1 := by
    apply Units.ext
    simp [mult]
  have der : ∀ (x : X) (f : V) (t : ℂ),
      HasDerivAt (fun s => ev (mult s • x) f) (ev (mult t • x) (D f)) t := by
    intro x f t
    have h := gen (mult t • x) f
    have h' : HasDerivAt (fun s => ev (mult s • (mult t • x)) f) (ev (mult t • x) (D f)) (t - t) := by
      rw [sub_self]; exact h
    have h2 := h'.comp_sub_const t t
    have e : (fun s => ev (mult s • x) f) = fun s => ev (mult (s - t) • (mult t • x)) f := by
      funext s
      rw [smul_smul, ← madd, sub_add_cancel]
    rw [e]; exact h2
  have const : ∀ (g : ℂ → ℂ), (∀ t, HasDerivAt g 0 t) → ∀ t, g t = g 0 := by
    intro g hg t
    exact is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have expd : ∀ t : ℂ, HasDerivAt (fun s => Complex.exp (-(μ * s))) (Complex.exp (-(μ * t)) * (-μ)) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul μ).neg).cexp
    simpa using this
  have eig : ∀ (x : X) (f : V), D f = μ • f → ∀ t,
      ev (mult t • x) f * Complex.exp (-(μ * t)) = ev x f := by
    intro x f hf t
    have hd : ∀ s, HasDerivAt (fun s => ev (mult s • x) f * Complex.exp (-(μ * s))) 0 s := by
      intro s
      have h := (der x f s).mul (expd s)
      refine h.congr_deriv ?_
      rw [hf, map_smul, smul_eq_mul]; ring
    have := const _ hd t
    simpa [m0] using this
  have ker : ∀ f, f ∈ LinearMap.ker (boundary D μ) → D f = μ • f := by
    intro f hf
    simpa [boundary, sub_eq_zero] using hf
  have per : ∀ (x : X) (f : V), D f = μ • f →
      ev x f * Complex.exp (-(μ * (2 * Real.pi * Complex.I))) = ev x f := by
    intro x f hf
    have := eig x f hf (2 * Real.pi * Complex.I)
    rwa [mper, one_smul] at this
  constructor
  · rw [Submodule.disjoint_def]
    rintro f hf ⟨g, hg⟩
    have hf' := ker f hf
    have hg' : D g = f + μ • g := by
      have : D g - μ • g = f := by simpa [boundary] using hg
      rw [← this]; abel
    apply sep
    intro x
    by_contra h0
    have hd : ∀ s, HasDerivAt (fun s => ev (mult s • x) g * Complex.exp (-(μ * s)) - ev x f * s) 0 s := by
      intro s
      have h := ((der x g s).mul (expd s)).sub ((hasDerivAt_id s).const_mul (ev x f))
      refine h.congr_deriv ?_
      rw [hg', map_add, map_smul, smul_eq_mul, ← eig x f hf' s]; ring
    have := const _ hd (2 * Real.pi * Complex.I)
    simp only [mper, m0, one_smul, mul_zero, neg_zero, Complex.exp_zero, mul_one, sub_zero] at this
    have e1 : Complex.exp (-(μ * (2 * Real.pi * Complex.I))) = 1 := by
      have := per x f hf'
      exact mul_left_cancel₀ h0 (this.trans (mul_one _).symm)
    rw [e1, mul_one, sub_eq_self] at this
    exact (mul_ne_zero h0 Complex.two_pi_I_ne_zero) this
  · intro hμ
    rw [Submodule.eq_bot_iff]
    intro f hf
    apply sep
    intro x
    by_contra h0
    have e1 : Complex.exp (-(μ * (2 * Real.pi * Complex.I))) = 1 :=
      mul_left_cancel₀ h0 ((per x f (ker f hf)).trans (mul_one _).symm)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e1
    apply hμ (-n)
    have : (-μ) * (2 * Real.pi * Complex.I) = (n:ℂ) * (2 * Real.pi * Complex.I) := by
      rw [← hn]; ring
    have := mul_right_cancel₀ Complex.two_pi_I_ne_zero this
    push_cast
    rw [← this, neg_neg]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_151345.main := by
  have h1 : (1 : ℂ[X]) ∈ LinearMap.ker (boundary derivative 0) ⊓ LinearMap.range (boundary derivative 0) := by
    refine ⟨?_, ⟨X, ?_⟩⟩
    · simp [boundary]
    · simp [boundary]
  refine ⟨fun X V _ _ _ ev D s g μ => OMA_H_S.part1 X V ev D s g μ, h1, ?_⟩
  rintro ⟨A, hA⟩
  have h := (@OMA_H_S.part1 ℂ ℂ[X] A _ _ (fun x : ℂ => (aeval x).toLinearMap) derivative
    (fun f hf => Polynomial.funext (fun x => by simpa [Polynomial.coe_aeval_eq_eval] using hf x)) hA 0).1
  exact one_ne_zero (Submodule.disjoint_def.1 h 1 h1.1 h1.2)
