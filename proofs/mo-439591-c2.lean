import OMAStatements.S_mo_439591_c2
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

open OMA.S_mo_439591_c2

variable {I : Type} [Fintype I]

private theorem sendStrip (T : (I → ℂ) ≃L[ℂ] (I → ℂ))
    (A B C D : (I → ℂ) → ℝ) (hc : ∀ y, C (T y) = B y) (hd : ∀ y, D (T y) = A y)
    (θ : ℝ) (x : I → ℂ) (r : ℝ) :
    allowed A B θ x r → allowed C D (1-θ) (T x) r := by
  rintro ⟨g,hθ,hcont,hder,⟨R,hR⟩,hl,hr⟩
  let rev := fun z : ℂ => 1-z
  have hs : Set.MapsTo rev strip strip := by
    rintro z ⟨u,v⟩
    simp only [strip,Set.mem_setOf_eq,rev,Complex.sub_re,Complex.one_re]
    constructor <;> linarith
  have hi : Set.MapsTo rev inside inside := by
    rintro z ⟨u,v⟩
    simp only [inside,Set.mem_setOf_eq,rev,Complex.sub_re,Complex.one_re]
    constructor <;> linarith
  have hdrev : Differentiable ℂ rev := (differentiable_const _).sub differentiable_id
  refine ⟨T ∘ g ∘ rev, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rev,hθ]
  · exact T.continuous.comp_continuousOn (hcont.comp hdrev.continuous.continuousOn hs)
  · exact T.differentiable.comp_differentiableOn (hder.comp hdrev.differentiableOn hi)
  · refine ⟨‖T.toContinuousLinearMap‖ * R, fun z hz => ?_⟩
    exact T.toContinuousLinearMap.le_opNorm_of_le (hR _ (hs hz))
  · intro z hz
    simp only [Function.comp_apply,hc]
    exact hr _ (by simp [rev,hz])
  · intro z hz
    simp only [Function.comp_apply,hd]
    exact hl _ (by simp [rev,hz])

private theorem transport (T : (I → ℂ) ≃L[ℂ] (I → ℂ))
    (A B C D : (I → ℂ) → ℝ) (hc : ∀ y, C (T y) = B y) (hd : ∀ y, D (T y) = A y)
    (θ : ℝ) (x : I → ℂ) :
    mix A B θ x = mix C D (1-θ) (T x) := by
  unfold mix
  apply congrArg sInf
  ext r
  refine ⟨sendStrip T A B C D hc hd θ x r, ?_⟩
  have hA (y) : A (T.symm y) = D y := by rw [← hd, T.apply_symm_apply]
  have hB (y) : B (T.symm y) = C y := by rw [← hc, T.apply_symm_apply]
  simpa using sendStrip T.symm C D A B hA hB (1-θ) (T x) r

theorem OMA.solution : type_of% @OMA.S_mo_439591_c2.main := by
  intro I _ F p q θ _ _ _ _
  have h (hp : ∀ y, lp 2 (F y) = lp 2 y) (x) :
      mix (lp 2) (lp q ∘ F) θ x = mix (lp q) (lp 2) (1-θ) (F x) :=
    transport F _ _ _ _ (fun _ => rfl) hp θ x
  refine ⟨fun hp => transport F _ _ _ _ (fun _ => rfl) hp θ, h, ?_⟩
  intro hp r _ hclass x
  rw [h hp, hclass]
