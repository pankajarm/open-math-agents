import OMAStatements.S_mo_439189_c2
import Mathlib

namespace MO439189C2

lemma decomp {M : Type} [AddCommGroup M] [Module ℂ M] (c : ℂ) (v : M) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
  congr 1
  exact (Complex.re_add_im c).symm

/-- An `ℝ`-linear map commuting with `I` is `ℂ`-linear. -/
noncomputable def toC {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (L : E →L[ℝ] F) (hL : ∀ v : E, L (Complex.I • v) = Complex.I • L v) : E →L[ℂ] F where
  toFun := L
  map_add' := L.map_add
  map_smul' := by
    intro c v
    have hc := decomp c v
    have hc' := decomp c (L v)
    simp only [RingHom.id_apply]
    rw [hc, hc', L.map_add, L.map_smul, L.map_smul, hL]
  cont := L.continuous

lemma cr {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (x : E) (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℂ f x ↔ ∀ v : E, fderiv ℝ f x (Complex.I • v) = Complex.I • fderiv ℝ f x v := by
  constructor
  · intro h v
    rw [h.fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.coe_restrictScalars']
    exact (fderiv ℂ f x).map_smul Complex.I v
  · intro h
    rw [differentiableAt_iff_restrictScalars ℝ hf]
    exact ⟨toC (fderiv ℝ f x) h, by ext v; rfl⟩

end MO439189C2

theorem OMA.solution : type_of% @OMA.S_mo_439189_c2.main := by
  refine ⟨fun E F _ _ _ _ f x hf => MO439189C2.cr f x hf, ?_⟩
  intro E _ _ G _ U act hU _ hd hJ g x hx
  have hdx : DifferentiableAt ℝ (act g) x := (hd g x hx).differentiableAt (hU.mem_nhds hx)
  exact ((MO439189C2.cr (act g) x hdx).2 (hJ g x hx)).differentiableWithinAt
