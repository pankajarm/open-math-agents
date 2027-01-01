import OMAStatements.S_mo_475232_c2
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_475232_c2.main := by
  intro K G H V W _ _ _ _ _ _ _ ρ σ χ ψ
  constructor
  · rintro ⟨L, hn, he⟩
    have test : ∃ v : V, ∃ w : W, L (v ⊗ₜ[K] w) ≠ 0 := by
      by_contra! h
      apply hn
      apply LinearMap.ext
      intro t
      change L t = 0
      induction t using TensorProduct.induction_on with
      | zero => exact map_zero L
      | tmul v w => exact h v w
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    obtain ⟨v, w, hw⟩ := test
    constructor
    · refine ⟨L.comp ((TensorProduct.mk K V W).flip w), ?_, ?_⟩
      · intro hh
        exact hw (DFunLike.congr_fun hh v)
      · intro g x
        change L ((ρ g x) ⊗ₜ[K] w) = χ g * L (x ⊗ₜ[K] w)
        simpa using he g 1 (x ⊗ₜ[K] w)
    · refine ⟨L.comp (TensorProduct.mk K V W v), ?_, ?_⟩
      · intro hh
        exact hw (DFunLike.congr_fun hh w)
      · intro h y
        change L (v ⊗ₜ[K] (σ h y)) = ψ h * L (v ⊗ₜ[K] y)
        simpa using he 1 h (v ⊗ₜ[K] y)
  · rintro ⟨⟨l, hl, el⟩, ⟨r, hr, er⟩⟩
    let F : V ⊗[K] W →ₗ[K] K := TensorProduct.lift (l.smulRight r)
    have eval (v : V) (w : W) : F (v ⊗ₜ[K] w) = l v * r w := rfl
    refine ⟨F, ?_, ?_⟩
    · intro hz
      apply hl
      apply LinearMap.ext
      intro v
      change l v = 0
      by_contra hv
      apply hr
      apply LinearMap.ext
      intro w
      have ha := eval v w
      rw [hz, LinearMap.zero_apply] at ha
      exact (mul_eq_zero.mp ha.symm).resolve_left hv
    · intro g h t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul v w =>
        rw [TensorProduct.map_tmul, eval, eval, el, er]
        ac_rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
