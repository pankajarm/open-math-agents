import OMAStatements.S_mo_110563_c2
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Dual.Lemmas

open scoped TensorProduct

namespace SpinDescent

private lemma factors {H G M : Type} [Group H] [Group G] [Monoid M]
    (p : H →* G) (P : H →* M) (hp : Function.Surjective p)
    (hk : ∀ h, p h = 1 → P h = 1) :
    ∃! D : G →* M, ∀ h, D (p h) = P h := by
  have surj := hp
  choose s hs using hp
  have lift (h) : P (s (p h)) = P h := by
    have e := hk (h⁻¹ * s (p h)) (by rw [map_mul, map_inv, hs, inv_mul_cancel])
    calc
      _ = P (h * (h⁻¹ * s (p h))) := by rw [mul_inv_cancel_left]
      _ = _ := by rw [map_mul, e, mul_one]
  let D : G →* M :=
    { toFun := fun g => P (s g)
      map_one' := hk _ (hs 1)
      map_mul' := fun x y => by
        have a := lift (s x * s y)
        rwa [map_mul, hs, hs, map_mul] at a }
  refine ⟨D, lift, fun d hd => ?_⟩
  apply MonoidHom.ext
  intro g
  obtain ⟨h, rfl⟩ := surj g
  exact (hd h).trans (lift h).symm

end SpinDescent

open SpinDescent

theorem OMA.solution : type_of% @OMA.S_mo_110563_c2.main := by
  intro H G K V W _ _ _ _ _ _ _ _ _ _ p z ρ σ hp hk hz desc
  have pz : p z = 1 := (hk z).mpr (Or.inr rfl)
  have criterion : desc ↔ ρ z = -1 := by
    constructor
    · rintro ⟨D, hD, _⟩
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hw
      apply LinearMap.ext
      intro v
      have ht := hD z
      rw [pz, map_one, hz] at ht
      have h := DFunLike.congr_fun ht (v ⊗ₜ[K] w)
      let L := (TensorProduct.rid K V).toLinearMap.comp
        (TensorProduct.map (LinearMap.id : V →ₗ[K] V) φ)
      have hL (x : V) : L (x ⊗ₜ[K] w) = x := by simp [L, hφ]
      have hh := congrArg L h
      simp only [Module.End.one_apply, TensorProduct.map_tmul, LinearMap.neg_apply,
        TensorProduct.tmul_neg, map_neg, hL] at hh
      exact (neg_eq_iff_eq_neg.mp hh.symm)
    · intro hr
      let P : H →* Module.End K (V ⊗[K] W) :=
        { toFun := fun h => TensorProduct.map (ρ h) (σ h)
          map_one' := by rw [map_one, map_one, TensorProduct.map_one]
          map_mul' := fun x y => by rw [map_mul, map_mul, TensorProduct.map_mul] }
      apply factors p P hp
      intro h hh
      rcases (hk h).mp hh with rfl | rfl
      · exact map_one P
      · apply LinearMap.ext
        intro t
        change TensorProduct.map (ρ h) (σ h) t = t
        rw [hr, hz]
        induction t using TensorProduct.induction_on with
        | zero => exact map_zero _
        | tmul v w => simp [TensorProduct.tmul_neg, TensorProduct.neg_tmul]
        | add a b ha hb => rw [map_add, ha, hb]
  refine ⟨criterion, ?_⟩
  intro τ hτ hd
  have bad := criterion.mp hd
  rw [hτ, MonoidHom.comp_apply, pz, map_one] at bad
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h : (2 : K) • v = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact DFunLike.congr_fun bad v
  exact hv ((smul_eq_zero.mp h).resolve_left (by norm_num))
