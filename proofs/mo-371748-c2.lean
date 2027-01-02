import OMAStatements.S_mo_371748_c2
import Mathlib

namespace K6Dbl

open OMA.S_mo_371748_c2

lemma conj_iff {G : Type} [Group G] (g x y : G) : (x = g * y * g⁻¹) ↔ (y = g⁻¹ * x * g) := by
  constructor
  · rintro rfl; group
  · rintro rfl; group

variable {k G V : Type} [CommRing k] [Group G] [Fintype G] [DecidableEq G]
  [AddCommGroup V] [Module k V]

/-- the sum `∑ x, act x g` -/
def rhoFun (A : DMod k G V) (g : G) : Module.End k V := ∑ x : G, A.act x g

lemma rho_mul (A : DMod k G V) (g h : G) :
    rhoFun A (g * h) = rhoFun A g * rhoFun A h := by
  unfold rhoFun
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp_rw [A.act_mul, conj_iff]
  rw [Finset.sum_ite_eq' Finset.univ (g⁻¹ * x * g)]
  simp

lemma rho_one (A : DMod k G V) : rhoFun A 1 = 1 := A.act_one

def rhoHom (A : DMod k G V) : G →* Module.End k V where
  toFun := rhoFun A
  map_one' := rho_one A
  map_mul' := rho_mul A

lemma P_mul' (A : DMod k G V) (x y : G) :
    A.act x 1 * A.act y 1 = if x = y then A.act x 1 else 0 := by
  rw [A.act_mul]; simp

lemma rho_P' (A : DMod k G V) (g y : G) :
    rhoFun A g * A.act y 1 = A.act (g * y * g⁻¹) 1 * rhoFun A g := by
  unfold rhoFun
  rw [Finset.sum_mul, Finset.mul_sum]
  simp [A.act_mul]

def toRep (A : DMod k G V) : ConjRep k G V where
  P x := A.act x 1
  ρ := rhoHom A
  P_mul := P_mul' A
  P_sum := A.act_one
  ρ_P := rho_P' A

def toDMod (R : ConjRep k G V) : DMod k G V where
  act x g := R.P x * R.ρ g
  act_mul x g y h := by
    calc R.P x * R.ρ g * (R.P y * R.ρ h)
        = R.P x * (R.ρ g * R.P y) * R.ρ h := by simp only [mul_assoc]
      _ = R.P x * R.P (g * y * g⁻¹) * (R.ρ g * R.ρ h) := by
          rw [R.ρ_P]; simp only [mul_assoc]
      _ = _ := by
          rw [R.P_mul, ← map_mul]
          by_cases hx : x = g * y * g⁻¹
          · simp [hx]
          · simp [hx]
  act_one := by
    simp only [map_one, mul_one]; exact R.P_sum

lemma act_recover (A : DMod k G V) (x g : G) :
    A.act x 1 * rhoFun A g = A.act x g := by
  unfold rhoFun
  rw [Finset.mul_sum]
  simp_rw [A.act_mul, one_mul, inv_one, mul_one]
  rw [Finset.sum_ite_eq Finset.univ x]
  simp

def equivDR : DMod k G V ≃ ConjRep k G V where
  toFun := toRep
  invFun := toDMod
  left_inv A := by
    rcases A with ⟨act, h1, h2⟩
    simp only [toDMod, toRep, rhoHom, MonoidHom.coe_mk, OneHom.coe_mk, DMod.mk.injEq]
    funext x g
    exact act_recover ⟨act, h1, h2⟩ x g
  right_inv R := by
    rcases R with ⟨P, ρ, h1, h2, h3⟩
    simp only [toDMod, toRep, ConjRep.mk.injEq]
    constructor
    · funext x; simp
    · ext g : 1
      simp only [rhoHom, MonoidHom.coe_mk, OneHom.coe_mk, rhoFun]
      rw [← Finset.sum_mul, h2, one_mul]

end K6Dbl

open OMA.S_mo_371748_c2 K6Dbl in
theorem OMA.solution : type_of% @OMA.S_mo_371748_c2.main := by
  intro k G _ _ _ _
  refine ⟨fun V _ _ => ⟨equivDR, fun A x => rfl, fun A g => rfl, fun A x g => ?_⟩, ?_⟩
  · exact (act_recover A x g).symm
  · intro V W _ _ _ _ A B f
    constructor
    · intro h
      refine ⟨fun x => h x 1, fun g => ?_⟩
      ext v
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun x _ => LinearMap.congr_fun (h x g) v
    · rintro ⟨hP, hρ⟩ x g
      have e1 := act_recover A x g
      have e2 := act_recover B x g
      unfold rhoFun at e1 e2
      rw [← e1, ← e2]
      change f ∘ₗ (A.act x 1 ∘ₗ ∑ y : G, A.act y g) = (B.act x 1 ∘ₗ ∑ y : G, B.act y g) ∘ₗ f
      rw [← LinearMap.comp_assoc, hP x, LinearMap.comp_assoc, hρ g, LinearMap.comp_assoc]
