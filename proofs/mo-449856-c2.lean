import OMAStatements.S_mo_449856_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

open OMA.S_mo_449856_c2
noncomputable section
variable {I : Type}

private theorem prodW (j k : Deck I) : basisW j * basisW k = basisW (j+k) := by
  simp [basisW]

private theorem zeroW : basisW (0 : Deck I) = 1 := rfl

private def translateW (k : Deck I) : Chains I ≃+ Chains I where
  toFun u := u * basisW k
  invFun u := u * basisW (-k)
  left_inv u := by simp only [mul_assoc,prodW,add_neg_cancel,zeroW,mul_one]
  right_inv u := by simp only [mul_assoc,prodW,neg_add_cancel,zeroW,mul_one]
  map_add' u v := add_mul _ _ _

private theorem plus (u v : Deck I) : inc (u+v) = inc u + inc v := by
  ext i
  simp [inc]

private theorem minus (u v : Deck I) : inc (u-v) = inc u - inc v := by
  ext i
  simp [inc]

theorem OMA.solution : type_of% @OMA.S_mo_449856_c2.main := by
  intro I _ A B M E hm hi hl τ
  dsimp only
  have ht (x y : V I) (k : Deck I) :
      displacement (A x + inc (τ x)) (A y + inc (τ y)) (E k + (τ x - τ y)) =
        A (displacement x y k) := by
    rw [displacement,displacement,plus,minus,hi,map_add,map_sub]
    abel
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := A.surjective u
    obtain ⟨y,rfl⟩ := A.surjective v
    simpa [hl] using hm.1 x y
  · intro v hv
    obtain ⟨x,rfl⟩ := A.surjective v
    have hx : x ≠ 0 := fun h => hv (by rw [h,map_zero])
    simpa [hl] using hm.2 x hx
  · intro y
    exact ⟨A.symm y,τ (A.symm y),by simp⟩
  · intro x y k
    constructor
    · simp [action,ht,hl]
    · intro t
      simp [chord,ht,map_add,map_smul]
      abel
  · let D := AddMonoidAlgebra.mapDomainRingEquiv ℤ E
    let F := fun x y => D.toAddEquiv.trans (translateW (τ x - τ y))
    have eq (x y) (u : Chains I) : F x y u = D u * basisW (τ x - τ y) := rfl
    refine ⟨F,?_,?_,?_⟩
    · intro x y k
      have key : D (basisW k) = basisW (E k) := by
        exact AddMonoidAlgebra.mapDomainRingEquiv_single E 1 k
      rw [eq,key,prodW]
    · intro x
      rw [eq,map_one,sub_self,zeroW,one_mul]
    · intro x y z a b
      rw [eq,eq,eq,map_mul,mul_mul_mul_comm (D a) (basisW (τ x - τ y)),prodW]
      rw [show τ x - τ y + (τ y - τ z) = τ x - τ z by abel]

end
