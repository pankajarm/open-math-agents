import OMAStatements.S_mo_407174_c2
import Mathlib.Data.Finset.Max

open OMA.S_mo_407174_c2 MvPolynomial

namespace IntegralRepresentatives

variable {K ι : Type} [Field K] (R : ValuationSubring K)

private lemma unique {x : ι → K} {y z : ι → R}
    (hy : normalized R x y) (hz : normalized R x z) :
    ∃ u : Rˣ, ∀ i, z i = (u : R) * y i := by
  obtain ⟨⟨k,hk⟩,a,_,ha⟩ := hy
  obtain ⟨⟨l,hl⟩,b,hb0,hb⟩ := hz
  have xa : x k = a := by rw [← ha k,hk,map_one,one_mul]
  have xb : x l = b := by rw [← hb l,hl,map_one,one_mul]
  have hab : R.valuation a = R.valuation b := by
    exact le_antisymm ((R.valuation_le_iff a b).mpr ⟨z k,(hb k).trans xa⟩)
      ((R.valuation_le_iff b a).mpr ⟨y l,(ha l).trans xb⟩)
  obtain ⟨u,hu⟩ := (R.valuation_eq_iff a b).mp hab
  change R.subtype u.val * b = a at hu
  refine ⟨u,fun i => ?_⟩
  apply R.subtype_injective
  rw [map_mul]
  apply mul_right_cancel₀ hb0
  rw [hb, mul_comm (R.subtype u.val),mul_assoc,hu,ha]

end IntegralRepresentatives

theorem OMA.solution : type_of% @OMA.S_mo_407174_c2.main := by
  intro K ι J _ _ R F x cone hx hF
  have ex : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := ex
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun l => R.valuation (x l)) ⟨i,Finset.mem_univ _⟩
  have hcoord (l) : ∃ a : R, R.subtype a * x k = x l :=
    (R.valuation_le_iff _ _).mp (hk l (Finset.mem_univ _))
  choose y hy using hcoord
  have nz : x k ≠ 0 := by
    intro h
    exact hi (by rw [← hy i,h,mul_zero])
  have yk : y k = 1 := by
    apply R.subtype_injective
    apply mul_right_cancel₀ nz
    rw [hy,map_one,one_mul]
  have scale : R.subtype ∘ y = fun l => (x k)⁻¹ * x l := by
    funext l
    apply mul_left_cancel₀ nz
    rw [mul_inv_cancel_left₀ nz,mul_comm]; exact hy l
  have hFy (j) : eval y (F j) = 0 := by
    apply R.subtype_injective
    rw [eval₂_comp,map_zero,scale]
    exact cone x _ (inv_ne_zero nz) hF j
  have norm : normalized R x y := ⟨⟨k,yk⟩,x k,nz,hy⟩
  refine ⟨⟨y,norm,hFy,fun _ => IntegralRepresentatives.unique R norm⟩,?_⟩
  intro Objects Models obj generic semistable same family
  obtain ⟨m,hm,he⟩ := family y norm.1 hFy
  rw [scale,same _ _ (inv_ne_zero nz)] at he
  exact ⟨m,hm,he⟩
