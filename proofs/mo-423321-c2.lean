import OMAStatements.S_mo_423321_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_423321_c2

theorem OMA.solution : type_of% @OMA.S_mo_423321_c2.main := by
  intro m n _ _
  have arrows (P Q : Cover) : ∃! t, Arrow m n P Q t := by
    let a := (Q.y - Q.x) / (P.y - P.x)
    let b := Q.x - a * P.x
    let c := Q.l * a^m * a^n / P.l
    have hp := sub_ne_zero.mpr P.sep
    have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr Q.sep) hp
    have hc : c ≠ 0 := div_ne_zero
      (mul_ne_zero (mul_ne_zero Q.nz (pow_ne_zero _ ha)) (pow_ne_zero _ ha)) P.nz
    have ad : a * (P.y - P.x) = Q.y - Q.x := div_mul_cancel₀ _ hp
    have ax : a * P.x + b = Q.x := by unfold b; ring
    have ay : a * P.y + b = Q.y := by unfold b; linear_combination ad
    have cover (z : ℂ) : poly m n Q (a*z+b) = c * poly m n P z := by
      have cx : a*z+b-Q.x = a * (z - P.x) := by linear_combination ax
      have cy : a*z+b-Q.y = a * (z - P.y) := by linear_combination ay
      have cl : c * P.l = Q.l * a^m * a^n := div_mul_cancel₀ _ P.nz
      unfold poly
      rw [cx, cy, mul_pow, mul_pow]
      linear_combination - (z - P.x)^m * (z - P.y)^n * cl
    refine ⟨(a,b,c), ⟨ha, hc, ax, ay, cover⟩, ?_⟩
    rintro ⟨u,v,w⟩ ⟨_,_,hu,hv,hw⟩
    change u * P.x + v = Q.x at hu
    change u * P.y + v = Q.y at hv
    change ∀ z, poly m n Q (u*z+v) = w * poly m n P z at hw
    have ua : u = a := by
      apply mul_right_cancel₀ hp
      linear_combination hv - hu - ad
    subst u
    have vb : v = b := add_left_cancel (hu.trans ax.symm)
    subst v
    let z := 2 * P.y - P.x
    have zy : z - P.y = P.y - P.x := by unfold z; ring
    have zx : z - P.x = 2 * (P.y - P.x) := by unfold z; ring
    have hz : poly m n P z ≠ 0 := by
      rw [poly, zy, zx]
      exact mul_ne_zero (mul_ne_zero P.nz (pow_ne_zero _ (mul_ne_zero two_ne_zero hp)))
        (pow_ne_zero _ hp)
    have wc := mul_right_cancel₀ hz ((hw z).symm.trans (cover z))
    rw [wc]
  refine ⟨arrows, ?_⟩
  intro R _ rep full irred
  let P : Cover := ⟨0,1,1,one_ne_zero,one_ne_zero⟩
  obtain ⟨r,_,_⟩ := full P
  have rs (s : R) : s = r := by
    obtain ⟨t,ht,_⟩ := arrows (rep s) (rep r)
    exact irred s r t ht
  have aut : Nat.card {t // Arrow m n (rep r) (rep r) t} = 1 := by
    obtain ⟨t,ht,uniq⟩ := arrows (rep r) (rep r)
    exact Nat.card_eq_one_iff_exists.mpr ⟨⟨t,ht⟩,fun y => Subtype.ext (uniq _ y.prop)⟩
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) (fun s _ h => (h (rs s)).elim), aut]
  simp
