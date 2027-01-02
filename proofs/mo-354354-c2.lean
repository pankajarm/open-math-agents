import OMAStatements.S_mo_354354_c2
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_354354_c2

theorem OMA.solution : type_of% @OMA.S_mo_354354_c2.main := by
  intro G H A _ _ _ p ρ onto tor tf oneρ _
  constructor
  · intro a
    refine ⟨?_,fun h k => h (p k)⟩
    intro h g
    obtain ⟨k,rfl⟩ := onto g
    exact h k
  intro z coc
  have one : z 1 = 0 := by
    have e := coc 1 1
    rw [one_mul,map_one,oneρ] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have vanish (h : H) (hh : p h = 1) : z h = 0 := by
    obtain ⟨n,hn,t⟩ := tor h hh
    have powers (m : Nat) : z (h^m) = m • z h := by
      induction m with
      | zero => rw [pow_zero,one,zero_smul]
      | succ m ih =>
        rw [pow_succ,coc,map_pow,hh,one_pow,oneρ,ih,succ_nsmul]
    apply tf n _ hn
    rw [← powers,t,one]
  have same (a b : H) (e : p a = p b) : z a = z b := by
    have ht : p (a⁻¹*b) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
    have h := coc a (a⁻¹*b)
    rw [mul_inv_cancel_left,vanish _ ht,map_zero,add_zero] at h
    exact h.symm
  let c (g : G) := z (Classical.choose (onto g))
  have hc (h : H) : c (p h) = z h := same _ _ (Classical.choose_spec (onto (p h)))
  refine ⟨c,⟨?_,hc,?_⟩,?_⟩
  · intro g k
    obtain ⟨a,rfl⟩ := onto g
    obtain ⟨b,rfl⟩ := onto k
    rw [← map_mul,hc,hc,hc,coc]
  · intro a
    constructor
    · intro h g
      obtain ⟨x,rfl⟩ := onto g
      rw [hc,h]
    · intro h x
      rw [← hc,h]
  · intro d hd
    funext g
    obtain ⟨x,rfl⟩ := onto g
    rw [hd.2.1,hc]
