import OMAStatements.S_mo_331332_c2
import Mathlib.Algebra.Ring.Hom.Defs

theorem OMA.solution : type_of% @OMA.S_mo_331332_c2.main := by
  intro M F I _ _ _ _ q r hq hr fin inf
  obtain ⟨_, p, hp, cp, hq⟩ := hq
  obtain ⟨onto, e, he, ce, hr⟩ := hr
  obtain ⟨a, b, hab, hba⟩ := inf
  obtain ⟨x, hx⟩ := onto a
  obtain ⟨y, hy⟩ := onto b
  have hxy : e * (x * y) = e := by
    have h : r (x * y) = r 1 := by rw [map_mul, hx, hy, hab, map_one]
    simpa only [mul_one] using (hr _ _).mp h
  let lift := fun z : M => e * z + (1 - e)
  have corner (z : M) : e * lift z = e * z := by
    dsimp [lift]
    rw [mul_add, ← mul_assoc, he, mul_sub, mul_one, he, sub_self, add_zero]
  have comp (z : M) : (1 - e) * lift z = 1 - e := by
    rw [sub_mul, one_mul, corner]
    exact add_sub_cancel_left _ _
  have unit : lift x * lift y = 1 := by
    change (e * x + (1 - e)) * lift y = 1
    rw [add_mul, comp, ce x, mul_assoc, corner, ← mul_assoc, ← ce x, mul_assoc, hxy]
    exact add_sub_cancel _ _
  have rev : q (lift y * lift x) = q 1 := by
    rw [map_mul, map_one]
    apply fin
    rw [← map_mul, unit, map_one]
  have qp : q p = 1 := by
    rw [← map_one q]
    exact (hq _ _).mpr (by rw [hp, mul_one])
  have rp : r p ≠ 1 := by
    intro h
    have key := congrArg r ((hq _ _).mp rev)
    have rx : r (lift x) = a := ((hr _ _).mpr (corner x)).trans hx
    have ry : r (lift y) = b := ((hr _ _).mpr (corner y)).trans hy
    apply hba
    simpa only [map_mul, map_one, h, one_mul, rx, ry] using key
  refine ⟨p, hp, cp, ?_, ?_, qp, rp⟩
  · intro h
    exact zero_ne_one ((map_zero q).symm.trans ((congrArg q h.symm).trans qp))
  · intro h
    exact rp ((congrArg r h).trans (map_one r))
