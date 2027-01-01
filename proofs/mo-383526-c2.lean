import OMAStatements.S_mo_383526_c2
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.GroupTheory.FreeAbelianGroup

open OMA.S_mo_383526_c2 LaurentPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_383526_c2.main := by
  intro k B _ S det line mono comp lines A _ res loc d
  let wt := fun x : B => (det x).degree.unbotD 0
  have ses (x y w : B) (h : S x y w) : wt y = wt x + wt w := by
    obtain ⟨u,v,hu,hv,eq⟩ := comp x y w h
    obtain ⟨a,ha,rfl⟩ := Polynomial.isUnit_iff.mp hu
    obtain ⟨b,hb,rfl⟩ := Polynomial.isUnit_iff.mp hv
    obtain ⟨s,i,hs,hx⟩ := mono x
    obtain ⟨t,j,ht,hw⟩ := mono w
    rw [Polynomial.toLaurent_C, Polynomial.toLaurent_C, invert_C, hx, hw] at eq
    have norm : det y = C (a*b*(s*t)) * T (i+j) := by
      rw [eq, map_mul, map_mul, map_mul, T_add]
      rw [mul_mul_mul_comm (C s) (T i) (C t) (T j), ← mul_assoc]
    have hn := mul_ne_zero (mul_ne_zero ha.ne_zero hb.ne_zero) (mul_ne_zero hs ht)
    simp only [wt, norm, hx, hw, degree_C_mul_T _ _ hn, degree_C_mul_T _ _ hs,
      degree_C_mul_T _ _ ht, WithBot.unbotD_coe]
  let e : FreeAbelianGroup B →+ ℤ := FreeAbelianGroup.lift wt
  have hr : rel S ≤ e.ker := by
    rw [rel, AddSubgroup.closure_le]
    rintro z ⟨x,y,w,h,rfl⟩
    change e (FreeAbelianGroup.of y - (FreeAbelianGroup.of x + FreeAbelianGroup.of w)) = 0
    rw [map_sub, map_add]
    simp only [e, FreeAbelianGroup.lift_apply_of, ses x y w h, sub_self]
  let deg := QuotientAddGroup.lift (rel S) e hr
  have onLine (n : ℤ) : deg (cl S (line n)) = n := by
    change FreeAbelianGroup.lift wt (FreeAbelianGroup.of (line n)) = _
    rw [FreeAbelianGroup.lift_apply_of]
    simp only [wt, lines, degree_T, WithBot.unbotD_coe]
  have key (n : ℤ) : deg (d n) = n := by
    unfold d
    rw [map_sub, onLine, onLine, sub_zero]
  refine ⟨⟨deg,key⟩, Function.LeftInverse.injective (g := deg) key, ?_, ?_⟩
  · intro n
    unfold d
    rw [map_sub, loc, sub_self]
  · rintro ℓ h ⟨z,hz⟩
    have he := congrArg deg hz
    rw [key, map_nsmul, nsmul_eq_mul] at he
    have hd : (ℓ : ℤ) ∣ 1 := ⟨deg z,he⟩
    have := Nat.eq_one_of_dvd_one (show ℓ ∣ 1 from Int.natCast_dvd.mp hd)
    omega
