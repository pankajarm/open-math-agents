import OMAStatements.S_mo_482270_c2
import Mathlib.Data.Int.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.Rat
import Mathlib.Logic.ExistsUnique

theorem OMA.solution : type_of% @OMA.S_mo_482270_c2.main := by
  classical
  intro P G _ _ d f surj deg same mult
  let s (n : ℤ) := Classical.choose (surj n)
  have ds (n : ℤ) : d (s n) = n := Classical.choose_spec (surj n)
  let F := fun n => f (s n)
  have mul (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : F (a*b) = F a * F b := by
    calc
      _ = f (s a*s b) := same _ _ (by rw [ds]; exact mul_ne_zero ha hb) (by rw [ds,deg,ds,ds])
      _ = _ := mult _ _ (by rwa [ds]) (by rwa [ds])
  have one : F 1 = 1 := by
    have e := mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at e
    exact mul_left_cancel ((mul_one (F 1)).trans e).symm
  let g := fun q : ℚ => if q = 0 then (1 : G) else F q.num / F q.den
  have dn (q : ℚ) : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_nz
  have form (q : ℚ) (h : q ≠ 0) : g q = F q.num / F q.den := if_neg h
  refine ⟨g,⟨by simp [g],?_,?_⟩,?_⟩
  · intro x hx
    rw [form _ (Int.cast_ne_zero.mpr hx)]
    simp only [Rat.num_intCast,Rat.den_intCast,Nat.cast_one,one,div_one]
    exact same _ _ (by rwa [ds]) (ds _)
  · intro q r hq hr
    have qa := Rat.num_ne_zero.mpr hq
    have ra := Rat.num_ne_zero.mpr hr
    have qr := Rat.num_ne_zero.mpr (mul_ne_zero hq hr)
    rw [form _ (mul_ne_zero hq hr),form q hq,form r hr,div_mul_div_comm,
      div_eq_div_iff_mul_eq_mul,← mul _ _ (dn q) (dn r),← mul _ _ qa ra,
      ← mul _ _ qr (mul_ne_zero (dn q) (dn r)),← mul _ _ (mul_ne_zero qa ra) (dn _),
      ← mul_assoc,Rat.mul_num_den']
  · rintro h ⟨hz,he,hm⟩
    have ext (n : ℤ) (hn : n ≠ 0) : h n = F n := by
      have e := he (s n) (by rwa [ds])
      rwa [ds] at e
    funext q
    by_cases hq : q = 0
    · subst q
      simp [hz,g]
    rw [form _ hq,eq_div_iff_mul_eq',← ext _ (dn _),← ext _ (Rat.num_ne_zero.mpr hq),
      ← hm _ _ hq (Int.cast_ne_zero.mpr (dn _)),Int.cast_natCast]
    apply congrArg h
    exact (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q).symm
