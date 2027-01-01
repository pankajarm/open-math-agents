import OMAStatements.S_mo_483813_c2
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

open OMA.S_mo_483813_c2 Finset

namespace CentralSigns

variable {K : Type} [Field K]

private lemma splitProduct {e : K} {T : K → K} {n : ℕ} {z : Fin n → K}
    (hT : Twist T e) (hz : (∏ i, z i) = 1) : (∏ i, T (z i)) = e^n := by
  obtain ⟨a, ha⟩ := hT
  have hn : (∏ i, z i) ≠ 0 := hz ▸ one_ne_zero
  calc
    _ = ∏ i, e * z i ^ a :=
      prod_congr rfl fun i hi => ha _ (prod_ne_zero_iff.mp hn i hi)
    _ = e^n := by rw [prod_mul_distrib, prod_const, card_fin, prod_pow, hz, one_pow, mul_one]

private lemma compute {f h : K} (other : K) {d : Data K} (hd : Valid f h d) :
    (∏ i, d.P (d.x i)) = f^2 ∧
    (∏ j, d.Q (d.y j)) = d.sign ∧
    root other d = (other * f^2 * -h) * d.coeff := by
  obtain ⟨hx, hy, hp, hq, hs, hc⟩ := hd
  have p := splitProduct hp hx
  have q := splitProduct hq hy
  rw [pow_succ d.sign 2, hs, one_mul] at q
  refine ⟨p,q,?_⟩
  rw [root, p, q, hc, mul_assoc (other * f^2)]

end CentralSigns

open CentralSigns

theorem OMA.solution : type_of% @OMA.S_mo_483813_c2.main := by
  intro K _ f h other hf hh ho d hd
  obtain ⟨p,q,r⟩ := compute other hd
  refine ⟨p,q,r,?_⟩
  intro d' hd'
  rw [r, (compute other hd').2.2]
  have hn := mul_ne_zero (mul_ne_zero ho (pow_ne_zero 2 hf)) (neg_ne_zero.mpr hh)
  exact ⟨fun he => mul_left_cancel₀ hn he, fun he => congrArg _ he⟩
