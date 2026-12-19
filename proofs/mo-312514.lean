import OMAStatements.S_mo_312514
import Mathlib
-- Credit: @pankajarm
open Polynomial

namespace OMA.X286W2B

variable {K : Type} [Field K]

theorem divroot (P : K[X]) (r : K) (h : P.IsRoot r) :
    (X - C r) * (P /ₘ (X - C r)) = P ∧ (P /ₘ (X - C r)).eval r = P.derivative.eval r := by
  have hm := mul_divByMonic_eq_iff_isRoot.2 h
  refine ⟨hm, ?_⟩
  conv_rhs => rw [← hm]
  simp [derivative_mul]

theorem order1 (P : K[X]) (r : K) (h : P.derivative.eval r ≠ 0) :
    OMA.S_mo_312514.orderAt P r 1 := by
  have hr : (P - C (P.eval r)).IsRoot r := by simp
  obtain ⟨h1, h2⟩ := divroot _ r hr
  refine ⟨_, by rw [pow_one, h1], ?_⟩
  rw [h2]; simpa using h

theorem geomfac (Y : K[X]) (c : K) (n : ℕ) :
    Y ^ n - C c ^ n = (Y - C c) * ∑ i ∈ Finset.range n, Y ^ i * C c ^ (n - 1 - i) := by
  rw [mul_comm, geom_sum₂_mul]

theorem geomfac_eval (Y : K[X]) (c r : K) (n : ℕ) (hY : Y.eval r = c) :
    (∑ i ∈ Finset.range n, Y ^ i * C c ^ (n - 1 - i)).eval r = n * c ^ (n - 1) := by
  rw [eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_C, hY]
  exact geom_sum₂_self c n

theorem coord_inj (a c d : K) (ha : a ≠ 1) (hc : c ≠ 1) (hd : d ≠ 1)
    (h : OMA.S_mo_312514.coord a c = OMA.S_mo_312514.coord a d) : c = d := by
  unfold OMA.S_mo_312514.coord at h
  have hc' : c - 1 ≠ 0 := sub_ne_zero.2 hc
  have hd' : d - 1 ≠ 0 := sub_ne_zero.2 hd
  rw [div_eq_div_iff hc' hd'] at h
  have : (1 - a) * (d - c) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (sub_eq_zero.1 h1).symm ha
  · exact (sub_eq_zero.1 h1).symm

theorem Hderiv (n : ℕ) (b r : K) :
    (OMA.S_mo_312514.branchPoly n b).derivative.eval r
      = n * (r ^ n + b) ^ (n - 1) * (n * r ^ (n - 1)) := by
  unfold OMA.S_mo_312514.branchPoly
  simp [derivative_pow]

theorem Hderiv_ne [CharZero K] (n : ℕ) (hn : 1 ≤ n) (b r : K) (h0 : r ≠ 0) (hb : r ^ n + b ≠ 0) :
    (OMA.S_mo_312514.branchPoly n b).derivative.eval r ≠ 0 := by
  rw [Hderiv]
  have : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact mul_ne_zero (mul_ne_zero this (pow_ne_zero _ hb)) (mul_ne_zero this (pow_ne_zero _ h0))

theorem Heval (n : ℕ) (b r : K) :
    (OMA.S_mo_312514.branchPoly n b).eval r = (r ^ n + b) ^ n := by
  simp [OMA.S_mo_312514.branchPoly]

theorem coord_ne_zero (a d : K) (hd : d ≠ 1) (hda : d ≠ a) :
    OMA.S_mo_312514.coord a d ≠ 0 := by
  unfold OMA.S_mo_312514.coord
  exact div_ne_zero (sub_ne_zero.2 hda) (sub_ne_zero.2 hd)

theorem x_eq_d (n : ℕ) (a b d x : K) (ha : a ≠ 1) (hd : d ≠ 1)
    (hb : b ^ n = OMA.S_mo_312514.coord a d) (h : b ^ n * (x - 1) = x - a) : x = d := by
  rw [hb] at h
  unfold OMA.S_mo_312514.coord at h
  have hd' : d - 1 ≠ 0 := sub_ne_zero.2 hd
  field_simp at h
  have : (1 - a) * (x - d) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd (sub_eq_zero.1 h1).symm ha
  · exact sub_eq_zero.1 h1

theorem clauseA [CharZero K] [DecidableEq K] (n : ℕ) (hn : 1 ≤ n) (a b d : K) (ha : a ≠ 1) (hd : d ≠ 1)
    (hda : d ≠ a) (hdn : d ^ n = 1) (han : a ^ n = 1) (hb : b ^ n = OMA.S_mo_312514.coord a d) (r : K) :
    ∃ e, OMA.S_mo_312514.orderAt (OMA.S_mo_312514.branchPoly n b) r e ∧
    (e = 1 ∨ (e = n ∧ ((OMA.S_mo_312514.branchPoly n b).eval r = 0 ∨
       (OMA.S_mo_312514.branchPoly n b).eval r = OMA.S_mo_312514.coord a d))) ∧
    ∀ x y : K, x^n + y^n = 1 → (OMA.S_mo_312514.branchPoly n b).eval r * (x-1) = x-a →
      e / Nat.gcd e (if y = 0 then n else 1) = 1 := by
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hb
    exact coord_ne_zero a d hd hda hb.symm
  have hnK : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hnn : n / Nat.gcd n n = 1 := by rw [Nat.gcd_self, Nat.div_self (by omega)]
  by_cases hr0 : r = 0
  · subst hr0
    have hev : (OMA.S_mo_312514.branchPoly n b).eval 0 = b ^ n := by
      rw [Heval, zero_pow (by omega), zero_add]
    refine ⟨n, ⟨∑ i ∈ Finset.range n, (X ^ n + C b) ^ i * C b ^ (n - 1 - i), ?_, ?_⟩,
      Or.inr ⟨rfl, Or.inr (hev.trans hb)⟩, ?_⟩
    · rw [hev, C_pow]
      unfold OMA.S_mo_312514.branchPoly
      rw [geomfac]
      simp
    · rw [geomfac_eval _ b 0 n (by simp [zero_pow (show n ≠ 0 by omega)])]
      exact mul_ne_zero hnK (pow_ne_zero _ hb0)
    · intro x y hxy hx
      rw [hev] at hx
      have := x_eq_d n a b d x ha hd hb hx
      subst this
      have hy : y = 0 := by
        have : y ^ n = 0 := by rw [hdn] at hxy; linear_combination hxy
        exact pow_eq_zero_iff (by omega) |>.1 this
      rw [if_pos hy]; exact hnn
  by_cases hrb : r ^ n + b = 0
  · have hev : (OMA.S_mo_312514.branchPoly n b).eval r = 0 := by
      rw [Heval, hrb, zero_pow (by omega)]
    have hfac : X ^ n + C b = (X - C r) * ∑ i ∈ Finset.range n, X ^ i * C r ^ (n - 1 - i) := by
      have hb' : C b = -(C r) ^ n := by
        rw [← C_pow, ← C_neg]; congr 1; linear_combination hrb
      rw [hb', ← sub_eq_add_neg, geomfac]
    refine ⟨n, ⟨(∑ i ∈ Finset.range n, X ^ i * C r ^ (n - 1 - i)) ^ n, ?_, ?_⟩,
      Or.inr ⟨rfl, Or.inl hev⟩, ?_⟩
    · rw [hev, C_0, sub_zero]
      unfold OMA.S_mo_312514.branchPoly
      rw [hfac, mul_pow]
    · rw [eval_pow, geomfac_eval _ r r n (by simp)]
      exact pow_ne_zero _ (mul_ne_zero hnK (pow_ne_zero _ hr0))
    · intro x y hxy hx
      rw [hev, zero_mul] at hx
      have hxa : x = a := (sub_eq_zero.1 hx.symm)
      subst hxa
      have hy : y = 0 := by
        have : y ^ n = 0 := by rw [han] at hxy; linear_combination hxy
        exact pow_eq_zero_iff (by omega) |>.1 this
      rw [if_pos hy]; exact hnn
  · refine ⟨1, order1 _ _ (Hderiv_ne n hn b r hr0 hrb), Or.inl rfl, ?_⟩
    intro x y _ _
    simp

theorem clauseB (n : ℕ) (hn : 1 ≤ n) (a b : K) (ha : a ≠ 1) (s t : K) (hst : s ≠ 0 ∨ t ≠ 0) :
    ((s^n + b*t^n)^n ≠ 0 ∨ t^(n*n) ≠ 0) ∧
    (∀ x y : K, x^n + y^n = 1 → (s^n + b*t^n)^n * (x-1) = t^(n*n) * (x-a) →
      (t = 0 ↔ x = 1 ∧ y = 0)) := by
  have hn0 : n ≠ 0 := by omega
  have hnn0 : n * n ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · by_cases ht : t = 0
    · left
      rw [ht, zero_pow hn0, mul_zero, add_zero]
      exact pow_ne_zero _ (pow_ne_zero _ (hst.resolve_right (not_not.2 ht)))
    · exact Or.inr (pow_ne_zero _ ht)
  · intro x y hxy h
    constructor
    · intro ht
      have hs : s ≠ 0 := hst.resolve_right (not_not.2 ht)
      rw [ht, zero_pow hn0, mul_zero, add_zero, zero_pow hnn0, zero_mul] at h
      have hx : x = 1 := by
        rcases mul_eq_zero.1 h with h1 | h1
        · exact absurd h1 (pow_ne_zero _ (pow_ne_zero _ hs))
        · exact sub_eq_zero.1 h1
      subst hx
      refine ⟨rfl, ?_⟩
      have : y ^ n = 0 := by rw [one_pow] at hxy; linear_combination hxy
      exact pow_eq_zero_iff hn0 |>.1 this
    · rintro ⟨rfl, rfl⟩
      rw [sub_self, mul_zero] at h
      rcases mul_eq_zero.1 h.symm with h1 | h1
      · exact pow_eq_zero_iff hnn0 |>.1 h1
      · exact absurd (sub_eq_zero.1 h1).symm ha

theorem clauseE [CharZero K] [IsAlgClosed K] (n : ℕ) (hn : 1 ≤ n) (a b d c : K)
    (ha : a ≠ 1) (hd : d ≠ 1) (hc : c ≠ 1) (hca : c ≠ a) (hcd : c ≠ d) (hcn : c ^ n = 1)
    (hb : b ^ n = OMA.S_mo_312514.coord a d) :
    ∃ (r : K) (U : K[X]), (OMA.S_mo_312514.branchPoly n b - 1) ^ n
      - (OMA.S_mo_312514.branchPoly n b - C a) ^ n = (X - C r) * U ∧ U.eval r ≠ 0 := by
  have hn0 : n ≠ 0 := by omega
  set h0 := OMA.S_mo_312514.coord a c with hh0
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq h0 (show 0 < n by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (w - b) (show 0 < n by omega)
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.2 hc
  have hrel : h0 - a = c * (h0 - 1) := by
    rw [hh0]; unfold OMA.S_mo_312514.coord; field_simp; ring
  have hh1 : h0 - 1 ≠ 0 := by
    rw [hh0]; unfold OMA.S_mo_312514.coord
    rw [div_sub_one hc1]
    refine div_ne_zero ?_ hc1
    intro h; apply ha; linear_combination -h
  have hHr : (OMA.S_mo_312514.branchPoly n b).eval r = h0 := by
    rw [Heval, hr, sub_add_cancel, hw]
  set P := (OMA.S_mo_312514.branchPoly n b - 1) ^ n
      - (OMA.S_mo_312514.branchPoly n b - C a) ^ n with hP
  have hroot : P.IsRoot r := by
    rw [IsRoot.def, hP]
    simp only [eval_sub, eval_pow, eval_one, eval_C, hHr, hrel, mul_pow, hcn, one_mul, sub_self]
  obtain ⟨h1, h2⟩ := divroot P r hroot
  refine ⟨r, _, h1.symm, ?_⟩
  rw [h2]
  have hw0 : w ≠ 0 := by
    intro hw0; rw [hw0, zero_pow hn0] at hw
    exact coord_ne_zero a c hc hca hw.symm
  have hr0 : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_pow hn0] at hr
    have hwb : w = b := by linear_combination -hr
    rw [hwb, hb] at hw
    exact hcd (coord_inj a c d ha hc hd hw.symm)
  have hrb : r ^ n + b ≠ 0 := by rw [hr, sub_add_cancel]; exact hw0
  have hD := Hderiv_ne n hn b r hr0 hrb
  have hcn1 : c ^ (n - 1) ≠ 1 := by
    intro h
    apply hc
    have : c ^ n = c * c ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this, h, mul_one] at hcn; exact hcn
  have hnK : (n : K) ≠ 0 := by exact_mod_cast hn0
  have : P.derivative.eval r = (n : K) * (OMA.S_mo_312514.branchPoly n b).derivative.eval r
      * (h0 - 1) ^ (n - 1) * (1 - c ^ (n - 1)) := by
    rw [hP]
    simp only [derivative_sub, derivative_pow, derivative_one, derivative_C, sub_zero,
      eval_sub, eval_mul, eval_pow, eval_one, eval_C, hHr, hrel, mul_pow]
    ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hnK hD) (pow_ne_zero _ hh1)) (sub_ne_zero.2 hcn1.symm)

theorem part1 [CharZero K] (n : ℕ) (hn : 1 ≤ n) (η : K) (hη : η ^ n = 1) :
    ∃ Q : K[X], (X - C η) * Q = X ^ n - 1 ∧ Q.eval η ≠ 0 := by
  have hroot : (X ^ n - 1 : K[X]).IsRoot η := by simp [hη]
  obtain ⟨h1, h2⟩ := divroot _ η hroot
  refine ⟨_, h1, ?_⟩
  rw [h2]
  have hη0 : η ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hη; exact zero_ne_one hη
  rw [derivative_sub, derivative_one, sub_zero, derivative_X_pow, eval_mul, eval_C, eval_pow,
    eval_X]
  exact mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (pow_ne_zero _ hη0)

theorem solve : type_of% @OMA.S_mo_312514.main := by
  intro K _ _ _ _ n hn
  have hn1 : 1 ≤ n := by omega
  refine ⟨fun η hη => part1 n hn1 η hη, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic n K)
      (degree_cyclotomic_pos n K (by omega)).ne'
    have hp : IsPrimitiveRoot z n := (isRoot_cyclotomic_iff_charZero (by omega)).1 hz
    have hne : ∀ i j : ℕ, i < n → j < n → i ≠ j → z ^ i ≠ z ^ j :=
      fun i j hi hj hij h => hij (hp.pow_inj hi hj h)
    have hpw : ∀ i : ℕ, (z ^ i) ^ n = 1 := fun i => by
      rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq
      (OMA.S_mo_312514.coord (z ^ 1) (z ^ 2)) (show 0 < n by omega)
    refine ⟨z ^ 1, z ^ 2, z ^ 3, b, hpw 1, hpw 2, hpw 3, ?_, ?_, ?_, ?_, ?_, ?_, hb⟩
    · have := hne 1 0 (by omega) (by omega) (by omega); simpa using this
    · have := hne 2 0 (by omega) (by omega) (by omega); simpa using this
    · have := hne 3 0 (by omega) (by omega) (by omega); simpa using this
    · exact hne 2 1 (by omega) (by omega) (by omega)
    · exact hne 3 1 (by omega) (by omega) (by omega)
    · exact hne 3 2 (by omega) (by omega) (by omega)
  · intro a d c b han hdn hcn ha hd hc hda hca hcd hb
    refine ⟨fun r => clauseA n hn1 a b d ha hd hda hdn han hb r,
      fun s t hst => clauseB n hn1 a b ha s t hst, ?_, ?_, clauseE n hn1 a b d c ha hd hc hca hcd hcn hb⟩
    · simp [zero_pow (show n ≠ 0 by omega)]
    · rw [Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (by omega)]

end OMA.X286W2B

theorem OMA.solution : type_of% @OMA.S_mo_312514.main := OMA.X286W2B.solve
