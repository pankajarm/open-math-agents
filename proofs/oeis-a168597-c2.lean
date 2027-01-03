import OMAStatements.S_oeis_a168597_c2

/-!
Proof of OMA.S_oeis_a168597_c2.main.
Credit: @pankajarm (corrected edition oeis-a168597-c2).
The mod `p^(2k)` supercongruence proof (`OeisA168597Aux` and `supercongr_p_ge_5`) is adapted from
`proofs/oeis-a168597.lean` on upstream main by @mijuny (PR 36485; parent statement PR 12633 by
@Volkopat), as shortened by @hafidh561 (PR 171819).
The proofs of Bala's binomial sum, order-3 recurrence, generating function, and all-prime Gauss
congruence are new in this edition.
-/

namespace OeisA168597Aux
open Finset Polynomial

structure EInt where
  re : ℤ
  im : ℤ

lemma EInt.ext {x y : EInt} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x
  cases y
  congr

instance : Zero EInt := ⟨⟨0, 0⟩⟩
instance : One EInt := ⟨⟨1, 0⟩⟩
instance : Add EInt := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg EInt := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub EInt := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul EInt :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
instance : NatCast EInt := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast EInt := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma EInt.zero_re : (0 : EInt).re = 0 := rfl
@[simp] lemma EInt.zero_im : (0 : EInt).im = 0 := rfl
@[simp] lemma EInt.one_re : (1 : EInt).re = 1 := rfl
@[simp] lemma EInt.one_im : (1 : EInt).im = 0 := rfl
@[simp] lemma EInt.add_re (x y : EInt) : (x + y).re = x.re + y.re := rfl
@[simp] lemma EInt.add_im (x y : EInt) : (x + y).im = x.im + y.im := rfl
@[simp] lemma EInt.neg_re (x : EInt) : (-x).re = -x.re := rfl
@[simp] lemma EInt.neg_im (x : EInt) : (-x).im = -x.im := rfl
@[simp] lemma EInt.sub_re (x y : EInt) : (x - y).re = x.re - y.re := rfl
@[simp] lemma EInt.sub_im (x y : EInt) : (x - y).im = x.im - y.im := rfl
@[simp] lemma EInt.mul_re (x y : EInt) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma EInt.mul_im (x y : EInt) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] lemma EInt.natCast_re (n : ℕ) : (n : EInt).re = n := rfl
@[simp] lemma EInt.natCast_im (n : ℕ) : (n : EInt).im = 0 := rfl
@[simp] lemma EInt.intCast_re (z : ℤ) : (z : EInt).re = z := rfl
@[simp] lemma EInt.intCast_im (z : ℤ) : (z : EInt).im = 0 := rfl

instance : CommRing EInt where
  add_assoc := by intros; apply EInt.ext <;> simp <;> ring
  zero_add := by intros; apply EInt.ext <;> simp
  add_zero := by intros; apply EInt.ext <;> simp
  nsmul := nsmulRec
  add_comm := by intros; apply EInt.ext <;> simp <;> ring
  mul_assoc := by intros; apply EInt.ext <;> simp <;> ring
  one_mul := by intros; apply EInt.ext <;> simp
  mul_one := by intros; apply EInt.ext <;> simp
  left_distrib := by intros; apply EInt.ext <;> simp <;> ring
  right_distrib := by intros; apply EInt.ext <;> simp <;> ring
  zero_mul := by intros; apply EInt.ext <;> simp
  mul_zero := by intros; apply EInt.ext <;> simp
  zsmul := zsmulRec
  neg_add_cancel := by intros; apply EInt.ext <;> simp
  sub_eq_add_neg := by intros; apply EInt.ext <;> simp <;> ring
  mul_comm := by intros; apply EInt.ext <;> simp <;> ring
  natCast_zero := by apply EInt.ext <;> simp
  natCast_succ := by intros; apply EInt.ext <;> simp
  intCast_ofNat := by intros; apply EInt.ext <;> simp
  intCast_negSucc := by intros n; apply EInt.ext <;> simp [Int.negSucc_eq]

def omega : EInt := ⟨0, 1⟩

lemma omega_sq_add_omega_add_one : omega ^ 2 + omega + 1 = 0 := by
  rw [pow_two]
  apply EInt.ext <;> simp [omega]

lemma omega_cube : omega ^ 3 = 1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two, pow_one]
  apply EInt.ext <;> simp [omega]

lemma omega_pow_mod_three (n : ℕ) : omega ^ n = omega ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, omega_cube, one_pow, one_mul]

def conj : EInt →+* EInt where
  toFun x := ⟨x.re - x.im, -x.im⟩
  map_one' := by apply EInt.ext <;> simp
  map_mul' := by intros; apply EInt.ext <;> simp <;> ring
  map_zero' := by apply EInt.ext <;> simp
  map_add' := by intros; apply EInt.ext <;> simp <;> ring

lemma conj_intCast (z : ℤ) : conj (z : EInt) = (z : EInt) := by
  apply EInt.ext <;> simp [conj]

lemma conj_omega : conj omega = omega ^ 2 := by
  rw [pow_two]
  apply EInt.ext <;> simp [conj, omega]

lemma dvd_of_eint_dvd (d z : ℤ) (h : (d : EInt) ∣ (z : EInt)) : d ∣ z := by
  rcases h with ⟨w, hw⟩
  refine ⟨w.re, ?_⟩
  have hr := congrArg EInt.re hw
  simp at hr
  exact hr

lemma coeff_X_add_C_pow_eq (a : EInt) (m k : ℕ) (hk : k ≤ m) :
    ((X + C a) ^ m).coeff k = a ^ (m - k) * (m.choose k : EInt) := by
  rw [add_pow, finsetSum_coeff]
  rw [sum_eq_single k]
  · rw [← C_pow, show X ^ k * C (a ^ (m - k)) * (m.choose k : Polynomial EInt) =
        C (a ^ (m - k) * (m.choose k : EInt)) * X ^ k by
          rw [map_mul, map_natCast]; ring]
    rw [coeff_C_mul_X_pow]
    simp
  · intro b _ hbk
    rw [← C_pow, show X ^ b * C (a ^ (m - b)) * (m.choose b : Polynomial EInt) =
        C (a ^ (m - b) * (m.choose b : EInt)) * X ^ b by
          rw [map_mul, map_natCast]; ring]
    rw [coeff_C_mul_X_pow, if_neg (Ne.symm hbk)]
  · intro hk'
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hk'

lemma T_eq_eint_sum (m : ℕ) :
    (OMA.S_oeis_a168597_c2.T m : EInt) =
      (-1 : EInt) ^ m * ∑ k ∈ range (m + 1),
        (((m.choose k : ℤ) ^ 2 : ℤ) : EInt) * omega ^ (m + k) := by
  have hT : (OMA.S_oeis_a168597_c2.T m : EInt) =
      ((1 + X + X ^ 2 : Polynomial EInt) ^ m).coeff m := by
    unfold OMA.S_oeis_a168597_c2.T
    have hmap := (coeff_map (Int.castRingHom EInt) m
      (p := (1 + X + X ^ 2 : Polynomial ℤ) ^ m)).symm
    simpa [map_pow, map_add, map_one, map_X] using hmap
  rw [hT]
  have hfac : (1 + X + X ^ 2 : Polynomial EInt) =
      (X + C (-omega)) * (X + C (-(omega ^ 2))) := by
    have h1 : -(omega + omega ^ 2) = 1 := by
      have := omega_sq_add_omega_add_one
      linear_combination -this
    have h2 : omega * omega ^ 2 = 1 := by
      calc omega * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := omega_cube
    calc (1 + X + X ^ 2 : Polynomial EInt)
        = X ^ 2 + C 1 * X + C 1 := by simp; ring
      _ = X ^ 2 + C (-(omega + omega ^ 2)) * X +
            C (omega * omega ^ 2) := by rw [h1, h2]
      _ = (X + C (-omega)) * (X + C (-(omega ^ 2))) := by
            simp only [map_neg, map_add, map_mul]
            ring
  rw [hfac, mul_pow, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum]
  refine sum_congr rfl ?_
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [coeff_X_add_C_pow_eq (-omega) m k hkm,
    coeff_X_add_C_pow_eq (-(omega ^ 2)) m (m - k) (Nat.sub_le m k)]
  rw [Nat.sub_sub_self hkm, Nat.choose_symm hkm]
  have hneg1 : (-omega) ^ (m - k) = (-1 : EInt) ^ (m - k) * omega ^ (m - k) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hneg2 : (-(omega ^ 2)) ^ k = (-1 : EInt) ^ k * omega ^ (2 * k) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  rw [hneg1, hneg2]
  have hpow1 : (-1 : EInt) ^ (m - k) * (-1 : EInt) ^ k = (-1 : EInt) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hkm]
  have hpow2 : omega ^ (m - k) * omega ^ (2 * k) = omega ^ (m + k) := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  calc (-1 : EInt) ^ (m - k) * omega ^ (m - k) * (m.choose k : EInt) *
        ((-1 : EInt) ^ k * omega ^ (2 * k) * (m.choose k : EInt))
      = ((-1 : EInt) ^ (m - k) * (-1 : EInt) ^ k) * ((m.choose k : EInt) ^ 2) *
          (omega ^ (m - k) * omega ^ (2 * k)) := by ring
    _ = (-1 : EInt) ^ m * (((m.choose k : EInt) ^ 2) * omega ^ (m + k)) := by
          rw [hpow1, hpow2]; ring

lemma T_eq_eint_sum_mul_prime (p m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (OMA.S_oeis_a168597_c2.T m : EInt) =
      (-1 : EInt) ^ m * ∑ k ∈ range (m + 1),
        (((m.choose k : ℤ) ^ 2 : ℤ) : EInt) * omega ^ (p * (m + k)) := by
  have hp3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h1 | h2 <;> omega
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · rw [T_eq_eint_sum m]
    congr 1
    refine sum_congr rfl ?_
    intro k _
    congr 1
    rw [pow_mul, omega_pow_mod_three p, h1, pow_one]
  · have hc := congrArg conj (T_eq_eint_sum m)
    rw [conj_intCast, map_mul, map_pow, map_neg, map_one, map_sum] at hc
    rw [hc]
    congr 1
    refine sum_congr rfl ?_
    intro k _
    rw [map_mul, conj_intCast, map_pow, conj_omega]
    congr 1
    rw [pow_mul, omega_pow_mod_three p, h2]

lemma choose_add_mul_factorial (d b : ℕ) :
    (d + b).choose b * (∏ r ∈ Icc 1 b, r) = ∏ r ∈ Icc 1 b, (d + r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hIcc : Icc 1 (b + 1) = insert (b + 1) (Icc 1 b) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : b + 1 ∉ Icc 1 b := by simp
    rw [hIcc, prod_insert hnot, prod_insert hnot]
    have hch : (d + b + 1) * (d + b).choose b = (d + b + 1).choose (b + 1) * (b + 1) := by
      have := Nat.add_one_mul_choose_eq (d + b) b
      simpa [Nat.mul_comm] using this
    calc (d + (b + 1)).choose (b + 1) * ((b + 1) * ∏ r ∈ Icc 1 b, r)
        = ((d + b + 1).choose (b + 1) * (b + 1)) * ∏ r ∈ Icc 1 b, r := by
            rw [Nat.add_assoc]; ring
      _ = (d + b + 1) * ((d + b).choose b * ∏ r ∈ Icc 1 b, r) := by
            rw [← hch]; ring
      _ = (d + (b + 1)) * ∏ r ∈ Icc 1 b, (d + r) := by
            rw [ih, Nat.add_assoc]

lemma prod_Icc_split_dvd (p i : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    (∏ r ∈ Icc 1 (p * i), f r) =
      (∏ j ∈ Icc 1 i, f (p * j)) *
        (∏ r ∈ (range (p * i)).filter (fun r => ¬ p ∣ r), f r) := by
  rw [← prod_filter_mul_prod_filter_not (Icc 1 (p * i)) (fun r => p ∣ r)]
  congr 1
  · refine (prod_bij (fun j _ => p * j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj ⊢
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p j⟩
      · exact Nat.mul_pos hp hj.1
      · exact Nat.mul_le_mul_left p hj.2
    · intro j1 _ j2 _ h
      exact Nat.eq_of_mul_eq_mul_left hp h
    · intro r hr
      simp only [mem_filter, mem_Icc] at hr
      rcases hr.2 with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      simp only [mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra h0
        push Not at h0
        have : j = 0 := by omega
        subst this
        omega
      · exact Nat.le_of_mul_le_mul_left hr.1.2 hp
    · intro j _
      rfl
  · congr 1
    ext r
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨_, hr2⟩, hnd⟩
      refine ⟨?_, hnd⟩
      rcases lt_or_eq_of_le hr2 with hlt | rfl
      · exact hlt
      · exact absurd (dvd_mul_right p i) hnd
    · rintro ⟨hr, hnd⟩
      refine ⟨⟨?_, le_of_lt hr⟩, hnd⟩
      by_contra h0
      push Not at h0
      have : r = 0 := by omega
      subst this
      exact hnd (dvd_zero p)

lemma choose_mul_prod_nonmult (p m i : ℕ) (hp : 0 < p) (hi : i ≤ m) :
    (p * m).choose (p * i) * (∏ r ∈ (range (p * i)).filter (fun r => ¬ p ∣ r), r) =
      m.choose i * (∏ r ∈ (range (p * i)).filter (fun r => ¬ p ∣ r), (p * (m - i) + r)) := by
  set S := (range (p * i)).filter (fun r => ¬ p ∣ r)
  have h1 := choose_add_mul_factorial (p * (m - i)) (p * i)
  have hpm : p * (m - i) + p * i = p * m := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hi]
  rw [hpm] at h1
  rw [prod_Icc_split_dvd p i hp (fun r => r),
    prod_Icc_split_dvd p i hp (fun r => p * (m - i) + r)] at h1
  have hmul1 : (∏ j ∈ Icc 1 i, (p * j)) = p ^ i * ∏ j ∈ Icc 1 i, j := by
    rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hmul2 : (∏ j ∈ Icc 1 i, (p * (m - i) + p * j)) =
      p ^ i * ∏ j ∈ Icc 1 i, ((m - i) + j) := by
    have : ∀ j, p * (m - i) + p * j = p * ((m - i) + j) := fun j => (Nat.mul_add p (m - i) j).symm
    simp_rw [this]
    rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hmul1, hmul2] at h1
  have h2 := choose_add_mul_factorial (m - i) i
  rw [Nat.sub_add_cancel hi] at h2
  rw [← h2] at h1
  have hpos : 0 < p ^ i * ∏ j ∈ Icc 1 i, j := by
    apply Nat.mul_pos (Nat.pow_pos hp)
    exact prod_pos (fun j hj => (mem_Icc.mp hj).1)
  have h3 : (p ^ i * ∏ j ∈ Icc 1 i, j) * ((p * m).choose (p * i) * ∏ r ∈ S, r) =
      (p ^ i * ∏ j ∈ Icc 1 i, j) * (m.choose i * ∏ r ∈ S, (p * (m - i) + r)) := by
    calc (p ^ i * ∏ j ∈ Icc 1 i, j) * ((p * m).choose (p * i) * ∏ r ∈ S, r)
        = (p * m).choose (p * i) * ((p ^ i * ∏ j ∈ Icc 1 i, j) * ∏ r ∈ S, r) := by ring
      _ = (p ^ i * (m.choose i * ∏ j ∈ Icc 1 i, j)) * ∏ r ∈ S, (p * (m - i) + r) := h1
      _ = (p ^ i * ∏ j ∈ Icc 1 i, j) * (m.choose i * ∏ r ∈ S, (p * (m - i) + r)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos h3

lemma card_nonmult_even (p i : ℕ) (hp : Odd p) :
    Even ((range (p * i)).filter (fun r => ¬ p ∣ r)).card := by
  rcases hp with ⟨t, rfl⟩
  have hp0 : 0 < 2 * t + 1 := by omega
  have hpart : ((range ((2 * t + 1) * i)).filter (fun r => 2 * t + 1 ∣ r)).card +
      ((range ((2 * t + 1) * i)).filter (fun r => ¬ 2 * t + 1 ∣ r)).card =
        (2 * t + 1) * i := by
    have hunion : (range ((2 * t + 1) * i)).filter (fun r => 2 * t + 1 ∣ r) ∪
        (range ((2 * t + 1) * i)).filter (fun r => ¬ 2 * t + 1 ∣ r) =
        range ((2 * t + 1) * i) := by
      ext x
      simp only [mem_union, mem_filter]
      tauto
    rw [← card_union_of_disjoint (disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)),
      hunion, card_range]
  have hmult : ((range ((2 * t + 1) * i)).filter (fun r => 2 * t + 1 ∣ r)).card = i := by
    have heq : (range ((2 * t + 1) * i)).filter (fun r => 2 * t + 1 ∣ r) =
        (range i).image (fun j => (2 * t + 1) * j) := by
      ext r
      simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hr, ⟨j, rfl⟩⟩
        exact ⟨j, Nat.lt_of_mul_lt_mul_left hr, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Nat.mul_lt_mul_of_pos_left hj hp0, dvd_mul_right (2 * t + 1) j⟩
    rw [heq, card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp0 h),
      card_range]
  have hcard : ((range ((2 * t + 1) * i)).filter (fun r => ¬ 2 * t + 1 ∣ r)).card =
      2 * t * i := by
    have : (2 * t + 1) * i = i + 2 * t * i := by ring
    omega
  rw [hcard]
  exact ⟨t * i, by ring⟩

private lemma sub_lt_notdvd {p i r : ℕ} (h1 : r < p * i) (h2 : ¬ p ∣ r) :
    p * i - r < p * i ∧ ¬ p ∣ p * i - r := by
  have hr0 : 0 < r := by
    by_contra h0
    have : r = 0 := by omega
    subst this
    exact h2 (dvd_zero p)
  refine ⟨by omega, ?_⟩
  intro hdvd
  have hsub : p ∣ p * i - (p * i - r) := Nat.dvd_sub (dvd_mul_right p i) hdvd
  rw [Nat.sub_sub_self (le_of_lt h1)] at hsub
  exact h2 hsub

lemma prod_nonmult_int_flip (p m i : ℕ) (hp : Odd p) (hi : i ≤ m) :
    (∏ r ∈ (range (p * i)).filter (fun r => ¬ p ∣ r), ((p * (m - i) + r : ℕ) : ℤ)) =
      ∏ r ∈ (range (p * i)).filter (fun r => ¬ p ∣ r), ((r : ℤ) - (p * m : ℤ)) := by
  set S := (range (p * i)).filter (fun r => ¬ p ∣ r)
  have hbij : (∏ r ∈ S, ((p * (m - i) + r : ℕ) : ℤ)) =
      ∏ r ∈ S, ((p * (m - i) + (p * i - r) : ℕ) : ℤ) := by
    refine prod_bij (fun r _ => p * i - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [S, mem_filter, mem_range] at hr ⊢
      exact sub_lt_notdvd hr.1 hr.2
    · intro r1 hr1 r2 hr2 heq
      simp only [S, mem_filter, mem_range] at hr1 hr2
      omega
    · intro r hr
      refine ⟨p * i - r, ?_, ?_⟩
      · simp only [S, mem_filter, mem_range] at hr ⊢
        exact sub_lt_notdvd hr.1 hr.2
      · simp only [S, mem_filter, mem_range] at hr
        omega
    · intro r hr
      simp only [S, mem_filter, mem_range] at hr
      rw [Nat.sub_sub_self (le_of_lt hr.1)]
  rw [hbij]
  have hterm : ∀ r ∈ S, ((p * (m - i) + (p * i - r) : ℕ) : ℤ) = -((r : ℤ) - (p * m : ℤ)) := by
    intro r hr
    simp only [S, mem_filter, mem_range] at hr
    have hle : r ≤ p * i := le_of_lt hr.1
    have hnat : p * (m - i) + (p * i - r) + r = p * m := by
      have : p * (m - i) + p * i = p * m := by rw [← Nat.mul_add, Nat.sub_add_cancel hi]
      omega
    omega
  rw [prod_congr rfl hterm]
  have hneg : (∏ r ∈ S, -((r : ℤ) - (p * m : ℤ))) =
      (-1 : ℤ) ^ S.card * ∏ r ∈ S, ((r : ℤ) - (p * m : ℤ)) := by
    have h1 : ∀ r ∈ S, -((r : ℤ) - (p * m : ℤ)) = (-1 : ℤ) * ((r : ℤ) - (p * m : ℤ)) :=
      fun r _ => by ring
    rw [prod_congr rfl h1, prod_mul_distrib, prod_const]
  rw [hneg, Even.neg_one_pow (card_nonmult_even p i hp), one_mul]

lemma prod_one_sub_mul_sq_zero {α R : Type*} [CommRing R] (s : Finset α) (M : R) (hM : M * M = 0)
    (f : α → R) :
    ∏ x ∈ s, (1 - M * f x) = 1 - M * ∑ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, ih, sum_insert ha]
    calc (1 - M * f a) * (1 - M * ∑ x ∈ s, f x)
        = 1 - M * (f a + ∑ x ∈ s, f x) + (M * M) * (f a * ∑ x ∈ s, f x) := by ring
      _ = 1 - M * (f a + ∑ x ∈ s, f x) := by rw [hM]; ring

lemma zmod_nat_mul_inv {Q r : ℕ} (hcop : Nat.Coprime r Q) :
    (r : ZMod Q) * (r : ZMod Q)⁻¹ = 1 := by
  have hu : IsUnit (r : ZMod Q) := (ZMod.isUnit_iff_coprime r Q).mpr hcop
  exact ZMod.mul_inv_of_unit (r : ZMod Q) hu

lemma choose_mul_prime_sub_dvd (p m k i : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hpm : p ^ k ∣ p * m) (hi : i ≤ m) :
    ((p : ℤ) ^ (2 * k)) ∣ (((p * m).choose (p * i) : ℤ) - (m.choose i : ℤ)) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  set Q := p ^ (2 * k)
  rw [show (p : ℤ) ^ (2 * k) = (Q : ℤ) by push_cast [Q]; rfl, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hp0 : 0 < p := hp.pos
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  set S := (range (p * i)).filter (fun r => ¬ p ∣ r)
  have hnat := choose_mul_prod_nonmult p m i hp0 hi
  have hint : (((p * m).choose (p * i) : ℤ)) * (∏ r ∈ S, (r : ℤ)) =
      (m.choose i : ℤ) * (∏ r ∈ S, ((r : ℤ) - (p * m : ℤ))) := by
    have hc : ((((p * m).choose (p * i) * ∏ r ∈ S, r : ℕ) : ℤ)) =
        (((m.choose i * ∏ r ∈ S, (p * (m - i) + r) : ℕ) : ℤ)) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at hc
    rw [prod_nonmult_int_flip p m i hpOdd hi] at hc
    exact hc
  have hz : (((p * m).choose (p * i) : ℤ) : ZMod Q) * (∏ r ∈ S, (r : ZMod Q)) =
      ((m.choose i : ℤ) : ZMod Q) * (∏ r ∈ S, ((r : ZMod Q) - ((p * m : ℕ) : ZMod Q))) := by
    have := congrArg (Int.castRingHom (ZMod Q)) hint
    simpa [map_mul, map_prod, map_sub] using this
  set M : ZMod Q := ((p * m : ℕ) : ZMod Q)
  have hM2 : M * M = 0 := by
    have hdvd : Q ∣ (p * m) * (p * m) := by
      have : Q = p ^ k * p ^ k := by dsimp [Q]; rw [two_mul, pow_add]
      rw [this]
      exact Nat.mul_dvd_mul hpm hpm
    have h0 : (((p * m) * (p * m) : ℕ) : ZMod Q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa [M] using h0
  have hcopS : ∀ r ∈ S, Nat.Coprime r Q := by
    intro r hr
    have hnd : ¬ p ∣ r := (mem_filter.mp hr).2
    exact (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (2 * k)
  have hprod : (∏ r ∈ S, ((r : ZMod Q) - M)) =
      (∏ r ∈ S, (r : ZMod Q)) * (1 - M * ∑ r ∈ S, (r : ZMod Q)⁻¹) := by
    rw [← prod_one_sub_mul_sq_zero S M hM2 (fun r => (r : ZMod Q)⁻¹), ← prod_mul_distrib]
    refine prod_congr rfl ?_
    intro r hr
    have hinv := zmod_nat_mul_inv (hcopS r hr)
    calc (r : ZMod Q) - M = (r : ZMod Q) - M * ((r : ZMod Q) * (r : ZMod Q)⁻¹) := by rw [hinv, mul_one]
      _ = (r : ZMod Q) * (1 - M * (r : ZMod Q)⁻¹) := by ring
  rw [hprod] at hz
  have hDunit : IsUnit (∏ r ∈ S, (r : ZMod Q)) := by
    rw [IsUnit.prod_iff]
    intro r hr
    exact (ZMod.isUnit_iff_coprime r Q).mpr (hcopS r hr)
  have hz' : (((p * m).choose (p * i) : ℤ) : ZMod Q) =
      ((m.choose i : ℤ) : ZMod Q) * (1 - M * ∑ r ∈ S, (r : ZMod Q)⁻¹) := by
    have hmul : (((p * m).choose (p * i) : ℤ) : ZMod Q) * (∏ r ∈ S, (r : ZMod Q)) =
        (((m.choose i : ℤ) : ZMod Q) * (1 - M * ∑ r ∈ S, (r : ZMod Q)⁻¹)) *
          (∏ r ∈ S, (r : ZMod Q)) := by
      calc (((p * m).choose (p * i) : ℤ) : ZMod Q) * (∏ r ∈ S, (r : ZMod Q))
          = ((m.choose i : ℤ) : ZMod Q) *
              ((∏ r ∈ S, (r : ZMod Q)) * (1 - M * ∑ r ∈ S, (r : ZMod Q)⁻¹)) := hz
        _ = (((m.choose i : ℤ) : ZMod Q) * (1 - M * ∑ r ∈ S, (r : ZMod Q)⁻¹)) *
              (∏ r ∈ S, (r : ZMod Q)) := by ring
    exact hDunit.mul_right_cancel hmul
  have hsum2 : (2 : ZMod Q) * (∑ r ∈ S, (r : ZMod Q)⁻¹) =
      ((p * i : ℕ) : ZMod Q) *
        ∑ r ∈ S, (r : ZMod Q)⁻¹ * ((p * i - r : ℕ) : ZMod Q)⁻¹ := by
    have hflip : (∑ r ∈ S, (r : ZMod Q)⁻¹) = ∑ r ∈ S, ((p * i - r : ℕ) : ZMod Q)⁻¹ := by
      refine sum_bij (fun r _ => p * i - r) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [S, mem_filter, mem_range] at hr ⊢
        exact sub_lt_notdvd hr.1 hr.2
      · intro r1 hr1 r2 hr2 heq
        simp only [S, mem_filter, mem_range] at hr1 hr2
        omega
      · intro r hr
        refine ⟨p * i - r, ?_, ?_⟩
        · simp only [S, mem_filter, mem_range] at hr ⊢
          exact sub_lt_notdvd hr.1 hr.2
        · simp only [S, mem_filter, mem_range] at hr
          omega
      · intro r hr
        simp only [S, mem_filter, mem_range] at hr
        rw [Nat.sub_sub_self (le_of_lt hr.1)]
    calc (2 : ZMod Q) * (∑ r ∈ S, (r : ZMod Q)⁻¹)
        = (∑ r ∈ S, (r : ZMod Q)⁻¹) + (∑ r ∈ S, (r : ZMod Q)⁻¹) := by ring
      _ = (∑ r ∈ S, (r : ZMod Q)⁻¹) + (∑ r ∈ S, ((p * i - r : ℕ) : ZMod Q)⁻¹) := by
            conv_lhs => rhs; rw [hflip]
      _ = ∑ r ∈ S, ((r : ZMod Q)⁻¹ + ((p * i - r : ℕ) : ZMod Q)⁻¹) := by rw [sum_add_distrib]
      _ = ∑ r ∈ S, (((p * i : ℕ) : ZMod Q) * ((r : ZMod Q)⁻¹ * ((p * i - r : ℕ) : ZMod Q)⁻¹)) := by
            refine sum_congr rfl ?_
            intro r hr
            have hle : r ≤ p * i := le_of_lt (mem_range.mp (mem_filter.mp hr).1)
            have hnd : ¬ p ∣ p * i - r := by
              intro hdvd
              have hsub : p ∣ p * i - (p * i - r) := Nat.dvd_sub (dvd_mul_right p i) hdvd
              rw [Nat.sub_sub_self hle] at hsub
              exact (mem_filter.mp hr).2 hsub
            have hinv1 := zmod_nat_mul_inv (hcopS r hr)
            have hinv2 := zmod_nat_mul_inv ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (2 * k))
            have hadd : (r : ZMod Q) + ((p * i - r : ℕ) : ZMod Q) = ((p * i : ℕ) : ZMod Q) := by
              rw [← Nat.cast_add, Nat.add_sub_of_le hle]
            calc (r : ZMod Q)⁻¹ + ((p * i - r : ℕ) : ZMod Q)⁻¹
                = (r : ZMod Q)⁻¹ * (((p * i - r : ℕ) : ZMod Q) * ((p * i - r : ℕ) : ZMod Q)⁻¹) +
                    ((r : ZMod Q) * (r : ZMod Q)⁻¹) * ((p * i - r : ℕ) : ZMod Q)⁻¹ := by
                      rw [hinv1, hinv2, mul_one, one_mul]
              _ = ((r : ZMod Q) + ((p * i - r : ℕ) : ZMod Q)) *
                    ((r : ZMod Q)⁻¹ * ((p * i - r : ℕ) : ZMod Q)⁻¹) := by ring
              _ = ((p * i : ℕ) : ZMod Q) * ((r : ZMod Q)⁻¹ * ((p * i - r : ℕ) : ZMod Q)⁻¹) := by
                    rw [hadd]
      _ = ((p * i : ℕ) : ZMod Q) * ∑ r ∈ S, (r : ZMod Q)⁻¹ * ((p * i - r : ℕ) : ZMod Q)⁻¹ := by
            rw [mul_sum]
  have hch_id : m.choose i * i = m * (m - 1).choose (i - 1) := by
    have hm1 : 1 ≤ m := by omega
    have hi1 : 1 ≤ i := by omega
    have h := Nat.add_one_mul_choose_eq (m - 1) (i - 1)
    rw [Nat.sub_add_cancel hm1, Nat.sub_add_cancel hi1] at h
    exact h.symm
  have h2diff : (2 : ZMod Q) * ((((p * m).choose (p * i) : ℤ) : ZMod Q) - ((m.choose i : ℤ) : ZMod Q)) = 0 := by
    rw [hz']
    have h1 : (2 : ZMod Q) * (((m.choose i : ℤ) : ZMod Q) * (1 - M * ∑ r ∈ S, (r : ZMod Q)⁻¹) -
        ((m.choose i : ℤ) : ZMod Q)) =
        -((m.choose i : ZMod Q) * M * ((2 : ZMod Q) * ∑ r ∈ S, (r : ZMod Q)⁻¹)) := by
      simp only [Int.cast_natCast]
      ring
    rw [h1, hsum2]
    have h2 : (m.choose i : ZMod Q) * M * (((p * i : ℕ) : ZMod Q) *
          ∑ r ∈ S, (r : ZMod Q)⁻¹ * ((p * i - r : ℕ) : ZMod Q)⁻¹) =
        (((m.choose i * i : ℕ) : ZMod Q) * (p : ZMod Q) * M) *
          ∑ r ∈ S, (r : ZMod Q)⁻¹ * ((p * i - r : ℕ) : ZMod Q)⁻¹ := by
      push_cast
      ring
    rw [h2, hch_id]
    have h3 : (((m * (m - 1).choose (i - 1) : ℕ) : ZMod Q) * (p : ZMod Q) * M) =
        (((m - 1).choose (i - 1) : ℕ) : ZMod Q) * (M * M) := by
      simp only [M]
      push_cast
      ring
    rw [h3, hM2, mul_zero, zero_mul, neg_zero]
  have h2unit : IsUnit (2 : ZMod Q) := by
    have hcop2 : Nat.Coprime 2 Q := by
      have hnd2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by omega) h; omega
      have : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr hnd2).symm
      exact this.pow_right (2 * k)
    exact (ZMod.isUnit_iff_coprime 2 Q).mpr hcop2
  have hdiff0 : (((p * m).choose (p * i) : ℤ) : ZMod Q) - ((m.choose i : ℤ) : ZMod Q) = 0 := by
    apply h2unit.mul_left_cancel
    rw [h2diff, mul_zero]
  exact (sub_eq_zero.mp hdiff0).symm

lemma dvd_choose_of_not_dvd (p m k j : ℕ) (hp : p.Prime) (hpm : p ^ k ∣ p * m) (hj : ¬ p ∣ j) :
    p ^ k ∣ (p * m).choose j := by
  have hj0 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    subst this
    exact hj (dvd_zero p)
  rcases lt_or_ge (p * m) j with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt]
    exact dvd_zero _
  have hm1 : 1 ≤ p * m := le_trans hj0 hle
  have hch := Nat.add_one_mul_choose_eq (p * m - 1) (j - 1)
  rw [Nat.sub_add_cancel hm1, Nat.sub_add_cancel hj0] at hch
  have hdvd : p ^ k ∣ (p * m).choose j * j := by
    rw [← hch]
    exact dvd_mul_of_dvd_left hpm _
  have hcop : Nat.Coprime (p ^ k) j := (hp.coprime_iff_not_dvd.mpr hj).pow_left k
  exact hcop.dvd_of_dvd_mul_right hdvd

lemma T_mul_prime_sub_dvd (p m k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : p ^ k ∣ p * m) :
    ((p : ℤ) ^ (2 * k)) ∣ (OMA.S_oeis_a168597_c2.T (p * m) - OMA.S_oeis_a168597_c2.T m) := by
  apply dvd_of_eint_dvd
  rw [Int.cast_sub, T_eq_eint_sum (p * m), T_eq_eint_sum_mul_prime p m hp hp5]
  have hpOdd : Odd p := hp.odd_of_ne_two (by omega)
  have hsign : (-1 : EInt) ^ (p * m) = (-1 : EInt) ^ m := by
    rw [pow_mul, Odd.neg_one_pow hpOdd]
  rw [hsign, ← mul_sub]
  apply dvd_mul_of_dvd_right
  rw [← sum_filter_add_sum_filter_not (range (p * m + 1)) (fun j => p ∣ j)]
  have hmult : (∑ j ∈ (range (p * m + 1)).filter (fun j => p ∣ j),
      ((((p * m).choose j : ℤ) ^ 2 : ℤ) : EInt) * omega ^ (p * m + j)) =
      ∑ i ∈ range (m + 1),
        ((((p * m).choose (p * i) : ℤ) ^ 2 : ℤ) : EInt) * omega ^ (p * (m + i)) := by
    refine (sum_bij (fun i _ => p * i) ?_ ?_ ?_ ?_).symm
    · intro i hi
      simp only [mem_filter, mem_range] at hi ⊢
      refine ⟨?_, dvd_mul_right p i⟩
      have : i ≤ m := Nat.le_of_lt_succ hi
      have : p * i ≤ p * m := Nat.mul_le_mul_left p this
      omega
    · intro i1 _ i2 _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro j hj
      simp only [mem_filter, mem_range] at hj
      rcases hj.2 with ⟨i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      simp only [mem_range]
      have : p * i ≤ p * m := Nat.le_of_lt_succ hj.1
      have : i ≤ m := Nat.le_of_mul_le_mul_left this hp.pos
      omega
    · intro i _
      rw [Nat.mul_add]
  rw [hmult, add_sub_right_comm, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro i hi
    have him : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [← sub_mul]
    apply dvd_mul_of_dvd_left
    have hch := choose_mul_prime_sub_dvd p m k i hp (by omega) hpm him
    have hsq : ((p : ℤ) ^ (2 * k)) ∣
        (((p * m).choose (p * i) : ℤ) ^ 2 - (m.choose i : ℤ) ^ 2) := by
      have : ((p * m).choose (p * i) : ℤ) ^ 2 - (m.choose i : ℤ) ^ 2 =
          (((p * m).choose (p * i) : ℤ) - (m.choose i : ℤ)) *
            (((p * m).choose (p * i) : ℤ) + (m.choose i : ℤ)) := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hch _
    rcases hsq with ⟨q, hq⟩
    refine ⟨(q : EInt), ?_⟩
    rw [← Int.cast_sub, hq, Int.cast_mul]
  · apply dvd_sum
    intro j hj
    have hnd : ¬ p ∣ j := (mem_filter.mp hj).2
    apply dvd_mul_of_dvd_left
    have hd := dvd_choose_of_not_dvd p m k j hp hpm hnd
    have hsq : ((p : ℤ) ^ (2 * k)) ∣ ((p * m).choose j : ℤ) ^ 2 := by
      rcases hd with ⟨q, hq⟩
      refine ⟨(q : ℤ) ^ 2, ?_⟩
      have hq' : ((p * m).choose j : ℤ) = (p : ℤ) ^ k * (q : ℤ) := by exact_mod_cast hq
      rw [hq', mul_pow, ← pow_mul, Nat.mul_comm k 2]
    rcases hsq with ⟨q, hq⟩
    refine ⟨(q : EInt), ?_⟩
    rw [hq, Int.cast_mul]

end OeisA168597Aux

namespace OMA.P_oeis_a168597_c2

open OMA.S_oeis_a168597_c2 Finset Polynomial PowerSeries

private theorem supercongr_p_ge_5 :
    ∀ p n k : ℕ, p.Prime → 5 ≤ p → 0 < n → 0 < k →
      ((p : ℤ) ^ (2 * k)) ∣ (a (n * p ^ k) - a (n * p ^ (k - 1))) := by
  intro p n k hp hp5 _ hk
  have hpm_eq : n * p ^ k = p * (n * p ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hpm_dvd : p ^ k ∣ p * (n * p ^ (k - 1)) := by
    rw [← hpm_eq]
    exact dvd_mul_left (p ^ k) n
  have hT := OeisA168597Aux.T_mul_prime_sub_dvd p (n * p ^ (k - 1)) k hp hp5 hpm_dvd
  rw [← hpm_eq] at hT
  unfold a
  have hfac : T (n * p ^ k) ^ 2 - T (n * p ^ (k - 1)) ^ 2 =
      (T (n * p ^ k) - T (n * p ^ (k - 1))) *
        (T (n * p ^ k) + T (n * p ^ (k - 1))) := by ring
  rw [hfac]
  exact dvd_mul_of_dvd_left hT _

private lemma poly_pow_prime_mod (p : ℕ) (hp : p.Prime) (f : Polynomial ℤ) :
    ∃ g : Polynomial ℤ, f ^ p = f.comp (Polynomial.X ^ p) + Polynomial.C (p : ℤ) * g := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : Polynomial ℤ →+* Polynomial (ZMod p) := Polynomial.mapRingHom (Int.castRingHom (ZMod p))
  have hchar : φ (f ^ p) = φ (f.comp (Polynomial.X ^ p)) := by
    have hcomp : ∀ q : Polynomial ℤ, φ (q.comp (Polynomial.X ^ p)) = (φ q).comp (Polynomial.X ^ p) := by
      intro q
      simp [φ, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
    rw [map_pow, hcomp]
    induction f using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [map_add, add_pow_char, ih1, ih2, Polynomial.add_comp]
    | monomial n c =>
      change (Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.monomial n c)) ^ p =
        (Polynomial.map (Int.castRingHom (ZMod p)) (Polynomial.monomial n c)).comp (Polynomial.X ^ p)
      simp only [Polynomial.map_monomial, Polynomial.monomial_pow, Polynomial.monomial_comp,
        ZMod.pow_card, ← pow_mul, mul_comm]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
  have hsub : φ (f ^ p - f.comp (Polynomial.X ^ p)) = 0 := by
    rw [map_sub, hchar, sub_self]
  have hdvd : ∀ i : ℕ, (p : ℤ) ∣ (f ^ p - f.comp (Polynomial.X ^ p)).coeff i := by
    intro i
    have hi := congrArg (fun q => q.coeff i) hsub
    simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
  refine ⟨∑ i ∈ (f ^ p - f.comp (Polynomial.X ^ p)).support,
      Polynomial.monomial i ((f ^ p - f.comp (Polynomial.X ^ p)).coeff i / (p : ℤ)), ?_⟩
  apply eq_add_of_sub_eq'
  ext i
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  by_cases hi : i ∈ (f ^ p - f.comp (Polynomial.X ^ p)).support
  · rw [Finset.sum_eq_single i]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte]
      exact (Int.mul_ediv_cancel' (hdvd i)).symm
    · intro j _ hji
      simp [Polynomial.coeff_monomial, hji]
    · intro h; exact (h hi).elim
  · have hc0 : (f ^ p - f.comp (Polynomial.X ^ p)).coeff i = 0 :=
      Polynomial.notMem_support_iff.mp hi
    rw [hc0]
    have hsum0 : ∑ j ∈ (f ^ p - f.comp (Polynomial.X ^ p)).support,
        (Polynomial.monomial j ((f ^ p - f.comp (Polynomial.X ^ p)).coeff j / (p : ℤ))).coeff i = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [Polynomial.coeff_monomial, hji]
    rw [hsum0, mul_zero]

private lemma poly_pow_congr_step {p k : ℕ} (hk : 1 ≤ k)
    {A B : Polynomial ℤ} (h : ∃ C, A = B + Polynomial.C ((p : ℤ) ^ k) * C) :
    ∃ D, A ^ p = B ^ p + Polynomial.C ((p : ℤ) ^ (k + 1)) * D := by
  obtain ⟨C, rfl⟩ := h
  rw [add_comm B (Polynomial.C ((p : ℤ) ^ k) * C), add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, tsub_zero, mul_one]
  rw [add_comm]
  have hterm : ∀ j ∈ Finset.range p,
      ∃ E : Polynomial ℤ,
        (Polynomial.C ((p : ℤ) ^ k) * C) ^ (j + 1) * B ^ (p - (j + 1)) * (p.choose (j + 1) : Polynomial ℤ) =
        Polynomial.C ((p : ℤ) ^ (k + 1)) * E := by
    intro j _
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
    · refine ⟨C * B ^ (p - 1), ?_⟩
      simp only [zero_add, pow_one, Nat.choose_one_right]
      rw [show ((p : ℕ) : Polynomial ℤ) = Polynomial.C (p : ℤ) by simp]
      rw [pow_succ, map_mul]
      ring
    · have hexp : k + 1 ≤ k * (j + 1) := by nlinarith
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hexp
      refine ⟨Polynomial.C ((p : ℤ) ^ d) * C ^ (j + 1) * B ^ (p - (j + 1)) * (p.choose (j + 1) : Polynomial ℤ), ?_⟩
      rw [mul_pow, ← map_pow, ← pow_mul, hd, pow_add, map_mul]
      ring
  have hdiv : ∀ s : Finset ℕ, (∀ j ∈ s, j < p) →
      ∃ S : Polynomial ℤ,
        ∑ j ∈ s,
          (Polynomial.C ((p : ℤ) ^ k) * C) ^ (j + 1) * B ^ (p - (j + 1)) * (p.choose (j + 1) : Polynomial ℤ) =
        Polynomial.C ((p : ℤ) ^ (k + 1)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨S1, hS1⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
      obtain ⟨E, hE⟩ := hterm a (Finset.mem_range.mpr (hs a (Finset.mem_insert_self a s)))
      refine ⟨E + S1, ?_⟩
      rw [Finset.sum_insert ha, hE, hS1, mul_add]
  obtain ⟨S, hS⟩ := hdiv (Finset.range p) fun j hj => Finset.mem_range.mp hj
  exact ⟨S, by rw [hS]⟩

private lemma coeff_comp_X_pow_mul' {p : ℕ} (hp : 0 < p) (q : Polynomial ℤ) (m : ℕ) :
    (q.comp (Polynomial.X ^ p)).coeff (p * m) = q.coeff m := by
  induction q using Polynomial.induction_on' with
  | add q1 q2 ih1 ih2 =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih1, ih2]
  | monomial n c =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    have hiff : p * m = p * n ↔ m = n := ⟨Nat.eq_of_mul_eq_mul_left hp, fun h => by rw [h]⟩
    have hiff' : n = m ↔ m = n := eq_comm
    by_cases h : m = n
    · simp [h]
    · have h1 : p * m ≠ p * n := mt hiff.mp h
      have h2 : n ≠ m := mt hiff'.mp h
      simp [h1, h2]

private lemma gauss_congr_T (p n k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ((p : ℤ) ^ k) ∣ (T (n * p ^ k) - T (n * p ^ (k - 1))) := by
  let f : Polynomial ℤ := 1 + Polynomial.X + Polynomial.X ^ 2
  have hpk : ∀ m : ℕ, 1 ≤ m →
      ∃ Q : Polynomial ℤ, f ^ (p ^ m) = (f.comp (Polynomial.X ^ p)) ^ (p ^ (m - 1)) +
        Polynomial.C ((p : ℤ) ^ m) * Q := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simpa using poly_pow_prime_mod p hp f
      · obtain ⟨Q, hQ⟩ := ih hmpos
        obtain ⟨D, hD⟩ := poly_pow_congr_step hmpos ⟨Q, hQ⟩
        refine ⟨D, ?_⟩
        rw [pow_succ, pow_mul, hD, ← pow_mul, ← pow_succ]
        have : m - 1 + 1 = m := by omega
        rw [this]
        simp
  obtain ⟨Q, hQ⟩ := hpk k hk
  have hpow : ∀ m : ℕ, ∃ R : Polynomial ℤ,
      (f ^ (p ^ k)) ^ m = ((f.comp (Polynomial.X ^ p)) ^ (p ^ (k - 1))) ^ m +
        Polynomial.C ((p : ℤ) ^ k) * R := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨R * (f.comp (Polynomial.X ^ p)) ^ (p ^ (k - 1)) +
        ((f.comp (Polynomial.X ^ p)) ^ (p ^ (k - 1))) ^ m * Q +
        Polynomial.C ((p : ℤ) ^ k) * R * Q, ?_⟩
      rw [pow_succ, pow_succ, hR, hQ]
      ring
  obtain ⟨R, hR⟩ := hpow n
  have hnp : f ^ (n * p ^ k) = (f.comp (Polynomial.X ^ p)) ^ (n * p ^ (k - 1)) +
      Polynomial.C ((p : ℤ) ^ k) * R := by
    rw [mul_comm n (p ^ k), pow_mul, mul_comm n (p ^ (k - 1)), pow_mul]
    exact hR
  have hc := congrArg (fun q => q.coeff (n * p ^ k)) hnp
  have hcomp_coeff : ((f.comp (Polynomial.X ^ p)) ^ (n * p ^ (k - 1))).coeff (n * p ^ k) =
      T (n * p ^ (k - 1)) := by
    rw [← Polynomial.pow_comp]
    have h2 : n * p ^ k = p * (n * p ^ (k - 1)) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    rw [h2, coeff_comp_X_pow_mul' hp.pos]
    rfl
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hcomp_coeff] at hc
  refine ⟨R.coeff (n * p ^ k), ?_⟩
  change (f ^ (n * p ^ k)).coeff (n * p ^ k) - T (n * p ^ (k - 1)) = _
  linarith

/-! ### 2. Two-term recurrence for T(n) and three-term recurrence for a(n) -/

private lemma T_coeff_symm (n m : ℕ) (hm : m ≤ 2 * n) :
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n).coeff m =
    ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n).coeff (2 * n - m) := by
  let f : Polynomial ℤ := 1 + Polynomial.X + Polynomial.X ^ 2
  have hdeg1 : f.natDegree = 2 := by simp only [f]; compute_degree!
  have hf : f.reverse = f := by
    ext k
    rw [Polynomial.coeff_reverse, hdeg1]
    rcases lt_or_ge k 3 with hk | hk
    · interval_cases k
      · simp [f, revAt_le (by omega : 0 ≤ 2), Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · simp [f, revAt_le (by omega : 1 ≤ 2), Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      · simp [f, revAt_le (by omega : 2 ≤ 2), Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    · rw [revAt_eq_self_of_lt (by omega : 2 < k)]
  have hrev : ∀ j : ℕ, (f ^ j).reverse = f ^ j := by
    intro j
    induction j with
    | zero => simp [Polynomial.reverse]
    | succ j ih =>
      rw [pow_succ, Polynomial.reverse_mul_of_domain, ih, hf]
  have hdeg : (f ^ n).natDegree = 2 * n := by
    have hlead : f.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg1]
      simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    rw [hlead.natDegree_pow, hdeg1]; ring
  have hc := congrArg (fun q => q.coeff m) (hrev n)
  rw [Polynomial.coeff_reverse, hdeg, revAt_le hm] at hc
  exact hc.symm

private lemma T_zero : T 0 = 1 := by simp [T]
private lemma T_one : T 1 = 1 := by simp [T, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
private lemma T_two : T 2 = 3 := by
  unfold T
  rw [sq]
  have h4 : (Polynomial.X ^ 2 * Polynomial.X ^ 2 : Polynomial ℤ) = Polynomial.X ^ 4 := by ring
  simp only [add_mul, mul_add, one_mul, mul_one, h4, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_mul_X]
  norm_num

private lemma T_rec (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℤ) + 1) * T (n + 1) = (2 * (n : ℤ) + 1) * T n + 3 * (n : ℤ) * T (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [show 1 + 1 = 2 from rfl, show 1 - 1 = 0 from rfl, T_two, T_one, T_zero]
    norm_num
  let f : Polynomial ℤ := 1 + Polynomial.X + Polynomial.X ^ 2
  let c : ℕ → ℕ → ℤ := fun m k => (f ^ m).coeff k
  have hc_step : ∀ m k : ℕ, c (m + 1) (k + 2) = c m (k + 2) + c m (k + 1) + c m k := by
    intro m k
    have hmul : f ^ (m + 1) = f ^ m + f ^ m * Polynomial.X + f ^ m * Polynomial.X ^ 2 := by
      rw [pow_succ]; simp only [f]; ring
    simp only [c, hmul, Polynomial.coeff_add, Polynomial.coeff_mul_X, Polynomial.coeff_mul_X_pow]
  have hderiv : ∀ m : ℕ, Polynomial.derivative (f ^ (m + 1)) =
      Polynomial.C ((m : ℤ) + 1) * (f ^ m + Polynomial.C 2 * (f ^ m * Polynomial.X)) := by
    intro m
    rw [Polynomial.derivative_pow]
    have hdf : Polynomial.derivative f = 1 + 2 * Polynomial.X := by
      simp [f, Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X,
        Polynomial.derivative_pow]
    rw [hdf]
    simp only [map_ofNat]
    push_cast
    ring
  have hsym1 : c n (n + 1) = c n (n - 1) := by
    have := T_coeff_symm n (n + 1) (by omega)
    simpa [c, f, show 2 * n - (n + 1) = n - 1 by omega] using this
  have hsym0 : c (n - 1) n = c (n - 1) (n - 2) := by
    have := T_coeff_symm (n - 1) n (by omega)
    simpa [c, f, show 2 * (n - 1) - n = n - 2 by omega] using this
  have h1 : T (n + 1) = T n + 2 * c n (n - 1) := by
    have h := hc_step n (n - 1)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega, hsym1] at h
    change c (n + 1) (n + 1) = c n n + 2 * c n (n - 1)
    linarith
  have h3 : ((n : ℤ) + 1) * c n (n - 1) = (n : ℤ) * (c (n - 1) (n - 2) + 2 * T (n - 1)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hd := congrArg (fun q => q.coeff (m + 1)) (hderiv m)
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X] at hd
    rw [← hsym1, ← hsym0]
    simp only [Nat.add_sub_cancel, c]
    change (((m + 1 : ℕ) : ℤ) + 1) * (f ^ (m + 1)).coeff (m + 2) =
      ((m + 1 : ℕ) : ℤ) * ((f ^ m).coeff (m + 1) + 2 * (f ^ m).coeff m)
    push_cast at hd ⊢
    linarith
  have h4 : T n = T (n - 1) + 2 * c (n - 1) (n - 2) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hd := congrArg (fun q => q.coeff (k + 1)) (hderiv (k + 1))
    rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X] at hd
    have hmul : (((k + 1 : ℕ) : ℤ) + 1) * T (k + 2) =
        (((k + 1 : ℕ) : ℤ) + 1) * (T (k + 1) + 2 * c (k + 1) k) := by
      change (((k + 1 : ℕ) : ℤ) + 1) * (f ^ (k + 2)).coeff (k + 2) =
        (((k + 1 : ℕ) : ℤ) + 1) * ((f ^ (k + 1)).coeff (k + 1) + 2 * (f ^ (k + 1)).coeff k)
      push_cast at hd ⊢
      linarith
    have hne : (((k + 1 : ℕ) : ℤ) + 1) ≠ 0 := by omega
    exact mul_left_cancel₀ hne hmul
  linear_combination ((n : ℤ) + 1) * h1 + 2 * h3 - (n : ℤ) * h4

private lemma a_rec (n : ℕ) (hn : 3 ≤ n) :
    (n : ℤ) ^ 2 * (2 * (n : ℤ) - 3) * a n =
      (7 * (n : ℤ) ^ 2 - 14 * (n : ℤ) + 6) * (2 * (n : ℤ) - 1) * a (n - 1) +
      3 * (7 * (n : ℤ) ^ 2 - 14 * (n : ℤ) + 6) * (2 * (n : ℤ) - 3) * a (n - 2) -
      27 * (2 * (n : ℤ) - 1) * ((n : ℤ) - 2) ^ 2 * a (n - 3) := by
  have r1 := T_rec (n - 1) (by omega)
  have r2 := T_rec (n - 2) (by omega)
  have h1 : n - 1 + 1 = n := by omega
  have h2 : n - 1 - 1 = n - 2 := by omega
  have h3 : n - 2 + 1 = n - 1 := by omega
  have h4 : n - 2 - 1 = n - 3 := by omega
  rw [h1, h2] at r1
  rw [h3, h4] at r2
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [hn1] at r1
  rw [hn2] at r2
  unfold a
  have sq1 : ((n : ℤ) * T n) ^ 2 = ((2 * (n : ℤ) - 1) * T (n - 1) + 3 * ((n : ℤ) - 1) * T (n - 2)) ^ 2 := by
    rw [show (n : ℤ) * T n = ((n : ℤ) - 1 + 1) * T n by ring, r1]; ring
  have sq2 : (3 * ((n : ℤ) - 2) * T (n - 3)) ^ 2 = (((n : ℤ) - 1) * T (n - 1) - (2 * (n : ℤ) - 3) * T (n - 2)) ^ 2 := by
    have : 3 * ((n : ℤ) - 2) * T (n - 3) = ((n : ℤ) - 1) * T (n - 1) - (2 * (n : ℤ) - 3) * T (n - 2) := by
      linarith
    rw [this]
  linear_combination (2 * (n : ℤ) - 3) * sq1 + 3 * (2 * (n : ℤ) - 1) * sq2

/-! ### 3. Zeilberger telescoping for Bala's binomial sum -/

private def F (n k : ℕ) : ℚ :=
  (-3 : ℚ) ^ (n - k) * ((2 * k).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ)

private def B (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), F n k

private def Gcert (n k : ℕ) : ℚ :=
  if k = 0 ∨ n < k then 0
  else -(4 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (k : ℚ) ^ 3 /
    (((n : ℚ) + (k : ℚ)) * ((n : ℚ) + (k : ℚ) - 1) * ((n : ℚ) + (k : ℚ) - 2))) * F n k

private lemma F_eq_zero_of_lt {n k : ℕ} (h : n < k) : F n k = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt h]

private lemma choose_succ_left_rat (m k : ℕ) (h : k ≤ m) :
    ((m + 1).choose k : ℚ) * (((m + 1 : ℕ) : ℚ) - (k : ℚ)) = ((m + 1 : ℕ) : ℚ) * (m.choose k : ℚ) := by
  have h1 : (m + 1).choose k * (m + 1 - k) = (m + 1) * m.choose k := by
    have ha := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 1 by omega)
    have hb := Nat.choose_mul_factorial_mul_factorial h
    have hc : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
      rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]
    have hd : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    have hmul : (m + 1).choose k * (m + 1 - k) * (k.factorial * (m - k).factorial) =
        (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by
      calc (m + 1).choose k * (m + 1 - k) * (k.factorial * (m - k).factorial)
          = (m + 1).choose k * k.factorial * ((m + 1 - k) * (m - k).factorial) := by ring
        _ = (m + 1).choose k * k.factorial * (m + 1 - k).factorial := by rw [← hc]
        _ = (m + 1).factorial := ha
        _ = (m + 1) * m.factorial := hd
        _ = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by rw [hb]
        _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  have hcast : (((m + 1).choose k * (m + 1 - k) : ℕ) : ℚ) = (((m + 1) * m.choose k : ℕ) : ℚ) := by
    exact_mod_cast h1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ m + 1)] at hcast
  exact hcast

private lemma F_pred (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    F (n - 1) k = -(((n : ℚ) - (k : ℚ)) / (3 * ((n : ℚ) + (k : ℚ)))) * F n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [F_eq_zero_of_lt (by omega : m < m + 1)]
    push_cast; ring
  · have hkm : k ≤ m := by omega
    have h1 := choose_succ_left_rat m k hkm
    have h2 := choose_succ_left_rat (m + k) k (by omega)
    have h2' : ((m + 1 + k).choose k : ℚ) * (((m + 1 : ℕ) : ℚ)) =
        (((m + 1 + k : ℕ) : ℚ)) * ((m + k).choose k : ℚ) := by
      have hsub : (((m + k + 1 : ℕ) : ℚ) - (k : ℚ)) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [show m + 1 + k = m + k + 1 by omega]
      rw [← hsub]; exact h2
    have hpow : (-3 : ℚ) ^ (m + 1 - k) = (-3 : ℚ) * (-3 : ℚ) ^ (m - k) := by
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']
    unfold F
    rw [hpow]
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hmk : ((m + 1 : ℕ) : ℚ) + (k : ℚ) ≠ 0 := by positivity
    have h1' : (m.choose k : ℚ) = ((m + 1).choose k : ℚ) * (((m + 1 : ℕ) : ℚ) - (k : ℚ)) / ((m + 1 : ℕ) : ℚ) := by
      rw [eq_div_iff hm1, mul_comm]; exact h1.symm
    have h2'' : ((m + k).choose k : ℚ) = ((m + 1 + k).choose k : ℚ) * ((m + 1 : ℕ) : ℚ) / (((m + 1 + k : ℕ) : ℚ)) := by
      have hmk' : ((m + 1 + k : ℕ) : ℚ) ≠ 0 := by positivity
      rw [eq_div_iff hmk', mul_comm]; exact h2'.symm
    rw [h1', h2'']
    push_cast
    field_simp [hm1, hmk]

private lemma F_succ_k (n k : ℕ) (hk : k ≤ n) :
    F n (k + 1) = -(2 * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) * ((n : ℚ) + (k : ℚ) + 1) /
      (3 * ((k : ℚ) + 1) ^ 3)) * F n k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [F_eq_zero_of_lt (by omega : k < k + 1)]
    ring
  · have hc1 : (((2 * (k + 1)).choose (k + 1) : ℚ)) * ((k : ℚ) + 1) =
        2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
      have hnat : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        have h3 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have h4 : (2 * (k + 1) - (k + 1)) = k + 1 := by omega
        have h5 : 2 * k - k = k := by omega
        rw [h4] at h1; rw [h5] at h2
        have hmul : (2 * (k + 1)).choose (k + 1) * (k + 1) * (k.factorial * (k + 1).factorial) =
            2 * (2 * k + 1) * (2 * k).choose k * (k.factorial * (k + 1).factorial) := by
          calc (2 * (k + 1)).choose (k + 1) * (k + 1) * (k.factorial * (k + 1).factorial)
              = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k.factorial) * (k + 1).factorial := by ring
            _ = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by
                rw [← Nat.factorial_succ]
            _ = (2 * (k + 1)).factorial := h1
            _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := h3
            _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by rw [h2]
            _ = 2 * (2 * k + 1) * (2 * k).choose k * (k.factorial * ((k + 1) * k.factorial)) := by ring
            _ = 2 * (2 * k + 1) * (2 * k).choose k * (k.factorial * (k + 1).factorial) := by
                rw [← Nat.factorial_succ]
        exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
      exact_mod_cast hnat
    have hc2 : (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (n.choose k : ℚ) * ((n : ℚ) - (k : ℚ)) := by
      have := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq n k)
      push_cast [Nat.cast_sub (le_of_lt hlt)] at this
      linarith
    have hc3 : ((n + (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
        ((n + k).choose k : ℚ) * ((n : ℚ) + (k : ℚ) + 1) := by
      have := congrArg (Nat.cast (R := ℚ)) (Nat.add_one_mul_choose_eq (n + k) k)
      rw [show n + k + 1 = n + (k + 1) by omega] at this
      push_cast at this
      linarith
    have hpow : (-3 : ℚ) ^ (n - k) = (-3 : ℚ) * (-3 : ℚ) ^ (n - (k + 1)) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ']
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    unfold F
    rw [hpow]
    have e1 : ((2 * (k + 1)).choose (k + 1) : ℚ) = 2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) / ((k : ℚ) + 1) :=
      eq_div_of_mul_eq hk1 hc1
    have e2 : (n.choose (k + 1) : ℚ) = (n.choose k : ℚ) * ((n : ℚ) - (k : ℚ)) / ((k : ℚ) + 1) :=
      eq_div_of_mul_eq hk1 hc2
    have e3 : ((n + (k + 1)).choose (k + 1) : ℚ) = ((n + k).choose k : ℚ) * ((n : ℚ) + (k : ℚ) + 1) / ((k : ℚ) + 1) :=
      eq_div_of_mul_eq hk1 hc3
    rw [e1, e2, e3]
    field_simp [hk1]

private lemma zeilberger_step (n k : ℕ) (hn : 3 ≤ n) (hk : k ≤ n) :
    (n : ℚ) ^ 2 * (2 * (n : ℚ) - 3) * F n k -
      (7 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 6) * (2 * (n : ℚ) - 1) * F (n - 1) k -
      3 * (7 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 6) * (2 * (n : ℚ) - 3) * F (n - 2) k +
      27 * (2 * (n : ℚ) - 1) * ((n : ℚ) - 2) ^ 2 * F (n - 3) k =
    Gcert n (k + 1) - Gcert n k := by
  have hd1 : ((n : ℚ) + (k : ℚ)) ≠ 0 := by positivity
  have hd2 : ((n : ℚ) + (k : ℚ) - 1) ≠ 0 := by
    have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hd3 : ((n : ℚ) + (k : ℚ) - 2) ≠ 0 := by
    have : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have h1 : F (n - 1) k = -(((n : ℚ) - (k : ℚ)) / (3 * ((n : ℚ) + (k : ℚ)))) * F n k :=
    F_pred n k (by omega) hk
  have h2 : F (n - 2) k = (((n : ℚ) - (k : ℚ)) * ((n : ℚ) - (k : ℚ) - 1) /
      (9 * ((n : ℚ) + (k : ℚ)) * ((n : ℚ) + (k : ℚ) - 1))) * F n k := by
    rcases le_or_gt k (n - 1) with hle | hgt
    · have ha := F_pred (n - 1) k (by omega) hle
      rw [show n - 1 - 1 = n - 2 by omega, h1] at ha
      rw [ha, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [show (n : ℚ) - 1 + (k : ℚ) = (n : ℚ) + (k : ℚ) - 1 by ring]
      field_simp [hd1, hd2]; ring
    · have hkn : k = n := by omega
      subst hkn
      rw [F_eq_zero_of_lt (by omega : k - 2 < k)]
      ring
  have h3 : F (n - 3) k = -(((n : ℚ) - (k : ℚ)) * ((n : ℚ) - (k : ℚ) - 1) * ((n : ℚ) - (k : ℚ) - 2) /
      (27 * ((n : ℚ) + (k : ℚ)) * ((n : ℚ) + (k : ℚ) - 1) * ((n : ℚ) + (k : ℚ) - 2))) * F n k := by
    rcases le_or_gt k (n - 2) with hle | hgt
    · have ha := F_pred (n - 2) k (by omega) hle
      rw [show n - 2 - 1 = n - 3 by omega, h2] at ha
      rw [ha, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      rw [show (n : ℚ) - 2 + (k : ℚ) = (n : ℚ) + (k : ℚ) - 2 by ring]
      field_simp [hd1, hd2, hd3]; ring
    · have hdisj : k = n ∨ k = n - 1 := by omega
      rw [F_eq_zero_of_lt (by omega : n - 3 < k)]
      rcases hdisj with rfl | rfl
      · ring
      · rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  have hGk : Gcert n k =
      -(4 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (k : ℚ) ^ 3 /
        (((n : ℚ) + (k : ℚ)) * ((n : ℚ) + (k : ℚ) - 1) * ((n : ℚ) + (k : ℚ) - 2))) * F n k := by
    unfold Gcert
    split_ifs with hc
    · rcases hc with rfl | hgt
      · simp
      · omega
    · rfl
  have hGk1 : Gcert n (k + 1) =
      (8 * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 3) * (2 * (k : ℚ) + 1) * ((n : ℚ) - (k : ℚ)) /
        (3 * ((n : ℚ) + (k : ℚ)) * ((n : ℚ) + (k : ℚ) - 1))) * F n k := by
    by_cases hkn : k = n
    · subst hkn
      have hlt : k < k + 1 := Nat.lt_succ_self k
      simp [Gcert, hlt]
    · have hle : ¬ (k + 1 = 0 ∨ n < k + 1) := by omega
      unfold Gcert
      rw [if_neg hle, F_succ_k n k hk]
      have hd0 : ((n : ℚ) + (k : ℚ) + 1) ≠ 0 := by positivity
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [show (n : ℚ) + ((k : ℚ) + 1) - 1 = (n : ℚ) + (k : ℚ) by ring,
          show (n : ℚ) + ((k : ℚ) + 1) - 2 = (n : ℚ) + (k : ℚ) - 1 by ring,
          show (n : ℚ) + ((k : ℚ) + 1) = (n : ℚ) + (k : ℚ) + 1 by ring]
      field_simp [hd0, hk1, hd1, hd2]; ring
  rw [h1, h2, h3, hGk, hGk1]
  field_simp [hd1, hd2, hd3]
  ring

private lemma B_rec (n : ℕ) (hn : 3 ≤ n) :
    (n : ℚ) ^ 2 * (2 * (n : ℚ) - 3) * B n =
      (7 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 6) * (2 * (n : ℚ) - 1) * B (n - 1) +
      3 * (7 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 6) * (2 * (n : ℚ) - 3) * B (n - 2) -
      27 * (2 * (n : ℚ) - 1) * ((n : ℚ) - 2) ^ 2 * B (n - 3) := by
  have hBext : ∀ m : ℕ, m ≤ n → B m = ∑ k ∈ Finset.range (n + 1), F m k := by
    intro m hm
    unfold B
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) fun k _ hkm => ?_
    simp only [Finset.mem_range, not_lt] at hkm
    exact F_eq_zero_of_lt hkm
  have hsum : ∑ k ∈ Finset.range (n + 1),
      ((n : ℚ) ^ 2 * (2 * (n : ℚ) - 3) * F n k -
        (7 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 6) * (2 * (n : ℚ) - 1) * F (n - 1) k -
        3 * (7 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 6) * (2 * (n : ℚ) - 3) * F (n - 2) k +
        27 * (2 * (n : ℚ) - 1) * ((n : ℚ) - 2) ^ 2 * F (n - 3) k) =
      Gcert n (n + 1) - Gcert n 0 := by
    calc ∑ k ∈ Finset.range (n + 1),
          ((n : ℚ) ^ 2 * (2 * (n : ℚ) - 3) * F n k -
            (7 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 6) * (2 * (n : ℚ) - 1) * F (n - 1) k -
            3 * (7 * (n : ℚ) ^ 2 - 14 * (n : ℚ) + 6) * (2 * (n : ℚ) - 3) * F (n - 2) k +
            27 * (2 * (n : ℚ) - 1) * ((n : ℚ) - 2) ^ 2 * F (n - 3) k)
        = ∑ k ∈ Finset.range (n + 1), (Gcert n (k + 1) - Gcert n k) :=
          Finset.sum_congr rfl fun k hk => zeilberger_step n k hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ = Gcert n (n + 1) - Gcert n 0 := Finset.sum_range_sub (Gcert n) (n + 1)
  have hG0 : Gcert n 0 = 0 := by simp [Gcert]
  have hGn1 : Gcert n (n + 1) = 0 := by simp [Gcert]
  rw [hGn1, hG0, sub_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← hBext n le_rfl, ← hBext (n - 1) (by omega), ← hBext (n - 2) (by omega),
    ← hBext (n - 3) (by omega)] at hsum
  linarith

private lemma a_eq_B (n : ℕ) : (a n : ℚ) = B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [a, T_zero, B, F]
    | 1 =>
      rw [a, T_one]
      unfold B F
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num
    | 2 =>
      rw [a, T_two]
      unfold B F
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [show (4 : ℕ).choose 2 = 6 by decide]
      norm_num
    | m + 3 =>
      have ha := congrArg (Int.cast (R := ℚ)) (a_rec (m + 3) (by omega))
      have hB := B_rec (m + 3) (by omega)
      have h1 : m + 3 - 1 = m + 2 := by omega
      have h2 : m + 3 - 2 = m + 1 := by omega
      have h3 : m + 3 - 3 = m := by omega
      rw [h1, h2, h3] at ha hB
      push_cast at ha
      rw [ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega)] at ha
      have hpos : (((m + 3 : ℕ) : ℚ) ^ 2 * (2 * ((m + 3 : ℕ) : ℚ) - 3)) ≠ 0 := by
        push_cast
        have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
        nlinarith
      apply mul_left_cancel₀ hpos
      push_cast at ha hB ⊢
      linarith

/-! ### 4. Generating function identity -/

private lemma invOneAddThreeX_mul : (1 + 3 * PowerSeries.X) * invOneAddThreeX = 1 := by
  ext n
  have h1 : (1 + 3 * PowerSeries.X) * invOneAddThreeX =
      invOneAddThreeX + PowerSeries.C (3 : ℤ) * (PowerSeries.X * invOneAddThreeX) := by
    simp only [map_ofNat]; ring
  rw [h1]
  cases n with
  | zero =>
    simp [invOneAddThreeX]
  | succ m =>
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      invOneAddThreeX, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
    rw [pow_succ]
    ring

private lemma hockey_stick (d m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (d + j).choose j = (d + 1 + m).choose m := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ihm, show d + 1 + (m + 1) = (d + 1 + m) + 1 by omega,
      Nat.choose_succ_succ, show d + (m + 1) = d + 1 + m by omega]

private lemma coeff_invOneAddThreeX_pow (d m : ℕ) :
    PowerSeries.coeff m (invOneAddThreeX ^ (d + 1)) = (-3 : ℤ) ^ m * ((d + m).choose m : ℤ) := by
  induction d generalizing m with
  | zero =>
    simp [invOneAddThreeX]
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        PowerSeries.coeff p.1 (invOneAddThreeX ^ (d + 1)) * PowerSeries.coeff p.2 invOneAddThreeX =
        (-3 : ℤ) ^ m * ∑ j ∈ Finset.range (m + 1), ((d + j).choose j : ℤ) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (invOneAddThreeX ^ (d + 1)) * PowerSeries.coeff b invOneAddThreeX)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih j]
      simp only [invOneAddThreeX, PowerSeries.coeff_mk]
      have hpow : (-3 : ℤ) ^ j * (-3 : ℤ) ^ (m - j) = (-3 : ℤ) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hjm]
      rw [mul_right_comm, hpow]
    rw [hsum]
    congr 1
    exact_mod_cast hockey_stick d m

private lemma gf_identity (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff n
        (PowerSeries.C (((2 * k).choose k : ℤ) ^ 2) *
          PowerSeries.X ^ k * invOneAddThreeX ^ (2 * k + 1)) := by
  have haB : a n = ∑ k ∈ Finset.range (n + 1),
      (-3 : ℤ) ^ (n - k) * ((2 * k).choose k : ℤ) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) := by
    have h := a_eq_B n
    unfold B F at h
    exact_mod_cast h
  rw [haB]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  conv_rhs => rw [mul_assoc, PowerSeries.coeff_C_mul]
  have hXpow : ∀ (j m : ℕ) (r : PowerSeries ℤ), j ≤ m →
      PowerSeries.coeff m (PowerSeries.X ^ j * r) = PowerSeries.coeff (m - j) r := by
    intro j
    induction j with
    | zero => intro m r _; simp
    | succ j ih =>
      intro m r hjm
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih m' r (by omega)]
      simp
  rw [hXpow k n _ hkn, coeff_invOneAddThreeX_pow, show 2 * k + (n - k) = n + k by omega]
  have hcomb : (2 * k).choose k * (n + k).choose (n - k) = n.choose k * (n + k).choose k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ n + k by omega)
    have h3 := Nat.choose_mul_factorial_mul_factorial hkn
    have h4 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
    rw [show 2 * k - k = k by omega] at h1
    rw [show n + k - (n - k) = 2 * k by omega] at h2
    rw [show n + k - k = n by omega] at h4
    have hmul : (2 * k).choose k * (n + k).choose (n - k) * ((2 * k).factorial * k.factorial * k.factorial * (n - k).factorial * n.factorial) =
        n.choose k * (n + k).choose k * ((2 * k).factorial * k.factorial * k.factorial * (n - k).factorial * n.factorial) := by
      calc (2 * k).choose k * (n + k).choose (n - k) * ((2 * k).factorial * k.factorial * k.factorial * (n - k).factorial * n.factorial)
          = ((2 * k).choose k * k.factorial * k.factorial) * ((n + k).choose (n - k) * (n - k).factorial * (2 * k).factorial) * n.factorial := by ring
        _ = (2 * k).factorial * (n + k).factorial * n.factorial := by rw [h1, h2]
        _ = (2 * k).factorial * ((n + k).choose k * k.factorial * n.factorial) * (n.choose k * k.factorial * (n - k).factorial) := by rw [h3, h4]
        _ = n.choose k * (n + k).choose k * ((2 * k).factorial * k.factorial * k.factorial * (n - k).factorial * n.factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
  have hcomb' : ((2 * k).choose k : ℤ) * ((n + k).choose (n - k) : ℤ) =
      (n.choose k : ℤ) * ((n + k).choose k : ℤ) := by exact_mod_cast hcomb
  linear_combination -((-3 : ℤ) ^ (n - k) * ((2 * k).choose k : ℤ)) * hcomb'

private theorem gauss_congr_a :
    ∀ p n k : ℕ, p.Prime → 0 < n → 0 < k →
      ((p : ℤ) ^ k) ∣ (a (n * p ^ k) - a (n * p ^ (k - 1))) := by
  intro p n k hp _ hk
  have hT := gauss_congr_T p n k hp hk
  unfold a
  have hfac : T (n * p ^ k) ^ 2 - T (n * p ^ (k - 1)) ^ 2 =
      (T (n * p ^ k) - T (n * p ^ (k - 1))) *
        (T (n * p ^ k) + T (n * p ^ (k - 1))) := by ring
  rw [hfac]
  exact dvd_mul_of_dvd_left hT _

private theorem binom_sum (n : ℕ) :
    a n = ∑ k ∈ Finset.range (n + 1),
      (-3 : ℤ) ^ (n - k) * ((2 * k).choose k : ℤ) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) := by
  have h := a_eq_B n
  unfold B F at h
  exact_mod_cast h

private theorem init_vals : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [a, T_zero]
  · simp [a, T_one]
  · simp [a, T_two]

end OMA.P_oeis_a168597_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a168597_c2.main :=
  ⟨OMA.P_oeis_a168597_c2.supercongr_p_ge_5,
   OMA.P_oeis_a168597_c2.gauss_congr_a,
   OMA.P_oeis_a168597_c2.binom_sum,
   ⟨OMA.P_oeis_a168597_c2.init_vals, OMA.P_oeis_a168597_c2.a_rec⟩,
   ⟨OMA.P_oeis_a168597_c2.invOneAddThreeX_mul, OMA.P_oeis_a168597_c2.gf_identity⟩⟩
