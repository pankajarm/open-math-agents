import OMAStatements.S_oeis_a268301_c2
import Mathlib

open PowerSeries Finset

/-! Proof of the A268301 completing edition. Part (i) is the proof now on upstream main
(proofs/oeis-a268301.lean, first proof by Volkopat in PR #27313), copied with the target restated.
The additions (existence and uniqueness of A, integrality of a(n), part (2)) use w = x*A + 1/A:
the equation becomes one for w over the integers, solved by a fixed-point lemma. -/

noncomputable section

namespace A268301C2Aux

variable {R : Type} [CommRing R]

theorem eq_of_dvd_all {f g : PowerSeries R} (h : ∀ m : ℕ, (X : PowerSeries R) ^ m ∣ f - g) :
    f = g := by
  rw [← sub_eq_zero]
  ext r
  rw [map_zero]
  exact X_pow_dvd_iff.mp (h (r + 1)) r (Nat.lt_succ_self r)

/-- A map that gains one order of contact has at most one fixed point. -/
theorem fix_unique (T : PowerSeries R → PowerSeries R)
    (hT : ∀ (m : ℕ) (f g : PowerSeries R), X ^ m ∣ f - g → X ^ (m + 1) ∣ T f - T g)
    {f g : PowerSeries R} (hf : T f = f) (hg : T g = g) : f = g := by
  apply eq_of_dvd_all
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have := hT m f g ih
    rwa [hf, hg] at this

/-- ... and it has one. -/
theorem fix_exists (T : PowerSeries R → PowerSeries R)
    (hT : ∀ (m : ℕ) (f g : PowerSeries R), X ^ m ∣ f - g → X ^ (m + 1) ∣ T f - T g) :
    ∃ f, T f = f := by
  let s : ℕ → PowerSeries R := fun m => T^[m] 0
  have s_succ : ∀ m, s (m + 1) = T (s m) := fun m => Function.iterate_succ_apply' T m 0
  have h1 : ∀ m, X ^ m ∣ s (m + 1) - s m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [s_succ (m + 1), s_succ m]
      rw [s_succ m] at ih
      exact hT m _ _ ih
  have h2 : ∀ m k, X ^ m ∣ s (m + k) - s m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : s (m + (k + 1)) - s m = (s (m + k + 1) - s (m + k)) + (s (m + k) - s m) := by
        rw [← add_assoc]; ring
      rw [e]
      exact dvd_add (dvd_trans (pow_dvd_pow X (Nat.le_add_right m k)) (h1 (m + k))) ih
  let f : PowerSeries R := mk fun j => coeff j (s (j + 1))
  have h3 : ∀ m, X ^ m ∣ f - s m := by
    intro m
    rw [X_pow_dvd_iff]
    intro j hj
    rw [map_sub, coeff_mk]
    obtain ⟨k, rfl⟩ : ∃ k, m = (j + 1) + k := ⟨m - (j + 1), by omega⟩
    have := X_pow_dvd_iff.mp (h2 (j + 1) k) j (Nat.lt_succ_self j)
    rw [map_sub] at this
    rw [sub_eq_zero.mp this, sub_self]
  refine ⟨f, eq_of_dvd_all fun m => ?_⟩
  cases m with
  | zero => simp
  | succ m =>
    have a := hT m f (s m) (h3 m)
    rw [← s_succ m] at a
    have b := h3 (m + 1)
    have : T f - f = (T f - s (m + 1)) - (f - s (m + 1)) := by ring
    rw [this]
    exact dvd_sub a b


/-- The n-th factor written with w = x A + 1/A. -/
def fac (W : PowerSeries R) (n : ℕ) : PowerSeries R :=
  (1 - X ^ n) * (1 - X ^ (n - 1) * W + X ^ (2 * n - 1))

def G (N : ℕ) (W : PowerSeries R) : PowerSeries R := ∏ n ∈ Icc 1 N, fac W n

theorem G_succ (N : ℕ) (W : PowerSeries R) : G (N + 1) W = G N W * fac W (N + 1) :=
  prod_Icc_succ_top (by omega) _

theorem G_one (W : PowerSeries R) : G 1 W = (1 - X) * (1 - W + X) := by
  simp [G, fac]

/-- Linearisation: changing W by D = O(x^m) changes G by -D modulo x^(m+1). -/
theorem G_key (m : ℕ) (W W' : PowerSeries R) (h : X ^ m ∣ W - W') :
    ∀ N, 1 ≤ N → X ^ (m + 1) ∣ G N W - G N W' + (W - W') := by
  obtain ⟨V, hV⟩ := h
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [G_one, G_one]
    exact ⟨V, by linear_combination X * hV⟩
  | succ N hN ih =>
    obtain ⟨Z, hZ⟩ := ih
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [G_succ (M + 1) W, G_succ (M + 1) W']
    have e1 : fac W (M + 1 + 1) = (1 - X ^ (M + 2)) * (1 - X ^ (M + 1) * W + X ^ (2 * M + 3)) := by
      simp only [fac]; congr 3
    have e2 : fac W' (M + 1 + 1) = (1 - X ^ (M + 2)) * (1 - X ^ (M + 1) * W' + X ^ (2 * M + 3)) := by
      simp only [fac]; congr 3
    rw [e1, e2]
    have hG : G (M + 1) W = G (M + 1) W' - (W - W') + X ^ (m + 1) * Z := by
      linear_combination hZ
    rw [hG]
    set g' := G (M + 1) W'
    set E : PowerSeries R := - X ^ M * W + X ^ (2 * M + 2) - X ^ (M + 1) + X ^ (2 * M + 2) * W
      - X ^ (3 * M + 4)
    refine ⟨Z * ((1 - X ^ (M + 2)) * (1 - X ^ (M + 1) * W + X ^ (2 * M + 3)))
      - g' * (1 - X ^ (M + 2)) * X ^ M * V - V * E, ?_⟩
    linear_combination (-(X * E + g' * (1 - X ^ (M + 2)) * X ^ (M + 1))) * hV

def Ginf (W : PowerSeries R) : PowerSeries R := mk fun r => coeff r (G (r + 1) W)

def TW (W : PowerSeries R) : PowerSeries R := W + Ginf W + 1

def EqW (W : PowerSeries R) : Prop := ∀ r : ℕ, coeff r (G (r + 1) W) = if r = 0 then -1 else 0

theorem TW_contr (m : ℕ) (W W' : PowerSeries R) (h : X ^ m ∣ W - W') :
    X ^ (m + 1) ∣ TW W - TW W' := by
  rw [X_pow_dvd_iff]
  intro j hj
  have k := X_pow_dvd_iff.mp (G_key j W W' (dvd_trans (pow_dvd_pow X (by omega : j ≤ m)) h)
    (j + 1) (by omega)) j (by omega)
  simp only [TW, Ginf, map_sub, map_add, coeff_mk] at k ⊢
  linear_combination k

theorem eqW_iff (W : PowerSeries R) : EqW W ↔ TW W = W := by
  constructor
  · intro h
    have : Ginf W = -1 := by
      ext r
      rw [Ginf, coeff_mk, h r, map_neg, coeff_one]
      split_ifs <;> simp
    simp only [TW, this]; ring
  · intro h r
    have h2 : Ginf W = -1 := by simp only [TW] at h; linear_combination h
    have := congrArg (coeff r) h2
    rw [Ginf, coeff_mk, map_neg, coeff_one] at this
    rw [this]; split_ifs <;> simp

theorem G_map {S : Type} [CommRing S] (φ : R →+* S) (N : ℕ) (W : PowerSeries R) :
    map φ (G N W) = G N (map φ W) := by
  simp [G, fac, map_prod]

theorem eqW_map {S : Type} [CommRing S] (φ : R →+* S) (W : PowerSeries R) (h : EqW W) :
    EqW (map φ W) := by
  intro r
  rw [← G_map, coeff_map, h r]
  split_ifs <;> simp

theorem eqW_const {W : PowerSeries R} (h : EqW W) : constantCoeff W = 2 := by
  have := h 0
  rw [zero_add, G_one, if_pos rfl, coeff_zero_eq_constantCoeff] at this
  simp at this
  linear_combination -this

theorem exists_W : ∃ W : PowerSeries ℤ, EqW W := by
  obtain ⟨W, hW⟩ := fix_exists (R := ℤ) TW TW_contr
  exact ⟨W, (eqW_iff W).mpr hW⟩

def WZ : PowerSeries ℤ := Classical.choose exists_W

theorem WZ_spec : EqW WZ := Classical.choose_spec exists_W

theorem eqW_unique {W W' : PowerSeries R} (h : EqW W) (h' : EqW W') : W = W' :=
  fix_unique TW TW_contr ((eqW_iff W).mp h) ((eqW_iff W').mp h')

/-! ### The series A over ℚ -/

def Wq : PowerSeries ℚ := map (Int.castRingHom ℚ) WZ

theorem Wq_spec : EqW Wq := eqW_map _ _ WZ_spec

theorem Wq_const : constantCoeff Wq = 2 := eqW_const Wq_spec

theorem Wq_ne : constantCoeff Wq ≠ 0 := by rw [Wq_const]; norm_num

def T2 (f : PowerSeries ℚ) : PowerSeries ℚ := Wq⁻¹ * (1 + X * f ^ 2)

theorem T2_contr (m : ℕ) (f g : PowerSeries ℚ) (h : X ^ m ∣ f - g) :
    X ^ (m + 1) ∣ T2 f - T2 g := by
  obtain ⟨V, hV⟩ := h
  exact ⟨Wq⁻¹ * V * (f + g), by simp only [T2]; linear_combination (Wq⁻¹ * X * (f + g)) * hV⟩

theorem T2_iff (f : PowerSeries ℚ) : T2 f = f ↔ f * Wq = 1 + X * f ^ 2 := by
  have hw := PowerSeries.mul_inv_cancel Wq Wq_ne
  constructor
  · intro h
    have h' : Wq⁻¹ * (1 + X * f ^ 2) = f := h
    linear_combination (-Wq) * h' + (1 + X * f ^ 2) * hw
  · intro h
    simp only [T2]
    rw [← h]
    linear_combination f * hw

theorem prod_fac (A : PowerSeries ℚ) (hA : constantCoeff A ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    (1 - X ^ n) * (1 - X ^ n * A) * (1 - X ^ (n - 1) * A⁻¹) = fac (X * A + A⁻¹) n := by
  have ha := PowerSeries.mul_inv_cancel A hA
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [fac, Nat.add_sub_cancel, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  linear_combination (1 - X ^ (k + 1)) * X ^ (2 * k + 1) * ha

theorem isGF_iff (A : PowerSeries ℚ) (hA : constantCoeff A ≠ 0) :
    OMA.S_oeis_a268301_c2.IsGF A ↔ EqW (X * A + A⁻¹) := by
  have e : ∀ r, ∏ n ∈ Icc 1 (r + 1), (1 - X ^ n) * (1 - X ^ n * A) * (1 - X ^ (n - 1) * A⁻¹)
      = G (r + 1) (X * A + A⁻¹) := fun r =>
    prod_congr rfl fun n hn => prod_fac A hA n (mem_Icc.mp hn).1
  simp only [OMA.S_oeis_a268301_c2.IsGF, EqW, e]

theorem isGF_ne {A : PowerSeries ℚ} (h : OMA.S_oeis_a268301_c2.IsGF A) : constantCoeff A ≠ 0 := by
  intro h0
  have hi : A⁻¹ = 0 := PowerSeries.inv_eq_zero.mpr h0
  have := h 0
  simp [hi] at this
  norm_num at this

theorem isGF_W {A : PowerSeries ℚ} (h : OMA.S_oeis_a268301_c2.IsGF A) : X * A + A⁻¹ = Wq :=
  eqW_unique ((isGF_iff A (isGF_ne h)).mp h) Wq_spec

theorem isGF_T2 {A : PowerSeries ℚ} (h : OMA.S_oeis_a268301_c2.IsGF A) : T2 A = A := by
  rw [T2_iff, ← isGF_W h]
  linear_combination (PowerSeries.mul_inv_cancel A (isGF_ne h))

theorem T2_isGF {A : PowerSeries ℚ} (h : T2 A = A) : OMA.S_oeis_a268301_c2.IsGF A := by
  have e := (T2_iff A).mp h
  have hA : constantCoeff A ≠ 0 := by
    intro h0
    have := congrArg constantCoeff e
    simp [h0] at this
  have hi : A⁻¹ = Wq - X * A :=
    (PowerSeries.inv_eq_iff_mul_eq_one hA).mpr (by linear_combination e)
  rw [isGF_iff A hA, hi, show X * A + (Wq - X * A) = Wq by ring]
  exact Wq_spec

theorem existsUnique_A : ∃! A : PowerSeries ℚ, OMA.S_oeis_a268301_c2.IsGF A := by
  obtain ⟨A, hA⟩ := fix_exists T2 T2_contr
  exact ⟨A, T2_isGF hA, fun B hB => fix_unique T2 T2_contr (isGF_T2 hB) hA⟩

/-! ### The integer series B = 2 A(4x) -/

def U : PowerSeries ℤ := mk fun n => if n = 0 then 1 else 2 ^ (2 * n - 1) * coeff n WZ

theorem U_const : constantCoeff U = 1 := by
  simp [U, ← coeff_zero_eq_constantCoeff_apply]

theorem U_two : C (2 : ℤ) * U = rescale 4 WZ := by
  ext n
  rw [coeff_C_mul, coeff_rescale, U, coeff_mk]
  rcases n with _ | n
  · simp [coeff_zero_eq_constantCoeff_apply, eqW_const WZ_spec]
  · rw [if_neg (by omega), show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ (4 : ℤ) n,
      show (4 : ℤ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; norm_num]
    ring

def Ui : PowerSeries ℤ := invOfUnit U 1

theorem U_Ui : U * Ui = 1 := mul_invOfUnit U 1 (by rw [U_const]; rfl)

def T3 (f : PowerSeries ℤ) : PowerSeries ℤ := Ui * (1 + X * f ^ 2)

theorem T3_contr (m : ℕ) (f g : PowerSeries ℤ) (h : X ^ m ∣ f - g) :
    X ^ (m + 1) ∣ T3 f - T3 g := by
  obtain ⟨V, hV⟩ := h
  exact ⟨Ui * V * (f + g), by simp only [T3]; linear_combination (Ui * X * (f + g)) * hV⟩

theorem exists_B : ∃ B : PowerSeries ℤ, T3 B = B := fix_exists T3 T3_contr

def BZ : PowerSeries ℤ := Classical.choose exists_B

theorem BZ_eq : U * BZ = 1 + X * BZ ^ 2 := by
  have h : Ui * (1 + X * BZ ^ 2) = BZ := Classical.choose_spec exists_B
  linear_combination (-U) * h + (1 + X * BZ ^ 2) * U_Ui

theorem BZ_const : constantCoeff BZ = 1 := by
  have := congrArg constantCoeff BZ_eq
  simpa [U_const] using this

theorem BZ_unit : IsUnit BZ := isUnit_iff_constantCoeff.mpr (by rw [BZ_const]; exact isUnit_one)

theorem BZ_inv : Ring.inverse BZ = U - X * BZ := by
  have := (Ring.inverse_mul_eq_iff_eq_mul BZ 1 (U - X * BZ) BZ_unit).mpr
    (by linear_combination -BZ_eq)
  rwa [mul_one] at this

theorem parent_fac (n : ℕ) (hn : 1 ≤ n) :
    (1 - (4 : PowerSeries ℤ) ^ n * X ^ n) *
      (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * X ^ n * BZ) *
      (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * X ^ (n - 1) * Ring.inverse BZ)
      = rescale 4 (fac WZ n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [BZ_inv, fac]
  simp only [map_mul, map_sub, map_add, map_one, map_pow, rescale_X, Nat.add_sub_cancel,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  rw [← U_two]
  have h4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := by rw [map_ofNat]
  have h2 : (C (2 : ℤ) : PowerSeries ℤ) = 2 := by rw [map_ofNat]
  have h24 : (2 : PowerSeries ℤ) ^ (2 * k + 1) = 2 * 4 ^ k := by
    rw [pow_succ, pow_mul]; norm_num; ring
  rw [h4, h2, h24]
  linear_combination ((1 - 4 ^ (k + 1) * X ^ (k + 1)) * (2 * 4 ^ k) ^ 2 * X ^ (2 * k + 1))
    * BZ_eq

theorem parent_hyp (r : ℕ) : (if r = 0 then (-1 : ℤ) else 0) =
    coeff r (∏ n ∈ Icc 1 (r + 1),
      (1 - (4 : PowerSeries ℤ) ^ n * X ^ n) *
      (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * X ^ n * BZ) *
      (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * X ^ (n - 1) * Ring.inverse BZ)) := by
  rw [prod_congr rfl fun n hn => parent_fac n (mem_Icc.mp hn).1, ← map_prod, coeff_rescale]
  change _ = 4 ^ r * coeff r (G (r + 1) WZ)
  rw [WZ_spec r]
  split_ifs with h <;> simp [h]

def A1 : PowerSeries ℚ := mk fun n => ((coeff n BZ : ℤ) : ℚ) / (2 * 4 ^ n)

theorem A1_T2 : T2 A1 = A1 := by
  rw [T2_iff]
  let ι := Int.castRingHom ℚ
  let ρ := rescale (1 / 4 : ℚ)
  have e1 : C (2 : ℚ) * ρ (map ι U) - Wq = 0 := by
    ext n
    rw [map_sub, map_zero, coeff_C_mul, coeff_rescale, coeff_map, Wq, coeff_map, U, coeff_mk]
    rcases n with _ | n
    · simp [ι, coeff_zero_eq_constantCoeff_apply, eqW_const WZ_spec]
    · rw [if_neg (by omega), show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      have h : (1 / 4 : ℚ) ^ (n + 1) * 2 ^ (2 * n + 1) * 2 = 1 := by
        rw [pow_succ, pow_succ, pow_mul, show ((2 : ℚ) ^ 2) = 4 by norm_num, one_div, inv_pow]
        field_simp
        norm_num
      simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_ofNat]
      linear_combination (((coeff (n + 1) WZ : ℤ) : ℚ)) * h
  have e2 : ρ (map ι BZ) - C (2 : ℚ) * A1 = 0 := by
    ext n; simp [ρ, A1, coeff_rescale, coeff_C_mul, ι]; field_simp; simp
  have e3 : ρ (map ι U) * ρ (map ι BZ) - 1 - C (1 / 4 : ℚ) * X * ρ (map ι BZ) ^ 2 = 0 := by
    have := congrArg (fun f => ρ (map ι f)) BZ_eq
    have hX : ρ X = C (1 / 4 : ℚ) * X := rescale_X _
    simp only [map_mul, map_add, map_one, map_pow, map_X] at this
    rw [hX] at this
    rw [this]; ring
  have h : C (2 : ℚ) * C 2 * C (1 / 4) - 1 = 0 := by
    rw [← map_mul, ← map_mul]; norm_num
  linear_combination e3 - ρ (map ι U) * e2 - A1 * e1 + X * A1 ^ 2 * h
    + C (1 / 4 : ℚ) * X * (ρ (map ι BZ) + C 2 * A1) * e2

end A268301C2Aux

end

/-! ### Part (i): the proof now on upstream main (proofs/oeis-a268301.lean, PR #27313 by Volkopat),
copied with the target restated. -/

namespace A268301C2Parent

-- In characteristic two, b=X+b² propagates a nonzero coefficient
-- precisely along the doubling chain starting at 1.
lemma chain {b : PowerSeries (ZMod 2)} (h : b=X+b^2) (n : ℕ) (l : 0<n) :
    coeff n b=1 ↔ ∃ k : ℕ, n=2^k := by
  have s : b^2=expand 2 (by decide) b := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f:=b) 2 (by decide)).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h,map_add,coeff_X,s,coeff_expand]
    by_cases t : n=1
    · subst n; simp; exact ⟨0,rfl⟩
    rw [if_neg t,zero_add]
    constructor
    · split
      · intro e
        obtain ⟨k,q⟩ := (ih (n/2) (by omega) (by omega)).mp e
        exact ⟨k+1,by rw [pow_succ]; omega⟩
      simp
    rintro ⟨_|k,u⟩
    · exact (t u).elim
    rw [pow_succ] at u
    rw [if_pos (by omega)]
    exact (ih (n/2) (by omega) (by omega)).mpr ⟨k,by omega⟩

theorem parent_main : ∀ (B : PowerSeries ℤ),
    PowerSeries.constantCoeff B = 1 →
    (∀ r : ℕ, (if r = 0 then (-1 : ℤ) else 0) =
      PowerSeries.coeff r
        (∏ n ∈ Finset.Icc 1 (r + 1),
          (1 - (4 : PowerSeries ℤ) ^ n * PowerSeries.X ^ n) *
          (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * PowerSeries.X ^ n * B) *
          (1 - (2 : PowerSeries ℤ) ^ (2 * n - 1) * PowerSeries.X ^ (n - 1) * Ring.inverse B))) →
    ∀ n : ℕ, Odd (PowerSeries.coeff n B) ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
  intro B z eq
  let f := map (Int.castRingHom (ZMod 4))
  have g : (4:PowerSeries (ZMod 4)) = 0 := by
    rw [← map_ofNat (C (R:=ZMod 4)),show (4:ZMod 4)=0 by decide,map_zero]
  have inv : f (Ring.inverse B)*f B=1 := by
    rw [← map_mul,mul_comm,Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr
      (by rw [z]; exact isUnit_one)),map_one]
  -- All factors past the first reduce to 1 modulo four.
  have q : 2*(1-f (Ring.inverse B)-X*f B)=0 := by
    ext r
    have t := congrArg (Int.castRingHom (ZMod 4)) (eq r)
    rw [← coeff_map,map_prod,prod_eq_single_of_mem 1 (by simp)] at t
    · have e : 2*(1-f (Ring.inverse B)-X*f B) =
          1+(1-2*X*f B)*(1-2*f (Ring.inverse B)) := by
        linear_combination -X*f (Ring.inverse B)*f B*g
      simp only [map_mul,map_sub,map_one,map_pow,map_ofNat,map_X,g,show 2*1-1=1 by rfl,
        Nat.sub_self,pow_zero,pow_one,zero_mul,sub_zero,one_mul,mul_one] at t
      rw [e,map_add,coeff_one,← t,map_zero]
      split <;> simp
    intro n hn u
    have := (mem_Icc.mp hn).1
    have a : (2:PowerSeries (ZMod 4))^(2*n-1)=0 := by
      rw [show 2*n-1=2+(2*n-3) by omega,pow_add,show (2:PowerSeries (ZMod 4))^2=4 by norm_num,g,zero_mul]
    simp [map_ofNat,g,zero_pow (show n≠0 by omega),a]
  let p := map (Int.castRingHom (ZMod 2))
  have cancel (v : PowerSeries ℤ) (h : f (2*v) = 0) : p v = 0 := by
    ext i
    have d := congrArg (coeff i) h
    rw [coeff_map,map_zero] at d
    have u := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp d
    rw [← map_ofNat (C (R:=ℤ)),coeff_C_mul] at u
    rw [map_zero,coeff_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
  have e : p B = 1+X*(p B)^2 := by
    have d := cancel (B-(1+X*B^2)) (by
      have hx : f X=X := map_X _
      simp only [hx,map_mul,map_sub,map_ofNat,map_add,map_one,map_X,map_pow]
      linear_combination f B*q + 2*inv)
    simpa [p,sub_eq_zero] using d
  intro n
  rw [← ZMod.intCast_eq_one_iff_odd,show ((coeff n B:ℤ):ZMod 2)=coeff n (p B) from rfl]
  have v : X*p B = X+(X*p B)^2 := by
    linear_combination X*e
  rw [← coeff_succ_X_mul,chain v _ (by omega)]
  exact exists_congr fun k => by have := Nat.one_le_pow k 2 (by decide); omega

end A268301C2Parent

open A268301C2Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a268301_c2.main := by
  refine ⟨A268301C2Parent.parent_main, existsUnique_A, fun A hA => ?_⟩
  have hA1 : A = A1 := fix_unique T2 T2_contr (isGF_T2 hA) A1_T2
  have hW := isGF_W hA
  have ha := PowerSeries.mul_inv_cancel A (isGF_ne hA)
  refine ⟨fun n => ⟨coeff n BZ, by rw [hA1, A1, coeff_mk]⟩, fun n z hz => ?_, fun k r => ?_⟩
  · rw [hA1, A1, coeff_mk] at hz
    have h0 : (2 * 4 ^ n : ℚ) ≠ 0 := by positivity
    have hz' : ((coeff n BZ : ℤ) : ℚ) = (z : ℚ) := by
      have := congrArg (· * (2 * 4 ^ n : ℚ)) hz
      simpa [div_mul_cancel₀ _ h0] using this
    have : z = coeff n BZ := by exact_mod_cast hz'.symm
    rw [this]
    exact A268301C2Parent.parent_main BZ BZ_const parent_hyp n
  · refine ⟨coeff r (∏ n ∈ Icc 1 (r + 1), (1 - X ^ n) *
      (1 + (k : PowerSeries ℤ) * X ^ (n - 1) * WZ + (k : PowerSeries ℤ) ^ 2 * X ^ (2 * n - 1))), ?_⟩
    rw [← eq_intCast (Int.castRingHom ℚ), ← coeff_map, map_prod (PowerSeries.map (Int.castRingHom ℚ))]
    congr 1
    refine prod_congr rfl fun n hn => ?_
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by have := (mem_Icc.mp hn).1; omega⟩
    simp only [map_mul, map_sub, map_add, map_one, map_pow, map_X, map_intCast,
      Nat.add_sub_cancel, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    change _ = _ * (1 + _ * _ * Wq + _) 
    rw [← hW]
    linear_combination (1 - X ^ (j + 1)) * (k : PowerSeries ℚ) ^ 2 * X ^ (2 * j + 1) * ha
