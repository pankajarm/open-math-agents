import OMAStatements.S_oeis_a378259_c2
import Mathlib

/-!
Proof of the A378259 edition.
(i) is the merged parent proof (site credit @Aryan-Poonacha, PR #33603 of
lefttosolve2/open-math-agents, the latest credit record; mod-8 strategy credited in its header to
@wtho704), copied verbatim inside the namespace `A378259c2Proof` (its import line dropped, its
`open` line names the edition's namespace, its final theorem is stated as `parent_main`).
`A378259c2Fix` is a generic X-adic fixed-point lemma (an X-adic contraction on series with a given
constant coefficient has exactly one fixed point there).
(ii) and (iii) are this edition's own, in `A378259c2Claim`: with B = X + 2 X D the equation is
4 X^2 (D - Phi D) = 0 (`eqn_iff`), Phi is a contraction (`Φ_contr`), and its fixed point gives
the integer solution; uniqueness uses `parent_main` only for the evenness of a(n), n >= 2
(`Bof_Dof`), then uniqueness of the fixed point.
-/

namespace A378259c2Proof

-- Credit: @Aryan-Poonacha. The mod-8 strategy was suggested by @wtho704.
open PowerSeries OMA.S_oeis_a378259_c2
noncomputable section
private abbrev red (q : ℕ) := PowerSeries.map (Int.castRingHom (ZMod q))
private lemma red_coeff (q n : ℕ) (B : PowerSeries ℤ) :
    coeff n (red q B) = (↑(coeff n B) : ZMod q) := rfl

variable (B : PowerSeries ℤ) (b0 : constantCoeff B = 0) (b1 : coeff 1 B = 1)

include b0 b1 in
private lemma ratio8 :
    red 8 (scaledRatio B) = red 8 B - C (4 : ZMod 8)*X^2 := by
  ext n
  rw [map_sub, coeff_C_mul, coeff_X_pow, red_coeff, red_coeff]
  simp only [scaledRatio, coeff_mk, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rcases n with _|_|_|n
  · simp [coeff_zero_eq_constantCoeff, b0]
  · simp
  · simp [show Nat.divisors 2 = {1,2} by decide, b1,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    ring
  · simp only [if_neg (by omega : n+3 ≠ 2), mul_zero, sub_zero]
    rw [Finset.sum_eq_single (n+3)]
    · simp
    · intro d hd hne
      obtain ⟨j,hj⟩ := Nat.dvd_of_mem_divisors hd
      have dj : 2 ≤ j := by by_contra! h; interval_cases j <;> simp_all
      have := Nat.mul_le_mul_left d dj
      rw [show n+3-d = 2+(n+3-d-2) by omega, pow_add]
      simp [show (4 : ZMod 8)^2 = 0 by decide]
    · simp

include b1 in
private lemma square8 :
    red 8 (scaledSquareSubstitution B) = X^2 + C (4*(↑(coeff 2 B) : ZMod 8))*X^4 := by
  ext n
  rw [map_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, red_coeff]
  simp only [scaledSquareSubstitution, coeff_mk]
  by_cases h : 0 < n ∧ 2∣n
  · rw [if_pos h]
    obtain ⟨hp,k,rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rcases k with _|_|_|k
    · omega
    · simp [b1]
    · norm_num
    · rw [show k+1+1+1-1=2+k by omega, pow_add]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      simp [show (4:ZMod 8)^2=0 by decide,
        if_neg (by omega : 2*(k+3) ≠ 4)]
  · rw [if_neg h]
    have h2 : n≠2 := by rintro rfl; exact h (by decide)
    have h4 : n≠4 := by rintro rfl; exact h (by decide)
    simp [h2,h4]

open scoped Classical in
private lemma powers (D : PowerSeries (ZMod 2)) (eqn : D+D^2=X) (n : ℕ) (hn : 0<n) :
    coeff n D = if (∃ k : ℕ, n=2^k) then 1 else 0 := by
  classical
  have hfr : PowerSeries.map (frobenius (ZMod 2) 2) (PowerSeries.expand 2 (by decide) D) = D^2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff n) eqn
    rw [map_add, ← hfr, coeff_map, frobenius_def, ZMod.pow_card, PowerSeries.coeff_expand, coeff_X] at e
    rcases eq_or_ne n 1 with rfl | h1
    · simpa [show ∃ k : ℕ, 1=2^k from ⟨0,rfl⟩] using e
    by_cases he : 2∣n
    · obtain ⟨j,rfl⟩ := he
      simp [h1, CharTwo.add_eq_zero] at e
      rw [e, ih j (by omega) (by omega)]
      have ex : (∃ k : ℕ, 2*j=2^k) ↔ ∃ k : ℕ, j=2^k := by
        constructor
        · rintro ⟨_ | k,hk⟩
          · simp at hk
          · exact ⟨k, by simpa [pow_succ', Nat.mul_left_cancel_iff] using hk⟩
        · rintro ⟨k,rfl⟩; exact ⟨k+1, (pow_succ' ..).symm⟩
      simp_rw [ex]
    · have no : ¬∃ k : ℕ,n=2^k := by
        rintro ⟨_ | k,rfl⟩ <;> simp_all [pow_succ]
      simpa [h1, he, no] using e

theorem parent_main : ∀ B : PowerSeries ℤ, constantCoeff B = 0 → coeff 1 B = 1 →
    B * scaledRatio B = scaledSquareSubstitution B → ∀ n : ℕ, 1 < n →
      ((coeff n B ≡ 2 [ZMOD 4]) ↔ specialIndex n) ∧
        (¬ specialIndex n → (4 : ℤ) ∣ coeff n B) := by
  intro B b0 b1 h n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h8 := congrArg (red 8) h
  rw [map_mul, ratio8 B b0 b1, square8 B b1] at h8
  -- Reduce the equation modulo 2. Squaring is injective in this power series ring.
  let f := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have hf : PowerSeries.map f (red 8 B) = red 2 B := by
    ext j; exact map_intCast f _
  have : CharP (PowerSeries (ZMod 2)) 2 := charP_of_injective_ringHom C_injective 2
  have h2 : red 2 B = X := by
    apply CharTwo.sq_injective
    simpa [hf, show f 4=0 by decide, pow_two] using congrArg (PowerSeries.map f) h8
  -- Write B = X + 2XD coefficientwise over the integers.
  let D := PowerSeries.mk fun j => (coeff (j+1) B - coeff (j+1) X)/2
  have hd : B = X + C (2:ℤ)*(X*D) := by
    ext j
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff,b0]
    | succ j =>
      rw [map_add,coeff_C_mul,coeff_succ_X_mul,coeff_mk]
      have eq := congrArg (coeff (j+1)) h2
      rw [← PowerSeries.map_X (Int.castRingHom (ZMod 2)),red_coeff,red_coeff] at eq
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp eq
      omega
  have even := congrArg (coeff 2) h2
  rw [red_coeff, coeff_X] at even
  norm_num at even
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp even
  have m8 : 4*(↑(coeff 2 B):ZMod 8)=0 := by rw [hk]; push_cast; ring_nf; rfl
  rw [m8,map_zero,zero_mul,add_zero,hd] at h8
  let R := red 8 D
  have e : (X+2*(X*R))*((X+2*(X*R))-4*X^2)=X^2 := by
    simpa [red, R, map_ofNat] using h8
  have z8 : (8:PowerSeries (ZMod 8))=0 :=
    (map_ofNat C 8).symm.trans (by rw [show (8:ZMod 8)=0 by decide,map_zero])
  -- After substitution, the mod-8 equation gives 4X²(D + D² - X) = 0.
  have he : X^2*(4*(R+R^2-X))=0 := by
    linear_combination (norm := ring_nf) e + (X^3*R)*z8
  have hz : red 2 (D+D^2-X)=0 := by
    ext j
    have hr : red 8 (D+D^2-X)= R+R^2-X := by simp [red,R]
    rw [←hr, ← map_ofNat C 4] at he
    have hj := congrArg (coeff (j+2)) he
    simp only [coeff_X_pow_mul, coeff_C_mul, red_coeff, map_zero] at hj
    have v : ((↑(4*coeff j (D+D^2-X):ℤ)):ZMod 8)=0 := by push_cast; exact hj
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp v
    rw [red_coeff,map_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  have p := powers (red 2 D) (by simpa [red,sub_eq_zero] using hz) i (by omega)
  rw [red_coeff] at p
  have c : coeff (i+1) B=2*coeff i D := by
    rw [hd,map_add,coeff_X,if_neg (by omega),coeff_C_mul,coeff_succ_X_mul,zero_add]
  have eqv : specialIndex (i+1) ↔ ∃ k : ℕ, i=2^k := by simp [specialIndex]
  rw [eqv,c]
  unfold Int.ModEq
  by_cases special : ∃ k : ℕ, i=2^k
  · rw [if_pos special] at p
    have q := (ZMod.intCast_eq_intCast_iff (coeff i D) 1 2).mp (by simpa using p)
    unfold Int.ModEq at q
    simp [special]
    omega
  · rw [if_neg special] at p
    have q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp p
    simp [special]
    omega

end

end A378259c2Proof
namespace A378259c2Fix
open PowerSeries

variable {R : Type*} [CommRing R]

theorem eq_of_forall_dvd {f g : R⟦X⟧} (h : ∀ n, (X : R⟦X⟧) ^ n ∣ f - g) : f = g := by
  ext m
  have := X_pow_dvd_iff.1 (h (m+1)) m (by omega)
  rw [map_sub] at this
  exact sub_eq_zero.1 this

theorem coeff_eq_of_dvd {f g : R⟦X⟧} {n m : ℕ} (h : (X : R⟦X⟧) ^ n ∣ f - g) (hm : m < n) :
    coeff m f = coeff m g := by
  have := X_pow_dvd_iff.1 h m hm
  rw [map_sub] at this
  exact sub_eq_zero.1 this

theorem dvd_of_coeff_eq {f g : R⟦X⟧} {n : ℕ} (h : ∀ m < n, coeff m f = coeff m g) :
    (X : R⟦X⟧) ^ n ∣ f - g :=
  X_pow_dvd_iff.2 fun m hm => by rw [map_sub, h m hm, sub_self]

/-- An X-adic contraction on the series with constant coefficient `c` has exactly one fixed point
there. -/
theorem fixed (Φ : R⟦X⟧ → R⟦X⟧) (c : R)
    (h0 : ∀ f, constantCoeff f = c → constantCoeff (Φ f) = c)
    (hc : ∀ f g n, constantCoeff f = c → constantCoeff g = c →
      (X : R⟦X⟧) ^ n ∣ f - g → (X : R⟦X⟧) ^ (n+1) ∣ Φ f - Φ g) :
    ∃ f, constantCoeff f = c ∧ Φ f = f ∧
      ∀ g, constantCoeff g = c → Φ g = g → g = f := by
  let F : ℕ → R⟦X⟧ := fun k => Φ^[k] (C c)
  have hFs : ∀ k, F (k+1) = Φ (F k) := fun k => Function.iterate_succ_apply' Φ k (C c)
  have hF0 : ∀ k, constantCoeff (F k) = c := by
    intro k; induction k with
    | zero => simp [F]
    | succ k ih => rw [hFs]; exact h0 _ ih
  have hstep : ∀ k, (X : R⟦X⟧) ^ k ∣ F (k+1) - F k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have := hc _ _ k (hF0 (k+1)) (hF0 k) ih
      rw [hFs (k+1), hFs k]
      rwa [hFs k] at this
  have hmono : ∀ k j, (X : R⟦X⟧) ^ k ∣ F (k+j) - F k := by
    intro k j; induction j with
    | zero => simp
    | succ j ih =>
      have h2 := hstep (k+j)
      have h3 : (X : R⟦X⟧) ^ k ∣ (X : R⟦X⟧) ^ (k+j) := pow_dvd_pow _ (by omega)
      have := dvd_add (h3.trans h2) ih
      rw [show k + (j+1) = k + j + 1 by omega]
      simpa using this
  let f : R⟦X⟧ := mk fun n => coeff n (F (n+1))
  have hf : ∀ k, (X : R⟦X⟧) ^ k ∣ f - F k := by
    intro k
    apply dvd_of_coeff_eq
    intro m hm
    simp only [f, coeff_mk]
    have := hmono (m+1) (k - (m+1))
    rw [show m + 1 + (k - (m+1)) = k by omega] at this
    exact (coeff_eq_of_dvd this (by omega)).symm
  have hfc : constantCoeff f = c := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_of_dvd (hf 1) (by omega),
      coeff_zero_eq_constantCoeff_apply, hF0]
  have hfix : Φ f = f := by
    apply eq_of_forall_dvd
    intro k
    have a := hc _ _ k hfc (hF0 k) (hf k)
    have b : (X : R⟦X⟧) ^ k ∣ Φ (F k) - f := by
      rw [← hFs]
      have h4 : (X : R⟦X⟧) ^ k ∣ f - F (k+1) := (pow_dvd_pow _ (by omega)).trans (hf (k+1))
      have := dvd_neg.2 h4
      simpa using this
    have := dvd_add ((pow_dvd_pow _ (by omega : k ≤ k+1)).trans a) b
    simpa using this
  refine ⟨f, hfc, hfix, fun g hg hgf => ?_⟩
  apply eq_of_forall_dvd
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have := hc _ _ n hg hfc ih
    rwa [hgf, hfix] at this

end A378259c2Fix

namespace A378259c2Claim

open PowerSeries OMA.S_oeis_a378259_c2

/-- The proper-divisor part of `scaledRatio`, divided by 4. -/
noncomputable def T (B : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ∑ d ∈ n.properDivisors,
    (4 : ℤ) ^ (n - d - 1) * ArithmeticFunction.moebius (n / d) * coeff d B

/-- The part of `scaledSquareSubstitution` above degree 2, divided by 4. -/
noncomputable def Q (B : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if 4 ≤ n ∧ 2 ∣ n then (4 : ℤ) ^ (n / 2 - 2) * coeff (n / 2) B else 0

/-- Shift down by two degrees. -/
noncomputable def shift2 (F : PowerSeries ℤ) : PowerSeries ℤ := PowerSeries.mk fun n => coeff (n + 2) F

/-- The substitution `B = X + 2 X D`. -/
noncomputable def Bof (D : PowerSeries ℤ) : PowerSeries ℤ := X + C (2 : ℤ) * (X * D)

/-- The remainder `B T(B) - Q(B)`. -/
noncomputable def G (D : PowerSeries ℤ) : PowerSeries ℤ := Bof D * T (Bof D) - Q (Bof D)

/-- The contraction whose fixed points are the solutions. -/
noncomputable def Φ (D : PowerSeries ℤ) : PowerSeries ℤ := -(D ^ 2 + shift2 (G D))

theorem ratio_eq (B : PowerSeries ℤ) (b0 : constantCoeff B = 0) :
    scaledRatio B = B + C (4 : ℤ) * T B := by
  ext n
  simp only [scaledRatio, T, coeff_mk, map_add, coeff_C_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coeff_zero_eq_constantCoeff, b0]
  · rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons, Finset.mul_sum, Nat.sub_self,
      Nat.div_self hn]
    simp only [pow_zero, ArithmeticFunction.moebius_apply_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have := (Nat.mem_properDivisors.1 hd).2
    rw [show (4 : ℤ) ^ (n - d) = 4 ^ (n - d - 1) * 4 by rw [← pow_succ]; congr 1; omega]
    ring

theorem square_eq (B : PowerSeries ℤ) :
    scaledSquareSubstitution B = C (coeff 1 B) * X ^ 2 + C (4 : ℤ) * Q B := by
  ext n
  simp only [scaledSquareSubstitution, Q, coeff_mk, map_add, coeff_C_mul, coeff_X_pow]
  by_cases h : 0 < n ∧ 2 ∣ n
  · rw [if_pos h]
    obtain ⟨hp, k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rcases k with _ | _ | k
    · omega
    · simp
    · rw [if_neg (by omega), if_pos ⟨by omega, dvd_mul_right 2 _⟩, show k + 1 + 1 - 1 = (k + 1 + 1 - 2) + 1 by omega, pow_succ]
      ring
  · rw [if_neg h, if_neg (by rintro rfl; exact h ⟨by omega, dvd_refl 2⟩),
      if_neg (by rintro ⟨_, h2⟩; exact h ⟨by omega, h2⟩)]
    ring

theorem T_sub (F F' : PowerSeries ℤ) : T (F - F') = T F - T F' := by
  ext n; simp [T, ← Finset.sum_sub_distrib, mul_sub]

theorem Q_sub (F F' : PowerSeries ℤ) : Q (F - F') = Q F - Q F' := by
  ext n; simp only [Q, coeff_mk, map_sub]; split_ifs <;> ring

theorem shift2_sub (F F' : PowerSeries ℤ) : shift2 (F - F') = shift2 F - shift2 F' := by
  ext n; simp [shift2]

theorem T_dvd (F : PowerSeries ℤ) : (X : PowerSeries ℤ) ^ 2 ∣ T F := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  interval_cases m <;> simp [T]

theorem Q_dvd (F : PowerSeries ℤ) : (X : PowerSeries ℤ) ^ 3 ∣ Q F := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  simp only [Q, coeff_mk]
  rw [if_neg (by omega)]

theorem T_contr (F : PowerSeries ℤ) (k : ℕ) (h : (X : PowerSeries ℤ) ^ (k + 1) ∣ F) :
    (X : PowerSeries ℤ) ^ (k + 2) ∣ T F := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  simp only [T, coeff_mk]
  refine Finset.sum_eq_zero fun d hd => ?_
  obtain ⟨⟨j, hj⟩, hlt⟩ := Nat.mem_properDivisors.1 hd
  have hd' : d < k + 1 := by
    by_contra hc
    rcases j with _ | _ | j
    · omega
    · omega
    · have : m = d * j + 2 * d := by rw [hj]; ring
      omega
  rw [X_pow_dvd_iff.1 h d hd', mul_zero]

theorem Q_contr (F : PowerSeries ℤ) (k : ℕ) (h : (X : PowerSeries ℤ) ^ (k + 1) ∣ F) :
    (X : PowerSeries ℤ) ^ (k + 3) ∣ Q F := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  simp only [Q, coeff_mk]
  split_ifs with h4
  · rw [X_pow_dvd_iff.1 h (m / 2) (by omega), mul_zero]
  · rfl

theorem shift2_contr (F : PowerSeries ℤ) (k : ℕ) (h : (X : PowerSeries ℤ) ^ (k + 3) ∣ F) :
    (X : PowerSeries ℤ) ^ (k + 1) ∣ shift2 F := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  simp only [shift2, coeff_mk]
  exact X_pow_dvd_iff.1 h (m + 2) (by omega)

theorem X2_shift2 (F : PowerSeries ℤ) (h : (X : PowerSeries ℤ) ^ 2 ∣ F) :
    X ^ 2 * shift2 F = F := by
  ext n
  rw [coeff_X_pow_mul']
  split_ifs with hn
  · simp only [shift2, coeff_mk]; rw [Nat.sub_add_cancel hn]
  · exact (X_pow_dvd_iff.1 h n (by omega)).symm

theorem Bof_const (D : PowerSeries ℤ) : constantCoeff (Bof D) = 0 := by
  simp [Bof]

theorem Bof_one (D : PowerSeries ℤ) (h : constantCoeff D = 0) : coeff 1 (Bof D) = 1 := by
  rw [Bof, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, h, coeff_X]
  simp

theorem X_dvd_Bof (D : PowerSeries ℤ) : (X : PowerSeries ℤ) ∣ Bof D :=
  X_dvd_iff.2 (Bof_const D)

theorem G_dvd (D : PowerSeries ℤ) : (X : PowerSeries ℤ) ^ 3 ∣ G D := by
  unfold G
  refine dvd_sub ?_ (Q_dvd _)
  rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
  exact mul_dvd_mul (X_dvd_Bof D) (T_dvd _)

theorem Bof_contr (D D' : PowerSeries ℤ) (k : ℕ) (h : (X : PowerSeries ℤ) ^ k ∣ D - D') :
    (X : PowerSeries ℤ) ^ (k + 1) ∣ Bof D - Bof D' := by
  have e : Bof D - Bof D' = C (2 : ℤ) * (X * (D - D')) := by simp only [Bof]; ring
  rw [e, pow_succ']
  exact dvd_mul_of_dvd_right (mul_dvd_mul_left X h) _

theorem G_contr (D D' : PowerSeries ℤ) (k : ℕ) (h : (X : PowerSeries ℤ) ^ k ∣ D - D') :
    (X : PowerSeries ℤ) ^ (k + 3) ∣ G D - G D' := by
  have hB := Bof_contr D D' k h
  have e : G D - G D' = (Bof D - Bof D') * T (Bof D) + Bof D' * T (Bof D - Bof D')
      - Q (Bof D - Bof D') := by
    simp only [G, T_sub, Q_sub]; ring
  rw [e]
  refine dvd_sub (dvd_add ?_ ?_) (Q_contr _ k hB)
  · rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
    exact mul_dvd_mul hB (T_dvd _)
  · rw [show k + 3 = 1 + (k + 2) by omega, pow_add, pow_one]
    exact mul_dvd_mul (X_dvd_Bof D') (T_contr _ k hB)

theorem Φ_const (D : PowerSeries ℤ) (h : constantCoeff D = 0) : constantCoeff (Φ D) = 0 := by
  have := X_pow_dvd_iff.1 (G_dvd D) 2 (by omega)
  simp only [Φ, map_neg, map_add, map_pow, h, ← coeff_zero_eq_constantCoeff_apply, shift2,
    coeff_mk]
  simp [this]

theorem Φ_contr (D D' : PowerSeries ℤ) (k : ℕ) (h0 : constantCoeff D = 0)
    (h0' : constantCoeff D' = 0) (h : (X : PowerSeries ℤ) ^ k ∣ D - D') :
    (X : PowerSeries ℤ) ^ (k + 1) ∣ Φ D - Φ D' := by
  have e : Φ D - Φ D' = -((D - D') * (D + D') + shift2 (G D - G D')) := by
    simp only [Φ, shift2_sub]; ring
  rw [e, dvd_neg]
  refine dvd_add ?_ (shift2_contr _ k (G_contr D D' k h))
  rw [pow_succ]
  exact mul_dvd_mul h (X_dvd_iff.2 (by simp [h0, h0']))

/-- Any `D` with `D(0) = 0` and `Φ D = D` gives a solution `B = X + 2 X D`. -/
theorem eqn_iff (D : PowerSeries ℤ) (h0 : constantCoeff D = 0) :
    Bof D * scaledRatio (Bof D) - scaledSquareSubstitution (Bof D) =
      C (4 : ℤ) * X ^ 2 * (D - Φ D) := by
  rw [ratio_eq _ (Bof_const D), square_eq, Bof_one D h0]
  have hG := X2_shift2 (G D) ((pow_dvd_pow X (by omega : 2 ≤ 3)).trans (G_dvd D))
  simp only [Φ, G, Bof] at *
  simp only [map_ofNat, map_one, one_mul] at hG ⊢
  linear_combination (-4 : PowerSeries ℤ) * hG

/-- The contraction has exactly one fixed point with constant coefficient 0. -/
theorem fixed_point : ∃ D : PowerSeries ℤ, constantCoeff D = 0 ∧ Φ D = D ∧
    ∀ D', constantCoeff D' = 0 → Φ D' = D' → D' = D :=
  A378259c2Fix.fixed Φ 0 Φ_const (fun f g n hf hg h => Φ_contr f g n hf hg h)

theorem sol_of_fixed (D : PowerSeries ℤ) (h0 : constantCoeff D = 0) (hf : Φ D = D) :
    Bof D * scaledRatio (Bof D) = scaledSquareSubstitution (Bof D) := by
  have e := eqn_iff D h0
  rw [hf, sub_self, mul_zero, sub_eq_zero] at e
  exact e

/-- (ii) An integer solution exists. -/
theorem exists_sol : ∃ B : PowerSeries ℤ, constantCoeff B = 0 ∧ coeff 1 B = 1 ∧
    B * scaledRatio B = scaledSquareSubstitution B := by
  obtain ⟨D, h0, hf, -⟩ := fixed_point
  exact ⟨Bof D, Bof_const D, Bof_one D h0, sol_of_fixed D h0 hf⟩

/-- `D = (B - X) / (2 X)` for a solution `B`. -/
noncomputable def Dof (B : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun j => (coeff (j + 1) B - if j = 0 then 1 else 0) / 2

theorem Dof_const (B : PowerSeries ℤ) (b1 : coeff 1 B = 1) : constantCoeff (Dof B) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Dof, coeff_mk]; simp [b1]

/-- Every solution is `X + 2 X D`: its terms from index 2 on are even, by the parent's theorem. -/
theorem Bof_Dof (B : PowerSeries ℤ) (b0 : constantCoeff B = 0) (b1 : coeff 1 B = 1)
    (h : B * scaledRatio B = scaledSquareSubstitution B) : Bof (Dof B) = B := by
  ext n
  rcases n with _ | j
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, Bof_const, b0]
  · rw [Bof, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_X, Dof, coeff_mk]
    by_cases hj : j = 0
    · subst hj; simp [b1]
    · have hev : (2 : ℤ) ∣ coeff (j + 1) B := by
        obtain ⟨hiff, h4⟩ := A378259c2Proof.parent_main B b0 b1 h (j + 1) (by omega)
        by_cases sp : specialIndex (j + 1)
        · have := hiff.2 sp; unfold Int.ModEq at this; omega
        · have := h4 sp; omega
      rw [if_neg (by omega), if_neg hj, sub_zero, Int.mul_ediv_cancel' hev, zero_add]

theorem fixed_of_sol (B : PowerSeries ℤ) (b0 : constantCoeff B = 0) (b1 : coeff 1 B = 1)
    (h : B * scaledRatio B = scaledSquareSubstitution B) : Φ (Dof B) = Dof B := by
  have e := eqn_iff (Dof B) (Dof_const B b1)
  rw [Bof_Dof B b0 b1 h, h, sub_self] at e
  have hne : (C (4 : ℤ) * X ^ 2 : PowerSeries ℤ) ≠ 0 := by
    refine mul_ne_zero (fun h4 => ?_) (pow_ne_zero _ X_ne_zero)
    have := congrArg constantCoeff h4
    rw [constantCoeff_C, map_zero] at this
    norm_num at this
  rcases mul_eq_zero.1 e.symm with h' | h'
  · exact absurd h' hne
  · exact (sub_eq_zero.1 h').symm

/-- (iii) The integer solution is unique. -/
theorem unique (B B' : PowerSeries ℤ) (b0 : constantCoeff B = 0) (b1 : coeff 1 B = 1)
    (h : B * scaledRatio B = scaledSquareSubstitution B)
    (b0' : constantCoeff B' = 0) (b1' : coeff 1 B' = 1)
    (h' : B' * scaledRatio B' = scaledSquareSubstitution B') : B = B' := by
  obtain ⟨D, -, -, hu⟩ := fixed_point
  calc B = Bof (Dof B) := (Bof_Dof B b0 b1 h).symm
    _ = Bof D := by rw [hu _ (Dof_const B b1) (fixed_of_sol B b0 b1 h)]
    _ = Bof (Dof B') := by rw [hu _ (Dof_const B' b1') (fixed_of_sol B' b0' b1' h')]
    _ = B' := Bof_Dof B' b0' b1' h'

end A378259c2Claim

theorem OMA.solution : type_of% @OMA.S_oeis_a378259_c2.main :=
  ⟨A378259c2Proof.parent_main, A378259c2Claim.exists_sol, A378259c2Claim.unique⟩
