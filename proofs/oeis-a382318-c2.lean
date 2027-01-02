import OMAStatements.S_oeis_a382318_c2
import Mathlib

/-! Proof of oeis-a382318-c2. Part (i) is the proof on upstream main (PR #22670 by @agchua, in the
shorter version of PR #191910 by @Pascallisch), copied with renamed namespaces: mod 3, the cube of a polynomial is its Frobenius expansion. The new part
shows that the coefficients of every solution of each functional equation are `a n` and `b n`:
Sum_{n>=1} F(x^n) has coefficient Sum_{d | m} [x^(m/d)] F at x^m (Mathlib's `PowerSeries.expand`),
the truncations in `b` and `a` do not change the coefficients they read, Sum_{d | m} a(d) = b(m),
and each equation fixes a coefficient from the lower ones. Parts (iii) then follow from (i).
-/

namespace A382318C2Proof

section Parent
open Finset Nat Polynomial
open OMA.S_oeis_a382318_c2

theorem parent_main : (∀ n : ℕ, a (3 * n) % 3 = b n % 3) ∧
    (∀ n : ℕ, 1 ≤ n → a (3 * n + 1) % 3 = 0 ∧ a (3 * n + 2) % 3 = 0) := by
  have : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have key : ∀ n : ℕ,
      ((((∑ i ∈ range (n + 1), Polynomial.C (b i) * Polynomial.X ^ i) ^ 3).coeff n : ℕ) :
        ZMod 3) = if 3 ∣ n then ((b (n / 3) : ℕ) : ZMod 3) else 0 := by
    intro n
    set P : Polynomial ℕ := ∑ i ∈ range (n + 1), Polynomial.C (b i) * Polynomial.X ^ i
      with hP
    have hmap : map (castRingHom (ZMod 3)) P =
        ∑ i ∈ range (n + 1), Polynomial.C ((b i : ℕ) : ZMod 3) * Polynomial.X ^ i := by
      rw [hP, Polynomial.map_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, eq_natCast]
    have h1 : (((P ^ 3).coeff n : ℕ) : ZMod 3) =
        ((map (castRingHom (ZMod 3)) P) ^ 3).coeff n := by
      rw [← Polynomial.map_pow, Polynomial.coeff_map, eq_natCast]
    rw [h1, ← ZMod.expand_card (p := 3), coeff_expand (p := 3) (by norm_num), hmap]
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3, if_pos h3, finsetSum_coeff]
      simp only [coeff_C_mul_X_pow]
      rw [sum_ite_eq, if_pos (mem_range.mpr (show n / 3 < n + 1 by omega))]
    · rw [if_neg h3, if_neg h3]
  have ha : ∀ n : ℕ, (a n : ZMod 3) =
      ((if n = 1 then 1 else 0 : ℕ) : ZMod 3) +
        (if 3 ∣ n then ((b (n / 3) : ℕ) : ZMod 3) else 0) := by
    intro n
    unfold a
    rw [cast_add, key n]
  refine ⟨fun n => ?_, fun n hn => ⟨?_, ?_⟩⟩
  · have h := ha (3 * n)
    rw [if_neg (show ¬ (3 * n = 1) by omega), if_pos (dvd_mul_right 3 n),
      show 3 * n / 3 = n by omega, cast_zero, zero_add] at h
    exact (ZMod.natCast_eq_natCast_iff' _ _ 3).mp h
  · have h := ha (3 * n + 1)
    rw [if_neg (show ¬ (3 * n + 1 = 1) by omega), if_neg (show ¬ (3 ∣ 3 * n + 1) by omega),
      cast_zero, zero_add, ← cast_zero] at h
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ 3).mp h
    omega
  · have h := ha (3 * n + 2)
    rw [if_neg (show ¬ (3 * n + 2 = 1) by omega), if_neg (show ¬ (3 ∣ 3 * n + 2) by omega),
      cast_zero, zero_add, ← cast_zero] at h
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ 3).mp h
    omega

end Parent

open OMA.S_oeis_a382318_c2 PowerSeries Finset

/-- Coefficient m is Sum_{d | m} [x^(m/d)] F. -/
noncomputable def L (F : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => ∑ d ∈ m.divisors, coeff (m / d) F

theorem coeff_subst_pow (F : PowerSeries ℤ) (j m : ℕ) :
    coeff m (subst (X ^ (j + 1) : PowerSeries ℤ) F) =
      if (j + 1) ∣ m then coeff (m / (j + 1)) F else 0 := by
  rw [← expand_apply (j + 1) (Nat.succ_ne_zero j), coeff_expand]

theorem sumDiv (G : PowerSeries ℤ) (hG : constantCoeff G = 0) (m : ℕ) :
    ∑ᶠ j : ℕ, (if (j + 1) ∣ m then coeff (m / (j + 1)) G else 0) =
      ∑ d ∈ m.divisors, coeff (m / d) G := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hG]
  · rw [finsum_eq_sum_of_support_subset (s := range m)]
    · rw [← Nat.filter_dvd_eq_divisors hm.ne', sum_filter, sum_range_succ']
      simp [hm.ne']
    · intro j hj
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hj
      obtain ⟨hd, -⟩ := hj
      simp only [coe_range, Set.mem_Iio]
      have := Nat.le_of_dvd hm hd
      omega

theorem sumSubst_eq (F : PowerSeries ℤ) (hF : constantCoeff F = 0) : sumSubst F = L F := by
  ext m
  simp only [sumSubst, L, coeff_mk, coeff_subst_pow]
  exact sumDiv F hF m

theorem sumSubstCube_eq (F : PowerSeries ℤ) (hF : constantCoeff F = 0) :
    sumSubstCube F = L (F ^ 3) := by
  ext m
  simp only [sumSubstCube, L, coeff_mk]
  have h : ∀ j : ℕ, (subst (X ^ (j + 1) : PowerSeries ℤ) F) ^ 3 =
      subst (X ^ (j + 1) : PowerSeries ℤ) (F ^ 3) := by
    intro j
    rw [← expand_apply (j + 1) (Nat.succ_ne_zero j), ← expand_apply (j + 1) (Nat.succ_ne_zero j),
      map_pow]
  simp only [h, coeff_subst_pow]
  exact sumDiv (F ^ 3) (by simp [hF]) m

theorem cube_dvd (S T : PowerSeries ℤ) (k : ℕ) (h : X ^ k ∣ S - T) (hS : X ∣ S) (hT : X ∣ T) :
    X ^ (k + 1) ∣ S ^ 3 - T ^ 3 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨s, rfl⟩ := hS
  obtain ⟨t, rfl⟩ := hT
  refine ⟨u * X * (s ^ 2 + s * t + t ^ 2), ?_⟩
  have e : (X * s) ^ 3 - (X * t) ^ 3 = (X * s - X * t) * (X ^ 2 * (s ^ 2 + s * t + t ^ 2)) := by
    ring
  rw [e, hu]
  ring

theorem coeff_eq_of_dvd (S T : PowerSeries ℤ) (k : ℕ) (h : X ^ k ∣ S - T) (d : ℕ) (hd : d < k) :
    coeff d S = coeff d T := by
  rw [X_pow_dvd_iff] at h
  have := h d hd
  rw [map_sub] at this
  exact sub_eq_zero.mp this

theorem L_dvd (F G : PowerSeries ℤ) (m : ℕ) (h : X ^ m ∣ F - G) : X ^ m ∣ L F - L G := by
  rw [X_pow_dvd_iff] at h ⊢
  intro j hj
  simp only [map_sub, L, coeff_mk] at h ⊢
  rw [← sum_sub_distrib]
  apply sum_eq_zero
  intro d _
  exact h _ (lt_of_le_of_lt (Nat.div_le_self _ _) hj)

theorem constantCoeff_L (F : PowerSeries ℤ) : constantCoeff (L F) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [L]

theorem X_dvd_of_cc (F : PowerSeries ℤ) (h : constantCoeff F = 0) : X ∣ F :=
  X_dvd_iff.mpr h

theorem eq_of_all_dvd (S T : PowerSeries ℤ) (h : ∀ m : ℕ, X ^ m ∣ S - T) : S = T := by
  ext n
  exact coeff_eq_of_dvd S T (n + 1) (h (n + 1)) n (by omega)

theorem uniqA (A A' : PowerSeries ℤ) (hA : IsA382318 A) (hA' : IsA382318 A') : A = A' := by
  have e : A - A' = (L A) ^ 3 - (L A') ^ 3 := by
    rw [← sumSubst_eq A hA.1, ← sumSubst_eq A' hA'.1]
    calc A - A' = (X + sumSubst A ^ 3) - (X + sumSubst A' ^ 3) := congrArg₂ (· - ·) hA.2 hA'.2
      _ = _ := by ring
  apply eq_of_all_dvd
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [e]
    exact cube_dvd _ _ m (by rw [← e] at *; exact L_dvd A A' m ih)
      (X_dvd_of_cc _ (constantCoeff_L A)) (X_dvd_of_cc _ (constantCoeff_L A'))

theorem uniqB (B B' : PowerSeries ℤ) (hB : IsA382319 B) (hB' : IsA382319 B') : B = B' := by
  have e : B - B' = L (B ^ 3) - L (B' ^ 3) := by
    rw [← sumSubstCube_eq B hB.1, ← sumSubstCube_eq B' hB'.1]
    calc B - B' = (X * invOfUnit (1 - X) 1 + sumSubstCube B) -
        (X * invOfUnit (1 - X) 1 + sumSubstCube B') := congrArg₂ (· - ·) hB.2 hB'.2
      _ = _ := by ring
  apply eq_of_all_dvd
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [e]
    exact L_dvd _ _ _ (cube_dvd B B' m ih (X_dvd_of_cc _ hB.1) (X_dvd_of_cc _ hB'.1))

/-- The stand-in series. -/
noncomputable def Bs : PowerSeries ℤ := PowerSeries.mk fun n => (b n : ℤ)
noncomputable def As : PowerSeries ℤ := PowerSeries.mk fun n => (a n : ℤ)

theorem b_zero : b 0 = 0 := by simp [b]

theorem cc_Bs : constantCoeff Bs = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [Bs, b_zero]

theorem polyCoe (f : ℕ → ℕ) (N d : ℕ) :
    ((((∑ i ∈ range N, Polynomial.C (f i) * Polynomial.X ^ i : Polynomial ℕ)) ^ 3).coeff d : ℤ) =
      coeff d (((∑ i ∈ range N, Polynomial.C (f i : ℤ) * Polynomial.X ^ i : Polynomial ℤ) :
        PowerSeries ℤ) ^ 3) := by
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe]
  have hm : (∑ i ∈ range N, Polynomial.C (f i : ℤ) * Polynomial.X ^ i : Polynomial ℤ) =
      (∑ i ∈ range N, Polynomial.C (f i) * Polynomial.X ^ i : Polynomial ℕ).map
        (Nat.castRingHom ℤ) := by
    simp [Polynomial.map_sum]
  rw [hm, ← Polynomial.map_pow, Polynomial.coeff_map]
  simp

theorem truncDvd (N : ℕ) :
    X ^ N ∣ Bs - ((∑ i ∈ range N, Polynomial.C (b i : ℤ) * Polynomial.X ^ i : Polynomial ℤ) :
      PowerSeries ℤ) := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  simp [Bs, hi]

theorem E2 (n : ℕ) : (a n : ℤ) = (if n = 1 then 1 else 0) + coeff n (Bs ^ 3) := by
  unfold a
  push_cast
  rw [polyCoe]
  congr 1
  symm
  apply coeff_eq_of_dvd _ _ (n + 1) _ n (by omega)
  exact dvd_trans (truncDvd (n + 1)) (sub_dvd_pow_sub_pow _ _ 3)

theorem E1 (k : ℕ) :
    (b (k + 1) : ℤ) = 1 + ∑ d ∈ (k + 1).divisors, coeff d (Bs ^ 3) := by
  rw [b]
  push_cast
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (b i) * Polynomial.X ^ i) (k + 1), polyCoe]
  have hdle : d ≤ k + 1 := Nat.divisor_le hd
  set Q : PowerSeries ℤ := ((∑ i ∈ range (k + 1), Polynomial.C (b i : ℤ) * Polynomial.X ^ i :
    Polynomial ℤ) : PowerSeries ℤ) with hQ
  have ht := truncDvd (k + 1)
  have hXB : X ∣ Bs := X_dvd_of_cc _ cc_Bs
  have hXQ : X ∣ Q := by
    have h1 : X ∣ Bs - Q := dvd_trans (dvd_pow_self X (by omega)) ht
    have := dvd_sub hXB h1
    rwa [sub_sub_cancel] at this
  symm
  exact coeff_eq_of_dvd _ _ (k + 2) (cube_dvd _ _ _ ht hXB hXQ) d (by omega)

theorem inv_eq : invOfUnit (1 - X : PowerSeries ℤ) 1 = PowerSeries.mk 1 := by
  have h1 : (1 - X : PowerSeries ℤ) * invOfUnit (1 - X) 1 = 1 := mul_invOfUnit _ _ (by simp)
  have h2 : (1 - X : PowerSeries ℤ) * PowerSeries.mk 1 = 1 := by
    rw [mul_comm]; exact mk_one_mul_one_sub_eq_one ℤ
  have hu : IsUnit (1 - X : PowerSeries ℤ) := IsUnit.of_mul_eq_one _ h2
  exact hu.mul_left_cancel (h1.trans h2.symm)

theorem L_As : L As = Bs := by
  ext m
  simp only [L, coeff_mk, As, Bs]
  rcases m with _ | k
  · simp [b_zero]
  · rw [Nat.sum_div_divisors (k + 1) (fun d => (a d : ℤ)), E1]
    simp only [E2]
    rw [sum_add_distrib, sum_ite_eq']
    simp

theorem As_eq : As = X + Bs ^ 3 := by
  ext n
  rw [map_add, coeff_X]
  simp only [As, coeff_mk]
  rw [E2]

theorem cc_As : constantCoeff As = 0 := by
  rw [As_eq, map_add, map_pow, cc_Bs]
  simp

theorem isA_As : IsA382318 As := by
  refine ⟨cc_As, ?_⟩
  rw [sumSubst_eq As cc_As, L_As]
  exact As_eq

theorem isB_Bs : IsA382319 Bs := by
  refine ⟨cc_Bs, ?_⟩
  rw [sumSubstCube_eq Bs cc_Bs, inv_eq]
  ext m
  rw [map_add]
  rcases m with _ | k
  · simp [Bs, L, b_zero]
  · rw [coeff_succ_X_mul]
    simp only [Bs, L, coeff_mk]
    rw [Nat.sum_div_divisors (k + 1) (fun d => coeff d (mk (fun n => (b n : ℤ)) ^ 3)), E1]
    rfl

end A382318C2Proof

open A382318C2Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a382318_c2.main := by
  have hAu : ∀ A, OMA.S_oeis_a382318_c2.IsA382318 A → A = As := fun A hA => uniqA A As hA isA_As
  have hBu : ∀ B, OMA.S_oeis_a382318_c2.IsA382319 B → B = Bs := fun B hB => uniqB B Bs hB isB_Bs
  have hcA : ∀ A, OMA.S_oeis_a382318_c2.IsA382318 A → ∀ n : ℕ,
      PowerSeries.coeff n A = (OMA.S_oeis_a382318_c2.a n : ℤ) := by
    intro A hA n; rw [hAu A hA]; simp [As]
  have hcB : ∀ B, OMA.S_oeis_a382318_c2.IsA382319 B → ∀ n : ℕ,
      PowerSeries.coeff n B = (OMA.S_oeis_a382318_c2.b n : ℤ) := by
    intro B hB n; rw [hBu B hB]; simp [Bs]
  obtain ⟨p1, p2⟩ := parent_main
  refine ⟨⟨p1, p2⟩, ⟨As, isA_As, hAu⟩, ⟨Bs, isB_Bs, hBu⟩, ?_, hcA, hcB⟩
  intro A B hA hB
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · rw [hcA A hA, hcB B hB]
    have := p1 n
    omega
  · rw [hcA A hA, hcA A hA]
    have := p2 n hn
    omega
