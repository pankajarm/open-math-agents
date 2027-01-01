import OMAStatements.S_arxiv_2212_10116_c2
import Mathlib

namespace CTSeq
open OMA.S_arxiv_2212_10116_c2 AddMonoidAlgebra

variable {d : ℕ}

abbrev A (R : Type) [Semiring R] (d : ℕ) := AddMonoidAlgebra R (Fin d → ℤ)

lemma ct_single_mul {R : Type} [CommRing R] (a : Fin d → ℤ) (r : R) (f : A R d) :
    (single a r * f).coeff 0 = r * f.coeff (-a) := by
  rw [coeff_single_mul_apply]; simp

/-- Frobenius modulo `p` -/
lemma frob {p : ℕ} (hp : p.Prime) (f : A ℤ d) :
    ∃ h : A ℤ d, f ^ p = mapDomain (fun a => p • a) f + (p : A ℤ d) * h := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp [hp.ne_zero]⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp f g
    refine ⟨a + b + f * g * r, ?_⟩
    rw [mapDomain_add, hr, ha, hb]
    generalize mapDomain _ f = F
    generalize mapDomain _ g = G
    ring
  | single a c =>
    have := Fact.mk hp
    have h1 : (p : ℤ) ∣ c ^ p - c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
    obtain ⟨m, hm⟩ := h1
    refine ⟨single (p • a) m, ?_⟩
    have e : (p : A ℤ d) = single 0 (p : ℤ) := by
      rw [← map_natCast (singleZeroRingHom : ℤ →+* A ℤ d)]; rfl
    rw [AddMonoidAlgebra.single_pow, mapDomain_single, e, single_mul_single, zero_add, ← single_add]
    congr 1; linarith

/-- the constant term of an expanded polynomial times a small one -/
lemma ct_expand {p B : ℕ} (hB : B < p) {R : A ℤ d} (hR : ∀ a, R.coeff a ≠ 0 → ∀ i, (a i).natAbs ≤ B) (f : A ℤ d) :
    (mapDomain (fun a => p • a) f * R).coeff 0 = f.coeff 0 * R.coeff 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [mapDomain_add, add_mul, coeff_add, Finsupp.add_apply, hf, hg, coeff_add, Finsupp.add_apply]; ring
  | single a c =>
    rw [mapDomain_single, ct_single_mul]
    by_cases ha : a = 0
    · subst ha; simp
    · have h1 : R.coeff (-(p • a)) = 0 := by
        by_contra h
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
        have := hR _ h i
        simp only [Pi.neg_apply, Pi.smul_apply] at this
        simp only [nsmul_eq_mul, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at this
        have h2 : 1 ≤ (a i).natAbs := Int.natAbs_pos.2 hi
        nlinarith
      rw [h1, coeff_single, Finsupp.single_eq_of_ne (Ne.symm ha)]; simp

lemma exists_bound (R : A ℤ d) : ∃ B : ℕ, ∀ a, R.coeff a ≠ 0 → ∀ i, (a i).natAbs ≤ B := by
  refine ⟨∑ a ∈ R.coeff.support, ∑ i, (a i).natAbs, fun a ha i => ?_⟩
  calc (a i).natAbs ≤ ∑ i, (a i).natAbs := Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (f := fun a : Fin d → ℤ => ∑ i, (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 ha)

/-- integer congruence -/
lemma congr_int (P Q : A ℤ d) (k : ℕ) : ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
    (p : ℤ) ∣ (P ^ (p + k) * Q).coeff 0 - P.coeff 0 * (P ^ k * Q).coeff 0 := by
  obtain ⟨B, hB⟩ := exists_bound (P ^ k * Q)
  refine ⟨B, fun p hp hpB => ?_⟩
  obtain ⟨h, hh⟩ := frob hp P
  have e : (p : A ℤ d) = single 0 (p : ℤ) := by
    rw [← map_natCast (singleZeroRingHom : ℤ →+* A ℤ d)]; rfl
  have : P ^ (p + k) * Q = mapDomain (fun a => p • a) P * (P ^ k * Q) + single 0 (p : ℤ) * (h * (P ^ k * Q)) := by
    rw [pow_add, hh, e]; ring
  rw [this, coeff_add, Finsupp.add_apply, ct_expand hpB hB, ct_single_mul]
  exact ⟨_, by rw [add_sub_cancel_left]⟩

/-- clearing denominators -/
lemma clear (P : A ℚ d) : ∃ (D : ℕ) (P' : A ℤ d), 0 < D ∧ mapRingHom _ (Int.castRingHom ℚ) P' = single 0 (D : ℚ) * P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨1, 0, one_pos, by simp⟩
  | add f g hf hg =>
    obtain ⟨D, f', hD, hf⟩ := hf
    obtain ⟨E, g', hE, hg⟩ := hg
    refine ⟨D * E, single 0 (E : ℤ) * f' + single 0 (D : ℤ) * g', Nat.mul_pos hD hE, ?_⟩
    have e : (single 0 ((D * E : ℕ) : ℚ) : A ℚ d) = single 0 (D : ℚ) * single 0 (E : ℚ) := by
      rw [single_mul_single]; simp
    rw [map_add, map_mul, map_mul, hf, hg, mapRingHom_single, mapRingHom_single, e]
    simp only [map_natCast]; ring
  | single a c =>
    refine ⟨c.den, single a c.num, c.pos, ?_⟩
    rw [mapRingHom_single, single_mul_single, zero_add, mul_comm, Rat.mul_den_eq_num]; rfl

lemma ct_int (P' Q' : A ℤ d) (P Q : A ℚ d) (D E n : ℕ)
    (hP : mapRingHom _ (Int.castRingHom ℚ) P' = single 0 (D : ℚ) * P)
    (hQ : mapRingHom _ (Int.castRingHom ℚ) Q' = single 0 (E : ℚ) * Q) :
    (((P' ^ n * Q').coeff 0 : ℤ) : ℚ) = (D : ℚ) ^ n * E * (P ^ n * Q).coeff 0 := by
  have h : mapRingHom _ (Int.castRingHom ℚ) (P' ^ n * Q') = single 0 ((D : ℚ) ^ n) * (single 0 (E : ℚ) * (P ^ n * Q)) := by
    rw [map_mul, map_pow, hP, hQ, mul_pow, AddMonoidAlgebra.single_pow, smul_zero]; ring
  have := congrArg (fun f : A ℚ d => f.coeff 0) h
  simp only [coeff_mapRingHom, ct_single_mul, neg_zero] at this
  rw [mul_assoc, ← this]; rfl

/-- the key recursion for values that are attained infinitely often -/
lemma key (P Q : A ℚ d) (k : ℕ) (v : ℚ)
    (hv : ∀ B : ℕ, ∃ p, B < p ∧ p.Prime ∧ (P ^ (p + k) * Q).coeff 0 = v) :
    v = P.coeff 0 * (P ^ k * Q).coeff 0 := by
  obtain ⟨D, P', hD, hP⟩ := clear P
  obtain ⟨E, Q', hE, hQ⟩ := clear Q
  obtain ⟨B, hB⟩ := congr_int P' Q' k
  have hP0 : ((P'.coeff 0 : ℤ) : ℚ) = D * P.coeff 0 := by
    have := congrArg (fun f : A ℚ d => f.coeff 0) hP
    simp only [coeff_mapRingHom, ct_single_mul, neg_zero] at this
    rw [← this]; rfl
  set Z : ℤ := (D : ℤ) ^ (k + 1) * E * v.num - v.den * (P'.coeff 0 * (P' ^ k * Q').coeff 0) with hZ
  have hz : Z = 0 := by
    obtain ⟨p, hp1, hp, hpv⟩ := hv (max B Z.natAbs)
    have := Fact.mk hp
    have h1 := hB p hp (lt_of_le_of_lt (le_max_left _ _) hp1)
    have h2 := ct_int P' Q' P Q D E (p + k) hP hQ
    rw [hpv] at h2
    have h3 : (v.den : ℤ) * (P' ^ (p + k) * Q').coeff 0 = (D : ℤ) ^ (p + k) * E * v.num := by
      have : (v.den : ℚ) * (((P' ^ (p + k) * Q').coeff 0 : ℤ) : ℚ) = (D : ℚ) ^ (p + k) * E * v.num := by
        rw [h2, ← Rat.mul_den_eq_num v]; ring
      exact_mod_cast this
    have h4 : (p : ℤ) ∣ (D : ℤ) ^ (p + k) - (D : ℤ) ^ (k + 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [pow_add, ZMod.pow_card]; ring
    have h5 : (p : ℤ) ∣ Z := by
      have e : Z = v.den * ((P' ^ (p + k) * Q').coeff 0 - P'.coeff 0 * (P' ^ k * Q').coeff 0)
          - ((D : ℤ) ^ (p + k) - (D : ℤ) ^ (k + 1)) * (E * v.num) := by
        rw [hZ]; linear_combination (-1 : ℤ) * h3
      rw [e]; exact dvd_sub (h1.mul_left _) (h4.mul_right _)
    by_contra hne
    have := Nat.le_of_dvd (Int.natAbs_pos.2 hne) (Int.natCast_dvd.1 h5)
    exact absurd (lt_of_le_of_lt (le_max_right _ _) hp1) (by omega)
  have h6 := ct_int P' Q' P Q D E k hP hQ
  have h7 : (D : ℚ) ^ (k + 1) * E * v.num - v.den * ((D * P.coeff 0) * ((D : ℚ) ^ k * E * (P ^ k * Q).coeff 0)) = 0 := by
    rw [← hP0, ← h6]; exact_mod_cast hz
  rw [← Rat.mul_den_eq_num v] at h7
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hE' : (E : ℚ) ≠ 0 := by exact_mod_cast hE.ne'
  have hv' : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
  have h8 : ((D : ℚ) ^ (k + 1) * E * v.den) * (v - P.coeff 0 * (P ^ k * Q).coeff 0) = 0 := by
    rw [← h7]; ring
  have := (mul_eq_zero.1 h8).resolve_left (by positivity)
  linarith

lemma per_mul {s : ℕ → ℚ} {T N : ℕ} (h : ∀ n, N ≤ n → s (n + T) = s n) (j n : ℕ) (hn : N ≤ n) :
    s (n + j * T) = s n := by
  induction j with
  | zero => simp
  | succ j ih => rw [show n + (j + 1) * T = (n + j * T) + T by ring, h _ (by omega), ih]

lemma classify {s : ℕ → ℚ} (hs : EventuallyPeriodic s) (hc : IsConstantTerm s) :
    (∃ N, ∀ n, N ≤ n → s n = 0) ∨ ∃ c, (∀ n, s n = c) ∨ ∀ n, s n = c * (-1) ^ n := by
  obtain ⟨T, N, hT, hper⟩ := hs
  obtain ⟨d, P, Q, hPQ⟩ := hc
  set γ := P.coeff 0
  -- s(k + 1 + N T) = γ s(k)
  have hk : ∀ k, s (k + 1 + N * T) = γ * s k := by
    intro k
    rw [hPQ k]
    refine key P Q k _ fun B => ?_
    obtain ⟨p, hp1, hp, hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (max B (N * T + 1)) hT.ne' (Nat.coprime_one_left T)
    refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hp1, hp, ?_⟩
    rw [← hPQ]
    have hlt := lt_of_le_of_lt (le_max_right B (N * T + 1)) hp1
    have hd : T ∣ p - (1 + N * T) := by
      refine (Nat.modEq_iff_dvd' (by omega)).1 ?_
      exact (Nat.ModEq.symm (hpm.trans (by simp [Nat.ModEq])))
    obtain ⟨j, hj⟩ := hd
    have hNT : N ≤ N * T := Nat.le_mul_of_pos_right N hT
    rw [show p + k = (k + 1 + N * T) + j * T by rw [mul_comm j T, ← hj]; omega]
    exact per_mul hper j _ (by omega)
  have hNT : N ≤ N * T := Nat.le_mul_of_pos_right N hT
  have h1 : ∀ n, N ≤ n → s (n + 1) = γ * s n := by
    intro n hn; rw [← hk n, per_mul hper N (n + 1) (by omega)]
  have h2 : ∀ j n, N ≤ n → s (n + j) = γ ^ j * s n := by
    intro j n hn
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, h1 _ (by omega), ih, pow_succ]; ring
  by_cases h0 : s N = 0
  · left; refine ⟨N, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [h2 j N le_rfl, h0, mul_zero]
  · right
    have h3 : γ ^ T = 1 := by
      have := h2 T N le_rfl
      rw [hper N le_rfl] at this
      exact mul_right_cancel₀ h0 (by rw [one_mul, ← this])
    have hγ : γ ≠ 0 := by intro h; rw [h, zero_pow hT.ne'] at h3; exact zero_ne_one h3
    -- s n = s N * γ^(n + N T) / γ^N ... ; uniform formula
    have h4 : ∀ n, s (n + 1) = γ * s n := by
      intro n
      have a := hk n
      have b := hk (n + 1)
      rw [show n + 1 + 1 + N * T = (n + 1 + N * T) + 1 by ring, h1 _ (by omega), a] at b
      exact mul_left_cancel₀ hγ b.symm
    have h5 : ∀ n, s n = s 0 * γ ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [h4, ih, pow_succ]; ring
    have h6 : γ = 1 ∨ γ = -1 := by
      have : |γ| = 1 := by
        have h : |γ| ^ T = 1 := by rw [← abs_pow, h3, abs_one]
        exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hT.ne').1 h
      exact eq_or_eq_neg_of_abs_eq this
    refine ⟨s 0, ?_⟩
    rcases h6 with h | h
    · left; intro n; rw [h5 n, h]; simp
    · right; intro n; rw [h5 n, h]

/-- `n ↦ ct((1+x)^n Q)` -/
def Good (f : ℕ → ℚ) : Prop := ∃ Q : A ℚ 1, ∀ n, f n = ((1 + single 1 1) ^ n * Q).coeff 0

lemma Good.add {f g : ℕ → ℚ} (hf : Good f) (hg : Good g) : Good (fun n => f n + g n) := by
  obtain ⟨Q, hQ⟩ := hf; obtain ⟨R, hR⟩ := hg
  exact ⟨Q + R, fun n => by change f n + g n = _; rw [mul_add, coeff_add, Finsupp.add_apply, hQ, hR]⟩

lemma Good.smul {f : ℕ → ℚ} (c : ℚ) (hf : Good f) : Good (fun n => c * f n) := by
  obtain ⟨Q, hQ⟩ := hf
  exact ⟨single 0 c * Q, fun n => by change c * f n = _; rw [mul_left_comm, ct_single_mul, neg_zero, hQ]⟩

lemma good_choose (k : ℕ) : Good (fun n => (n.choose k : ℚ)) := by
  refine ⟨single (-(k • 1)) 1, fun n => ?_⟩
  rw [mul_comm, ct_single_mul, neg_neg, one_mul, add_comm, add_pow, coeff_sum, Finsupp.finsetSum_apply]
  have e : ∀ m ∈ Finset.range (n + 1), ((single 1 1 ^ m * 1 ^ (n - m) * (n.choose m : A ℚ 1)).coeff (k • 1))
      = if m = k then (n.choose m : ℚ) else 0 := by
    intro m _
    have e2 : ((n.choose m : ℕ) : A ℚ 1) = single 0 ((n.choose m : ℕ) : ℚ) := by
      rw [← map_natCast (singleZeroRingHom : ℚ →+* A ℚ 1)]; rfl
    rw [one_pow, mul_one, AddMonoidAlgebra.single_pow, e2, single_mul_single, coeff_single, Finsupp.single_apply]
    have : (m • (1 : Fin 1 → ℤ) + 0 = k • 1) ↔ m = k := by
      constructor
      · intro h; have := congrFun h 0; simpa using this
      · rintro rfl; simp
    simp only [this, one_pow, one_mul]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · change (n.choose k : ℚ) = 0
    rw [Nat.choose_eq_zero_of_lt (by simpa using h)]; simp

lemma good_pow (j : ℕ) : ∀ k : ℕ, Good (fun n => (n : ℚ) ^ j * (n.choose k : ℚ)) := by
  induction j with
  | zero => intro k; simpa using good_choose k
  | succ j ih =>
    intro k
    have := ((ih (k + 1)).smul (k + 1)).add ((ih k).smul k)
    convert this using 2 with n
    have h := Nat.choose_succ_right_eq n k
    have h' : ((n.choose (k + 1) : ℕ) : ℚ) * (k + 1) = n.choose k * (n - k) := by
      rcases le_or_gt k n with hk | hk
      · rw [← Nat.cast_sub hk]; exact_mod_cast h
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]; simp
    rw [pow_succ]; linear_combination (-(n : ℚ) ^ j) * h'

lemma good_poly (f : Polynomial ℚ) : Good (fun n => f.eval (n : ℚ)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial j c => simpa using (good_pow j 0).smul c

lemma poly_ct (f : Polynomial ℚ) (μ : ℚ) : IsConstantTerm (fun n => f.eval (n : ℚ) * μ ^ n) := by
  obtain ⟨Q, hQ⟩ := good_poly f
  refine ⟨1, single 0 μ * (1 + single 1 1), Q, fun n => ?_⟩
  rw [mul_pow, AddMonoidAlgebra.single_pow, smul_zero, mul_assoc, ct_single_mul, neg_zero, ← hQ]; ring

lemma zero_ct {s : ℕ → ℚ} {N : ℕ} (h : ∀ n, N ≤ n → s n = 0) : IsConstantTerm s := by
  refine ⟨1, single 1 1, ∑ k ∈ Finset.range N, single (-(k • 1)) (s k), fun n => ?_⟩
  rw [AddMonoidAlgebra.single_pow, ct_single_mul, one_pow, one_mul, coeff_sum, Finsupp.finsetSum_apply]
  have e : ∀ m ∈ Finset.range N, ((single (-(m • 1)) (s m) : A ℚ 1).coeff (-(n • 1))) = if m = n then s m else 0 := by
    intro m _
    rw [coeff_single, Finsupp.single_apply]
    have : (-(m • (1 : Fin 1 → ℤ)) = -(n • 1)) ↔ m = n := by
      constructor
      · intro h; have := congrFun h 0; simpa using this
      · rintro rfl; rfl
    simp only [this]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · exact h n (by simpa using h1)

end CTSeq

open CTSeq in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_10116_c2.main := by
  refine ⟨fun s hs => ⟨classify hs, ?_⟩, poly_ct⟩
  rintro (⟨N, h⟩ | ⟨c, h | h⟩)
  · exact zero_ct h
  · have := poly_ct (Polynomial.C c) 1
    convert this using 2 with n
    simp [h]
  · have := poly_ct (Polynomial.C c) (-1)
    convert this using 2 with n
    simp [h]
