import OMAStatements.S_oeis_a174171_c2
import Mathlib

/-! Proof of the completing edition oeis-a174171-c2.
Part (i) is the proof on upstream main (proofs/oeis-a174171.lean, by @jacksundaynature,
PR #131679, after the first proof by @ivillar, PR #38039), copied with namespaces renamed.
Parts (ii) and (iii) count Motzkin paths by height, compare the transform with the coefficients
of x^h G^(h+1) for the closed-form series G, and then apply (i). The formal square root is the
binomial series (1+u)^(1/2) substituted into the discriminant minus 1. -/

open PowerSeries

theorem A174171c2.parent : ∀ S G : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 →
    coeff 0 S = 1 →
    2 * X ^ 2 * G = 1 - X - 2 * X ^ 2 - S →
    ∀ n : ℕ, 4 ≤ n →
      (2 + (n : ℚ)) * coeff n G + (-1 - 2 * (n : ℚ)) * coeff (n - 1) G +
        (7 - 7 * (n : ℚ)) * coeff (n - 2) G + (-10 + 4 * (n : ℚ)) * coeff (n - 3) G +
        (-16 + 4 * (n : ℚ)) * coeff (n - 4) G = 0 := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (4*X^4)*G = 2*X^2 - 2*X^3 - 4*X^4 + (-2*X^2)*S := by
    linear_combination (2*X^2)*h2
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-X + 2*X^2 + 7*X^3 - 4*X^4 - 4*X^5) + G * (-2 + 3*X + 7*X^2 - 2*X^3) = -2 - 4*X^2 :=
    mul_left_cancel₀ (show (X^5*(16) : ℚ⟦X⟧) ≠ 0 from mul_ne_zero (pow_ne_zero _ X_ne_zero) (fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h)) (by linear_combination (-4*X^2 + 8*X^3 + 28*X^4 - 16*X^5 - 16*X^6)*e2 - (-8*X + 20*X^2 + 84*X^3 - 56*X^4 - 64*X^5)*hD + (4*X^4)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have h := congrArg (coeff (m+4)) h
  rcases m with _|m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢ <;>
  linarith

namespace A174171c2
open OMA.S_oeis_a174171_c2 Finset

def V (h : ℤ) (l : List (Fin 3)) : Prop :=
  (∀ j : ℕ, 0 ≤ h + ((l.take j).map step).sum) ∧ h + (l.map step).sum = 0

lemma V_nil (h : ℤ) : V h [] ↔ h = 0 := by
  simp only [V, List.take_nil, List.map_nil, List.sum_nil, add_zero]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨fun _ => le_rfl, rfl⟩

lemma V_cons (h : ℤ) (s : Fin 3) (l : List (Fin 3)) :
    V h (s :: l) ↔ 0 ≤ h ∧ V (h + step s) l := by
  constructor
  · rintro ⟨hp, hs⟩
    refine ⟨by simpa using hp 0, fun j => ?_, ?_⟩
    · have := hp (j + 1)
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at this
      linarith
    · simp only [List.map_cons, List.sum_cons] at hs
      linarith
  · rintro ⟨h0, hp, hs⟩
    refine ⟨fun j => ?_, ?_⟩
    · rcases j with _ | j
      · simpa using h0
      · have := hp j
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        linarith
    · simp only [List.map_cons, List.sum_cons]
      linarith

def cnt : ℕ → ℤ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | n + 1, h => if 0 ≤ h then cnt n (h - 1) + cnt n h + cnt n (h + 1) else 0

lemma cnt_neg (n : ℕ) (h : ℤ) (hh : h < 0) : cnt n h = 0 := by
  cases n with
  | zero => simp [cnt]; omega
  | succ n => simp [cnt]; omega

lemma splitHead (n : ℕ) (f : (Fin (n+1) → Fin 3) → ℕ) :
    ∑ x, f x = ∑ d, ∑ y : Fin n → Fin 3, f (Fin.cons d y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp, Fintype.sum_prod_type]
  rfl

open Classical in
lemma card_V (n : ℕ) : ∀ h : ℤ,
    (univ.filter fun w : Fin n → Fin 3 => V h (List.ofFn w)).card = cnt n h := by
  induction n with
  | zero =>
    intro h
    simp only [List.ofFn_zero, V_nil, cnt]
    by_cases hh : h = 0 <;> simp [hh]
  | succ n ih =>
    intro h
    rw [card_filter, splitHead]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, V_cons]
    by_cases hh : 0 ≤ h
    · simp only [hh, true_and, cnt, if_true]
      simp only [← card_filter, ih, Fin.sum_univ_three]
      simp [step]
      ring_nf
    · simp [hh, cnt]

lemma motzkin_eq (n : ℕ) : motzkin n = cnt n 0 := by
  classical
  rw [motzkin, Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_V n 0]
  congr 1
  ext w
  simp [IsMotzkinPath, V]

def T (n : ℕ) (h : ℤ) : ℕ :=
  ∑ k ∈ range (n + 1), (n - k).choose k * 2 ^ k * cnt (n - 2 * k) h

lemma T_eq (n : ℕ) (h : ℤ) (N : ℕ) (hN : n + 1 ≤ N) :
    T n h = ∑ k ∈ range N, (n - k).choose k * 2 ^ k * cnt (n - 2 * k) h := by
  apply sum_subset (range_subset_range.mpr hN)
  intro k hk hk'
  simp only [mem_range] at hk hk'
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma a_eq (n : ℕ) : a n = T n 0 := by
  rw [a, T]
  simp only [motzkin_eq]
  apply sum_subset (range_subset_range.mpr (by omega))
  intro k hk hk'
  simp only [mem_range] at hk hk'
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma pascal' (n k : ℕ) (hk : k ≤ n + 1) :
    (n + 1 - k).choose (k + 1) = (n - k).choose k + (n - k).choose (k + 1) := by
  rcases Nat.lt_or_ge k (n + 1) with h | h
  · rw [show n + 1 - k = (n - k) + 1 by omega, Nat.choose_succ_succ]
  · have : k = n + 1 := by omega
    subst this
    simp

lemma T_rec (n : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    T (n + 2) h = T (n + 1) (h - 1) + T (n + 1) h + T (n + 1) (h + 1) + 2 * T n h := by
  -- split off k = 0 and apply Pascal
  have e1 : T (n + 2) h = ∑ k ∈ range (n + 2), (n - k).choose k * 2 ^ (k + 1) * cnt (n - 2 * k) h
      + ∑ k ∈ range (n + 3), (n + 1 - k).choose k * 2 ^ k * cnt (n + 2 - 2 * k) h := by
    rw [T, sum_range_succ', sum_range_succ' (n := n + 2)]
    simp only [Nat.sub_zero, Nat.choose_zero_right, pow_zero, mul_zero, one_mul]
    rw [← add_assoc, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro k hk
    simp only [mem_range] at hk
    rw [show n + 2 - (k + 1) = n + 1 - k by omega, show n + 2 - 2 * (k + 1) = n - 2 * k by omega,
      show n + 1 - (k + 1) = n - k by omega, pascal' n k (by omega)]
    ring
  have e2 : ∑ k ∈ range (n + 2), (n - k).choose k * 2 ^ (k + 1) * cnt (n - 2 * k) h = 2 * T n h := by
    rw [T_eq n h (n + 2) (by omega), mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  have e3 : ∑ k ∈ range (n + 3), (n + 1 - k).choose k * 2 ^ k * cnt (n + 2 - 2 * k) h =
      T (n + 1) (h - 1) + T (n + 1) h + T (n + 1) (h + 1) := by
    rw [T_eq (n + 1) (h - 1) (n + 3) (by omega), T_eq (n + 1) h (n + 3) (by omega),
      T_eq (n + 1) (h + 1) (n + 3) (by omega), ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases Nat.lt_or_ge (n + 1 - k) k with hlt | hge
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · rw [show n + 2 - 2 * k = (n + 1 - 2 * k) + 1 by omega]
      simp only [cnt, hh, if_true]
      ring
  rw [e1, e2, e3]
  ring


open PowerSeries

lemma series_T (G : ℚ⟦X⟧) (hG : G = 1 + X * G + 2 * X ^ 2 * G + X ^ 2 * G ^ 2) :
    ∀ n : ℕ, ∀ h : ℕ, (T n h : ℚ) = coeff n (X ^ h * G ^ (h + 1)) := by
  have g0 : coeff 0 G = 1 := by
    have := congrArg (coeff 0) hG
    simpa [pow_two, ← mul_assoc, coeff_zero_eq_constantCoeff] using this
  have g1 : coeff 1 G = 1 := by
    have hG' : G = 1 + X * (G + X * (2 * G + G ^ 2)) := by linear_combination hG
    have := congrArg (coeff 1) hG'
    simp only [map_add, coeff_one, coeff_succ_X_mul, coeff_zero_X_mul] at this
    simpa [g0] using this
  have cG (m : ℕ) : constantCoeff (G ^ m) = 1 := by
    rw [map_pow, ← coeff_zero_eq_constantCoeff_apply, g0, one_pow]
  have key (h : ℕ) : X ^ h * G ^ (h + 1) = X ^ h * G ^ h + X * (X ^ h * G ^ (h + 1)) +
      2 * X ^ 2 * (X ^ h * G ^ (h + 1)) + X * (X ^ (h + 1) * G ^ (h + 2)) := by
    linear_combination (X ^ h * G ^ h) * hG
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    match n, ih with
    | 0, _ =>
      rw [coeff_X_pow_mul']
      rcases h with _ | h
      · simp [T, cnt, g0]
      · simp [T, cnt]
        omega
    | 1, _ =>
      rw [coeff_X_pow_mul']
      rcases h with _ | _ | h
      · simp [T, cnt, sum_range_succ, g1]
      · simp [T, cnt, sum_range_succ, coeff_zero_eq_constantCoeff, cG]
      · simp [T, cnt, sum_range_succ]
        intro _
        split_ifs <;> first | omega | simp
    | m + 2, ih =>
      rw [T_rec m h (by positivity), key h]
      simp only [map_add, coeff_succ_X_mul, Nat.cast_add, Nat.cast_mul]
      rw [show (2 : ℚ⟦X⟧) * X ^ 2 * (X ^ h * G ^ (h + 1)) =
        C (2 : ℚ) * (X * (X * (X ^ h * G ^ (h + 1)))) by
          rw [map_ofNat]; ring]
      rw [coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul]
      rw [← ih m (by omega) h, ← ih (m + 1) (by omega) h, ← ih (m + 1) (by omega) (h + 1)]
      have hc : ((h + 1 : ℕ) : ℤ) = (h : ℤ) + 1 := by push_cast; ring
      rw [hc]
      rcases h with _ | h
      · have : T (m + 1) ((0 : ℕ) - 1 : ℤ) = 0 := by
          simp only [T]
          apply sum_eq_zero
          intro k _
          rw [cnt_neg _ _ (by simp)]
          simp
        rw [this]
        simp [coeff_one]
        ring
      · have hc2 : (((h + 1 : ℕ) : ℤ) - 1) = ((h : ℕ) : ℤ) := by push_cast; ring
        rw [hc2, show X ^ (h + 1) * G ^ (h + 1) = X * (X ^ h * G ^ (h + 1)) by ring,
          coeff_succ_X_mul, ← ih (m + 1) (by omega) h]
        push_cast
        ring


noncomputable def sqrtOnePlus (f : PowerSeries ℚ) : PowerSeries ℚ :=
  (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst f

lemma sq_sqrtOnePlus (f : PowerSeries ℚ) (hf : constantCoeff f = 0) :
    sqrtOnePlus f ^ 2 = 1 + f := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have hB : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
    rw [sq, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
      binomialSeries_nat, pow_one]
  rw [sqrtOnePlus, ← subst_pow hs, hB, subst_add hs, subst_X hs]
  have h1 : (1 : PowerSeries ℚ).subst f = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C]; rfl
  rw [h1]

lemma constantCoeff_sqrtOnePlus (f : PowerSeries ℚ) (hf : constantCoeff f = 0) :
    constantCoeff (sqrtOnePlus f) = 1 := by
  have hs : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have h : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
      = 1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) := by ring
  rw [sqrtOnePlus, h, subst_add hs]
  have h1 : (1 : PowerSeries ℚ).subst f = 1 := by
    rw [← map_one (C (R := ℚ)), subst_C]; rfl
  rw [h1, map_add, map_one]
  have h2 := constantCoeff_subst_eq_zero (a := f) hf
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) (by simp)
  have : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1).subst f) = 0 := h2
  rw [this, add_zero]

/-- A square root of the discriminant, and the series G it determines. -/
lemma exists_SG : ∃ S G : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 ∧
    coeff 0 S = 1 ∧ 2 * X ^ 2 * G = 1 - X - 2 * X ^ 2 - S := by
  set f : ℚ⟦X⟧ := -2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 with hf
  have hf0 : constantCoeff f = 0 := by simp [hf]
  set S := sqrtOnePlus f
  have hS : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 := by
    rw [sq_sqrtOnePlus f hf0, hf]; ring
  have s0 : coeff 0 S = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_sqrtOnePlus f hf0
  have s1 : coeff 1 S = -1 := by
    have := congrArg (coeff 1) hS
    simp [sq, coeff_mul, Finset.Nat.antidiagonal_succ, s0, coeff_X, coeff_X_pow, coeff_one] at this
    have c2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat _ 2
    rw [c2] at this
    linarith
  have hdvd : X ^ 2 ∣ (1 - X - 2 * X ^ 2 - S : ℚ⟦X⟧) := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · have s0c : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, s0]
      simp [s0c]
    · simp [coeff_X, coeff_one, s1, show (2 : ℚ⟦X⟧) * X ^ 2 = X * (2 * X) by ring, coeff_succ_X_mul]
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨S, C (1 / 2 : ℚ) * Q, hS, s0, ?_⟩
  rw [hQ, show (2 : ℚ⟦X⟧) * X ^ 2 * (C (1 / 2 : ℚ) * Q) = C (2 * (1 / 2) : ℚ) * (X ^ 2 * Q) by
    rw [map_mul, map_ofNat]; ring]
  norm_num

lemma quad (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4)
    (hG : 2 * X ^ 2 * G = 1 - X - 2 * X ^ 2 - S) :
    G = 1 + X * G + 2 * X ^ 2 * G + X ^ 2 * G ^ 2 := by
  have h : (X ^ 2 * 4 : ℚ⟦X⟧) * (G - (1 + X * G + 2 * X ^ 2 * G + X ^ 2 * G ^ 2)) = 0 := by
    have hS' : S = 1 - X - 2 * X ^ 2 - 2 * X ^ 2 * G := by linear_combination hG
    rw [hS'] at hS
    linear_combination (-1 : ℚ⟦X⟧) * hS
  have hne : (X ^ 2 * 4 : ℚ⟦X⟧) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ X_ne_zero) ?_
    intro h4
    have := congrArg constantCoeff h4
    rw [map_ofNat, map_zero] at this
    norm_num at this
  have := (mul_eq_zero.mp h).resolve_left hne
  linear_combination this

lemma sqrt_unique (S S' : ℚ⟦X⟧) (hS : S ^ 2 = S' ^ 2) (h0 : coeff 0 S = 1) (h0' : coeff 0 S' = 1) :
    S = S' := by
  have h : (S - S') * (S + S') = 0 := by linear_combination hS
  rcases mul_eq_zero.mp h with h | h
  · linear_combination h
  · have := congrArg (coeff 0) h
    rw [map_add, h0, h0', map_zero] at this
    norm_num at this

theorem final_parts :
    (∀ S : ℚ⟦X⟧, S ^ 2 = 1 - 2 * X - 7 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 → coeff 0 S = 1 →
      2 * X ^ 2 * PowerSeries.mk (fun n => (a n : ℚ)) = 1 - X - 2 * X ^ 2 - S) ∧
    (∀ n : ℕ, 4 ≤ n →
      ((n : ℤ) + 2) * a n - (2 * n + 1) * a (n - 1) + 7 * (1 - n) * a (n - 2) +
        2 * (2 * n - 5) * a (n - 3) + 4 * (n - 4) * a (n - 4) = 0) := by
  obtain ⟨S, G, hS, hS0, hG⟩ := exists_SG
  have hq := quad S G hS hG
  have hcoef : ∀ n, coeff n G = (a n : ℚ) := by
    intro n
    have := series_T G hq n 0
    simp only [pow_zero, one_mul, zero_add, pow_one, Nat.cast_zero] at this
    rw [a_eq, ← this]
  have hmk : PowerSeries.mk (fun n => (a n : ℚ)) = G := by
    ext n; rw [coeff_mk, hcoef]
  refine ⟨fun S' hS' hS'0 => ?_, fun n hn => ?_⟩
  · have : S' = S := sqrt_unique S' S (by rw [hS', hS]) hS'0 hS0
    rw [hmk, hG, this]
  · have h := A174171c2.parent S G hS hS0 hG n hn
    simp only [hcoef] at h
    have h' : (((n : ℤ) + 2) * a n - (2 * n + 1) * a (n - 1) + 7 * (1 - n) * a (n - 2) +
        2 * (2 * n - 5) * a (n - 3) + 4 * (n - 4) * a (n - 4) : ℤ) = ((0 : ℤ) : ℚ) := by
      push_cast
      linear_combination h
    exact_mod_cast h'

end A174171c2

theorem OMA.solution : type_of% @OMA.S_oeis_a174171_c2.main :=
  ⟨A174171c2.parent, A174171c2.final_parts.1, A174171c2.final_parts.2⟩
