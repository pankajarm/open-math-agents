import OMAStatements.S_mo_396914
import Mathlib

namespace OMA.W290.H
open OMA.S_mo_396914.HankelMinors OMA.S_mo_396914.HankelOneSided

theorem sm2 {ι : Type*} [Preorder ι] {x y : ι} (h : x < y) : StrictMono (![x, y] : Fin 2 → ι) := by
  refine Fin.strictMono_iff_lt_succ.2 ?_
  intro i
  fin_cases i
  simpa using h

theorem detzero (k m : ℕ) (h : m < k) (P : Matrix (Fin k) (Fin m) ℝ) (Q : Matrix (Fin m) (Fin k) ℝ) :
    (P * Q).det = 0 := by
  by_contra hd
  have h1 := Matrix.rank_of_isUnit (P * Q) ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hd))
  have h2 := Matrix.rank_mul_le_left P Q
  have h3 := Matrix.rank_le_width P
  simp only [Fintype.card_fin] at h1 h3
  omega

theorem tn1 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ} (h : TN M) (i : ι) (j : κ) :
    0 ≤ M i j := by
  have := h 1 ![i] ![j] (fun p q hpq => absurd hpq (by simp [Subsingleton.elim p q]))
    (fun p q hpq => absurd hpq (by simp [Subsingleton.elim p q]))
  change 0 ≤ Matrix.det (Matrix.of fun p q => M (![i] p) (![j] q)) at this
  simpa [Matrix.det_unique] using this

theorem tn2 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ} (h : TN M) {i1 i2 : ι}
    {j1 j2 : κ} (hi : i1 < i2) (hj : j1 < j2) :
    0 ≤ M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1 := by
  have := h 2 ![i1, i2] ![j1, j2] (sm2 hi) (sm2 hj)
  change 0 ≤ Matrix.det (Matrix.of fun p q => M (![i1, i2] p) (![j1, j2] q)) at this
  simp [Matrix.det_fin_two] at this
  linarith

theorem tn_rank1 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] (M : ι → κ → ℝ) (u : ι → ℝ) (v : κ → ℝ)
    (hM : ∀ i j, M i j = u i * v j) (hnn : ∀ i j, 0 ≤ M i j) : TN M := by
  intro k rows cols _ _
  change 0 ≤ Matrix.det (Matrix.of fun i j => M (rows i) (cols j))
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · simp [Matrix.det_isEmpty]
    · rw [Matrix.det_unique]; exact hnn _ _
  · have e : (Matrix.of fun i j => M (rows i) (cols j)) =
        (Matrix.of fun (i : Fin k) (_ : Fin 1) => u (rows i)) *
          (Matrix.of fun (_ : Fin 1) (j : Fin k) => v (cols j)) := by
      ext i j
      simp [Matrix.mul_apply, hM]
    rw [e, detzero k 1 (by omega)]

theorem tn_rank2 (M : ℕ → ℕ → ℝ) (c : ℝ) (u v : ℕ → ℝ)
    (hM : ∀ i j, M i j = c + u i * v j) (hnn : ∀ i j, 0 ≤ M i j) (hc : 0 ≤ c)
    (hu : Monotone u) (hv : Monotone v) : TN M := by
  intro k rows cols hr hc'
  change 0 ≤ Matrix.det (Matrix.of fun i j => M (rows i) (cols j))
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k
    · simp [Matrix.det_isEmpty]
    · rw [Matrix.det_unique]; exact hnn _ _
    · rw [Matrix.det_fin_two]
      simp only [hM, Matrix.of_apply]
      have h1 := hu (hr.monotone (show (0 : Fin 2) ≤ 1 by decide))
      have h2 := hv (hc'.monotone (show (0 : Fin 2) ≤ 1 by decide))
      have : 0 ≤ c * ((u (rows 1) - u (rows 0)) * (v (cols 1) - v (cols 0))) :=
        mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
      nlinarith
  · have e : (Matrix.of fun i j => M (rows i) (cols j)) =
        (Matrix.of fun (i : Fin k) (l : Fin 2) => ![c, u (rows i)] l) *
          (Matrix.of fun (l : Fin 2) (j : Fin k) => ![1, v (cols j)] l) := by
      ext i j
      simp [Matrix.mul_apply, hM, Fin.sum_univ_two]
    rw [e, detzero k 2 (by omega)]


theorem plus_sym (a : ℤ → ℝ) (i j : ℤ) : plus a i (-j) = plus a i j := by
  unfold plus
  rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

theorem plus_eq (a : ℤ → ℝ) (h : TN (plus a)) {i1 i2 j1 j2 : ℤ} (hi : i1 < i2) (hj : j1 < j2) :
    plus a i1 j1 * plus a i2 j2 = plus a i1 j2 * plus a i2 j1 := by
  have e1 := tn2 h hi hj
  have e2 := tn2 h hi (neg_lt_neg hj)
  rw [plus_sym, plus_sym, plus_sym, plus_sym] at e2
  linarith

theorem plus0 (a : ℤ → ℝ) (i : ℤ) : plus a i 0 = 2 * a i := by
  simp [plus]; ring

theorem plus1 (a : ℤ → ℝ) (i : ℤ) : plus a i 1 = a (i + 1) + a (i - 1) := rfl

theorem rec_of (a : ℤ → ℝ) (h : TN (plus a)) (i0 : ℤ) (h0 : 0 < a i0) :
    ∀ i, a (i + 1) + a (i - 1) = ((a (i0 + 1) + a (i0 - 1)) / a i0) * a i := by
  intro i
  rcases lt_trichotomy i i0 with hi | hi | hi
  · have := plus_eq a h hi (show (0 : ℤ) < 1 by norm_num)
    rw [plus0, plus0, plus1, plus1] at this
    field_simp
    linarith
  · subst hi; field_simp
  · have := plus_eq a h hi (show (0 : ℤ) < 1 by norm_num)
    rw [plus0, plus0, plus1, plus1] at this
    field_simp
    linarith

theorem pos_all (a : ℤ → ℝ) (l : ℝ) (hrec : ∀ i, a (i + 1) + a (i - 1) = l * a i)
    (hnn : ∀ i, 0 ≤ a i) (i0 : ℤ) (h0 : 0 < a i0) : ∀ i, 0 < a i := by
  intro i
  by_contra hc
  have hz : a i = 0 := le_antisymm (not_lt.mp hc) (hnn i)
  have prop : ∀ j, a j = 0 → a (j + 1) = 0 ∧ a (j - 1) = 0 := by
    intro j hj
    have := hrec j
    rw [hj, mul_zero] at this
    have := hnn (j + 1); have := hnn (j - 1)
    constructor <;> linarith
  have hall : ∀ m : ℤ, a (i + m) = 0 := by
    intro m
    induction m using Int.induction_on with
    | zero => simpa using hz
    | succ n ih => rw [← add_assoc]; exact (prop _ ih).1
    | pred n ih => rw [← add_sub_assoc]; exact (prop _ ih).2
  have := hall (i0 - i)
  rw [add_sub_cancel] at this
  linarith

noncomputable def mu (l : ℝ) : ℕ → ℝ
  | 0 => l
  | k + 1 => mu l k ^ 2 - 2

theorem dbl (a : ℤ → ℝ) (l : ℝ) (hrec : ∀ i, a (i + 1) + a (i - 1) = l * a i) :
    ∀ k i, a (i + 2 ^ k) + a (i - 2 ^ k) = mu l k * a i := by
  intro k
  induction k with
  | zero => intro i; simpa [mu] using hrec i
  | succ k ih =>
    intro i
    have h1 := ih (i + 2 ^ k)
    have h2 := ih (i - 2 ^ k)
    have h3 := ih i
    have e1 : i + 2 ^ k + 2 ^ k = i + 2 ^ (k + 1) := by ring
    have e2 : i - 2 ^ k - 2 ^ k = i - 2 ^ (k + 1) := by ring
    rw [e1, add_sub_cancel_right] at h1
    rw [e2, sub_add_cancel] at h2
    simp only [mu]
    linear_combination h1 + h2 + mu l k * h3

theorem lam_ge (a : ℤ → ℝ) (l : ℝ) (hrec : ∀ i, a (i + 1) + a (i - 1) = l * a i)
    (hpos : ∀ i, 0 < a i) : 2 ≤ l := by
  have hmu : ∀ k, 0 < mu l k := by
    intro k
    have := dbl a l hrec k 0
    have p1 := hpos (0 + 2 ^ k); have p2 := hpos (0 - 2 ^ k); have p3 := hpos 0
    by_contra hc
    push Not at hc
    nlinarith
  by_contra hl
  push Not at hl
  have key : ∀ k : ℕ, (2 : ℝ) ^ k * (2 - l) ≤ 2 - mu l k := by
    intro k
    induction k with
    | zero => simp [mu]
    | succ k ih =>
      simp only [mu, pow_succ]
      have := hmu k
      have : 0 < (2 : ℝ) ^ k * (2 - l) := by positivity
      nlinarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (2 - l)) (by norm_num : (1 : ℝ) < 2)
  have h1 := key k
  have h2 := hmu k
  rw [div_lt_iff₀ (by linarith)] at hk
  linarith

theorem Lpos (a : ℤ → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hrec : ∀ i, a (i + 1) + a (i - 1) = (r + r⁻¹) * a i) (hnn : ∀ i, 0 ≤ a i) :
    0 ≤ a 1 - r⁻¹ * a 0 := by
  have hr0 : 0 < r := by linarith
  have hs : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hs0 : 0 < r⁻¹ := inv_pos.2 hr0
  set P0 := a 1 - r⁻¹ * a 0 with hP0
  have hP : ∀ n : ℕ, a ((n : ℤ) + 1) - r⁻¹ * a n = r ^ n * P0 := by
    intro n
    induction n with
    | zero => simp [hP0]
    | succ n ih =>
      have := hrec ((n : ℤ) + 1)
      push_cast
      rw [add_sub_cancel_right] at this
      have e : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
      rw [pow_succ]
      linear_combination this + r * ih + a n * e
  by_contra hc
  push Not at hc
  have hdec : ∀ n : ℕ, a n ≤ a 0 + n * P0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hP n
      have h2 : r ^ n * P0 ≤ P0 := by
        have : 1 ≤ r ^ n := one_le_pow₀ hr
        nlinarith
      have h3 : r⁻¹ * a n ≤ a n := by
        have := hnn n
        nlinarith
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (a 0 / (-P0))
  have h1 := hdec n
  have h2 := hnn n
  rw [div_lt_iff₀ (by linarith)] at hn
  nlinarith

theorem uniq (x y : ℤ → ℝ) (l : ℝ) (hx : ∀ i, x (i + 1) + x (i - 1) = l * x i)
    (hy : ∀ i, y (i + 1) + y (i - 1) = l * y i) (h0 : x 0 = y 0) (h1 : x 1 = y 1) : ∀ i, x i = y i := by
  have up : ∀ n : ℕ, x n = y n ∧ x (n + 1) = y (n + 1) := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨by exact_mod_cast ih.2, ?_⟩
      have a1 := hx ((n : ℤ) + 1); have a2 := hy ((n : ℤ) + 1)
      rw [add_sub_cancel_right] at a1 a2
      push_cast
      rw [ih.1, ih.2] at a1
      linarith
  have down : ∀ n : ℕ, x (-n) = y (-n) ∧ x (-n + 1) = y (-n + 1) := by
    intro n
    induction n with
    | zero => simpa using ⟨h0, h1⟩
    | succ n ih =>
      have e : -((n + 1 : ℕ) : ℤ) + 1 = -n := by push_cast; ring
      rw [e]
      refine ⟨?_, ih.1⟩
      have a1 := hx (-(n : ℤ)); have a2 := hy (-(n : ℤ))
      have e2 : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e2] at a1 a2
      rw [ih.1, ih.2] at a1
      linarith
  intro i
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · exact (up n).1
  · exact (down n).1

theorem geo_rec (A B r : ℝ) (hr : r ≠ 0) (i : ℤ) :
    (A * r ^ (i + 1) + B * r ^ (-(i + 1))) + (A * r ^ (i - 1) + B * r ^ (-(i - 1))) =
      (r + r⁻¹) * (A * r ^ i + B * r ^ (-i)) := by
  rw [zpow_add₀ hr, zpow_sub₀ hr, zpow_neg, zpow_neg, zpow_neg, zpow_add₀ hr, zpow_sub₀ hr, zpow_one]
  field_simp
  ring


theorem hasSum_part (r A B : ℝ) (a : ℤ → ℝ) (ha : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) (z : ℝ)
    (h1 : |r * z| < 1) (h2 : |r⁻¹ * z| < 1) :
    HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  have := ((hasSum_geometric_of_abs_lt_one h1).mul_left A).add ((hasSum_geometric_of_abs_lt_one h2).mul_left B)
  have e : (fun n : ℕ => a (n : ℤ) * z ^ n) = fun n => A * (r * z) ^ n + B * (r⁻¹ * z) ^ n := by
    funext n
    rw [ha]
    simp only [zpow_neg, zpow_natCast, mul_pow, inv_pow]
    ring
  rw [e, div_eq_mul_inv, div_eq_mul_inv]
  exact this

theorem solve (a : ℤ → ℝ) (r : ℝ) (hr1 : 1 ≤ r)
    (hrec : ∀ i, a (i + 1) + a (i - 1) = (r + r⁻¹) * a i) (hnn : ∀ i, 0 ≤ a i) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i) := by
  have hr0 : r ≠ 0 := by positivity
  have hP := Lpos a r hr1 hrec hnn
  have hbrec : ∀ i, a (-(i + 1)) + a (-(i - 1)) = (r + r⁻¹) * a (-i) := by
    intro i
    have := hrec (-i)
    rw [show -(i + 1) = -i - 1 by ring, show -(i - 1) = -i + 1 by ring]
    linarith
  have hQ := Lpos (fun i => a (-i)) r hr1 hbrec (fun i => hnn _)
  simp only [neg_zero] at hQ
  have hm1 := hrec 0
  simp only [zero_add, zero_sub] at hm1
  rcases eq_or_lt_of_le hr1 with h1 | h1
  · subst h1
    simp only [inv_one, one_mul] at hP hQ hrec hm1
    refine ⟨a 0, 0, hnn 0, le_refl _, ?_⟩
    have g := geo_rec (a 0) 0 1 one_ne_zero
    simp only [inv_one] at g
    refine uniq a _ 2 (by intro i; rw [hrec]; norm_num) (by intro i; rw [g]; norm_num) (by simp) ?_
    simp
    linarith
  · have hs : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    have hd : 0 < r - r⁻¹ := by linarith
    refine ⟨(a 1 - r⁻¹ * a 0) / (r - r⁻¹), -(a 1 - r * a 0) / (r - r⁻¹),
      div_nonneg hP hd.le, div_nonneg (by linarith) hd.le, ?_⟩
    refine uniq a _ (r + r⁻¹) hrec (geo_rec _ _ r hr0) ?_ ?_
    · simp only [zpow_zero, neg_zero, mul_one]
      rw [← add_div, eq_div_iff hd.ne']
      ring
    · simp only [zpow_one, zpow_neg]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd.ne']
      ring

theorem c1_fwd (a : ℤ → ℝ) (h : TN (plus a)) :
    ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧ ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i) := by
  have hnn : ∀ i, 0 ≤ a i := fun i => by
    have := tn1 h i 0
    rw [plus0] at this
    linarith
  by_cases hz : ∀ i, a i = 0
  · exact ⟨1, 0, 0, le_refl _, le_refl _, le_refl _, fun i => by simp [hz i]⟩
  push Not at hz
  obtain ⟨i0, hi0⟩ := hz
  have h0 : 0 < a i0 := lt_of_le_of_ne (hnn i0) (Ne.symm hi0)
  obtain ⟨l, hrec⟩ : ∃ l, ∀ i, a (i + 1) + a (i - 1) = l * a i := ⟨_, rec_of a h i0 h0⟩
  have hpos := pos_all a l hrec hnn i0 h0
  have hl := lam_ge a l hrec hpos
  have hsq := Real.sq_sqrt (show 0 ≤ l ^ 2 - 4 by nlinarith)
  have hsq0 := Real.sqrt_nonneg (l ^ 2 - 4)
  obtain ⟨r, hr⟩ : ∃ r, r = (l + Real.sqrt (l ^ 2 - 4)) / 2 := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; linarith
  have hprod : r * (l - r) = 1 := by rw [hr]; nlinarith [hsq]
  have hrinv : r⁻¹ = l - r := (eq_inv_of_mul_eq_one_right hprod).symm
  have hl' : l = r + r⁻¹ := by rw [hrinv]; ring
  rw [hl'] at hrec
  obtain ⟨A, B, hA, hB, hab⟩ := solve a r hr1 hrec hnn
  exact ⟨r, A, B, hr1, hA, hB, hab⟩

theorem c1 (a : ℤ → ℝ) : TN (plus a) ↔ ∃ r A B : ℝ, 1≤r ∧ 0≤A ∧ 0≤B ∧
      (∀ i : ℤ, a i=A*r^i+B*r^(-i)) ∧
      ∀ z : ℝ, |r*z|<1 → |r⁻¹*z|<1 →
        HasSum (fun n : ℕ => a (n:ℤ)*z^n) (A/(1-r*z)+B/(1-r⁻¹*z)) := by
  constructor
  · intro h
    obtain ⟨r, A, B, hr, hA, hB, hab⟩ := c1_fwd a h
    exact ⟨r, A, B, hr, hA, hB, hab, fun z h1 h2 => hasSum_part r A B a hab z h1 h2⟩
  · rintro ⟨r, A, B, hr, hA, hB, hab, -⟩
    have hr0 : 0 < r := by linarith
    refine tn_rank1 _ (fun i => A * r ^ i + B * r ^ (-i)) (fun j => r ^ j + r ^ (-j)) ?_ ?_
    · intro i j
      simp only [plus, hab]
      rw [zpow_add₀ hr0.ne', zpow_sub₀ hr0.ne', neg_add, zpow_add₀ hr0.ne', neg_sub,
        zpow_sub₀ hr0.ne', zpow_neg, zpow_neg]
      field_simp
      ring
    · intro i j
      simp only [plus, hab]
      positivity


theorem per_all (a : ℤ → ℝ) (h : ∀ i, a (i + 2) = a i) : ∀ m i : ℤ, a (i + 2 * m) = a i := by
  intro m
  induction m using Int.induction_on with
  | zero => intro i; simp
  | succ n ih => intro i; rw [show i + 2 * (n + 1) = i + 2 * n + 2 by ring, h, ih]
  | pred n ih =>
    intro i
    rw [← h, show i + 2 * (-(n : ℤ) - 1) + 2 = i + 2 * -(n : ℤ) by ring, ih]

theorem c2 (a : ℤ → ℝ) : TN (minus a) ↔ (∀ i : ℤ, a (i+2)=a i) ∧
      ∀ z : ℝ, |z|<1 → HasSum (fun n : ℕ => a (n:ℤ)*z^n) ((a 0+a 1*z)/(1-z^2)) := by
  constructor
  · intro h
    have per : ∀ i : ℤ, a (i + 2) = a i := by
      intro i
      have h1 := tn1 h (i + 1) 1
      have h2 := tn1 h (i + 1) (-1)
      simp only [minus] at h1 h2
      rw [show i + 1 + 1 = i + 2 by ring, show i + 1 - 1 = i by ring] at h1
      rw [show i + 1 + -1 = i by ring, show i + 1 - -1 = i + 2 by ring] at h2
      linarith
    refine ⟨per, fun z hz => ?_⟩
    have hz2 : |z ^ 2| < 1 := by
      rw [abs_of_nonneg (sq_nonneg z)]
      have := abs_nonneg z
      nlinarith [sq_abs z]
    have he := (hasSum_geometric_of_abs_lt_one hz2).mul_left (a 0)
    have ho := (hasSum_geometric_of_abs_lt_one hz2).mul_left (a 1 * z)
    have hall := per_all a per
    have e1 : (fun k : ℕ => a ((2 * k : ℕ) : ℤ) * z ^ (2 * k)) = fun k => a 0 * (z ^ 2) ^ k := by
      funext k
      have := hall k 0
      push_cast
      rw [zero_add] at this
      rw [this, pow_mul]
    have e2 : (fun k : ℕ => a ((2 * k + 1 : ℕ) : ℤ) * z ^ (2 * k + 1)) =
        fun k => a 1 * z * (z ^ 2) ^ k := by
      funext k
      have := hall k 1
      push_cast
      rw [show (2 * (k : ℤ) + 1) = 1 + 2 * k by ring, this, pow_succ, pow_mul]
      ring
    have := HasSum.even_add_odd (f := fun n : ℕ => a (n : ℤ) * z ^ n)
      (show HasSum (fun k : ℕ => a ((2 * k : ℕ) : ℤ) * z ^ (2 * k)) _ by rw [e1]; exact he)
      (show HasSum (fun k : ℕ => a ((2 * k + 1 : ℕ) : ℤ) * z ^ (2 * k + 1)) _ by rw [e2]; exact ho)
    convert this using 1
    rw [div_eq_mul_inv]
    ring
  · rintro ⟨per, -⟩
    have hall := per_all a per
    refine tn_rank1 _ (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) ?_ ?_
    · intro i j
      simp only [minus, mul_zero]
      rw [show i + j = (i - j) + 2 * j by ring, hall, sub_self]
    · intro i j
      simp only [minus]
      rw [show i + j = (i - j) + 2 * j by ring, hall, sub_self]

theorem nosum (f : ℤ → ℝ) (x A : ℝ) (hx : 0 < x) (hA : 0 < A) (e1 e2 : ℕ → ℤ)
    (h1 : Function.Injective e1) (h2 : Function.Injective e2)
    (hf1 : ∀ n : ℕ, A * x ^ n ≤ f (e1 n)) (hf2 : ∀ n : ℕ, A * (x ^ n)⁻¹ ≤ f (e2 n)) :
    ¬ Summable f := by
  intro hs
  rcases le_or_gt 1 x with hx1 | hx1
  · have t := (hs.comp_injective h1).tendsto_atTop_zero
    obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds hA)).exists
    have := hf1 n
    have : 1 ≤ x ^ n := one_le_pow₀ hx1
    simp only [Function.comp] at hn
    nlinarith
  · have t := (hs.comp_injective h2).tendsto_atTop_zero
    obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds hA)).exists
    have := hf2 n
    have : 1 ≤ (x ^ n)⁻¹ := one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hx.le hx1.le)
    simp only [Function.comp] at hn
    nlinarith

theorem inj1 : Function.Injective (fun n : ℕ => (n : ℤ)) := by
  intro p q h; simp only [Nat.cast_inj] at h; exact h
theorem inj2 : Function.Injective (fun n : ℕ => -(n : ℤ)) := by
  intro p q h; simp only [neg_inj, Nat.cast_inj] at h; exact h

theorem geo_nosum (f : ℤ → ℝ) (x A : ℝ) (hx : 0 < x) (hA : 0 < A) (h : ∀ i : ℤ, A * x ^ i ≤ f i) :
    ¬ Summable f := by
  refine nosum f x A hx hA _ _ inj1 inj2 (fun n => ?_) (fun n => ?_)
  · have := h n; simpa using this
  · have := h (-(n : ℤ)); simpa using this

theorem logc (f : ℤ → ℝ) (hpos : ∀ i, 0 < f i) (lc : ∀ i, f i ^ 2 ≤ f (i - 1) * f (i + 1))
    (h01 : f 0 ≤ f 1) : ∀ n : ℕ, f 0 ≤ f n := by
  have mono : ∀ n : ℕ, f n ≤ f (n + 1) := by
    intro n
    induction n with
    | zero => simpa using h01
    | succ n ih =>
      have := lc ((n : ℤ) + 1)
      rw [add_sub_cancel_right] at this
      have p := hpos ((n : ℤ) + 1)
      push_cast
      nlinarith [hpos (n : ℤ), hpos ((n : ℤ) + 1 + 1)]
  intro n
  induction n with
  | zero => simp
  | succ n ih => have := mono n; push_cast; linarith

theorem hank_case (a : ℤ → ℝ) (h : TN (OMA.S_mo_396914.HankelPlain.hankel a)) (i0 : ℤ) (hi0 : a i0 ≠ 0)
    (z : ℝ) (hz : 0 < z) : ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  have hnn : ∀ i, 0 ≤ a i := fun i => by
    have := tn1 h i 0
    simpa [OMA.S_mo_396914.HankelPlain.hankel] using this
  have hlc : ∀ i, a i ^ 2 ≤ a (i - 1) * a (i + 1) := by
    intro i
    have := tn2 h (show i - 1 < i by omega) (show (0 : ℤ) < 1 by norm_num)
    simp only [OMA.S_mo_396914.HankelPlain.hankel] at this
    rw [show i - 1 + 1 = i by ring, add_zero, add_zero] at this
    nlinarith
  have spread : ∀ j, 0 < a j → 0 < a (j + 1) ∧ 0 < a (j - 1) := by
    intro j hj
    have := hlc j
    have p1 := hnn (j - 1); have p2 := hnn (j + 1)
    have : 0 < a (j - 1) * a (j + 1) := by nlinarith
    constructor
    · rcases eq_or_lt_of_le p2 with e | e
      · rw [← e] at this; simp at this
      · exact e
    · rcases eq_or_lt_of_le p1 with e | e
      · rw [← e] at this; simp at this
      · exact e
  have h0 : 0 < a i0 := lt_of_le_of_ne (hnn i0) (Ne.symm hi0)
  have hpos : ∀ i, 0 < a i := by
    have : ∀ m : ℤ, 0 < a (i0 + m) := by
      intro m
      induction m using Int.induction_on with
      | zero => simpa using h0
      | succ n ih => rw [← add_assoc]; exact (spread _ ih).1
      | pred n ih => rw [← add_sub_assoc]; exact (spread _ ih).2
    intro i
    have := this (i - i0)
    rwa [add_sub_cancel] at this
  set f : ℤ → ℝ := fun i => |a i| * z ^ i with hf
  have fpos : ∀ i, 0 < f i := fun i => by
    simp only [hf, abs_of_pos (hpos i)]; exact mul_pos (hpos i) (zpow_pos hz i)
  have flc : ∀ i, f i ^ 2 ≤ f (i - 1) * f (i + 1) := by
    intro i
    simp only [hf, abs_of_pos (hpos _)]
    have e : z ^ (i - 1) * z ^ (i + 1) = (z ^ i) ^ 2 := by
      rw [zpow_sub₀ hz.ne', zpow_add₀ hz.ne', zpow_one]
      field_simp
    have := hlc i
    have hzi : 0 < (z ^ i) ^ 2 := by positivity
    calc (a i * z ^ i) ^ 2 = a i ^ 2 * (z ^ i) ^ 2 := by ring
      _ ≤ (a (i - 1) * a (i + 1)) * (z ^ i) ^ 2 := by nlinarith
      _ = a (i - 1) * z ^ (i - 1) * (a (i + 1) * z ^ (i + 1)) := by rw [← e]; ring
  rcases le_or_gt (f 0) (f 1) with h01 | h01
  · have := logc f fpos flc h01
    exact nosum f 1 (f 0) one_pos (fpos 0) _ _ inj1 inj1 (fun n => by simpa using this n)
      (fun n => by simpa using this n)
  · have h0m : f 0 ≤ f (-1) := by
      by_contra hc
      push Not at hc
      have := flc 0
      simp only [zero_sub, zero_add] at this
      nlinarith [fpos 0, fpos 1, fpos (-1)]
    have := logc (fun i => f (-i)) (fun i => fpos _)
      (fun i => by
        have := flc (-i)
        rw [show -(i - 1) = -i + 1 by ring, show -(i + 1) = -i - 1 by ring]
        linarith)
      (by simpa using h0m)
    exact nosum f 1 (f 0) one_pos (fpos 0) _ _ inj2 inj2 (fun n => by simpa using this n)
      (fun n => by simpa using this n)

theorem c3 (a : ℤ → ℝ) (hne : ∃ i, a i ≠ 0)
    (h : TN (OMA.S_mo_396914.HankelPlain.hankel a) ∨ TN (plus a) ∨ TN (minus a)) :
    ∀ z : ℝ, 0 < z → ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  intro z hz
  obtain ⟨i0, hi0⟩ := hne
  rcases h with h | h | h
  · exact hank_case a h i0 hi0 z hz
  · obtain ⟨r, A, B, hr, hA, hB, hab⟩ := c1_fwd a h
    have hr0 : 0 < r := by linarith
    have hAB : 0 < A ∨ 0 < B := by
      by_contra hc
      push Not at hc
      apply hi0
      rw [hab, le_antisymm hc.1 hA, le_antisymm hc.2 hB]
      simp
    rcases hAB with hA' | hB'
    · refine geo_nosum _ (r * z) A (by positivity) hA' (fun i => ?_)
      rw [hab, mul_zpow]
      have : 0 ≤ B * r ^ (-i) := by positivity
      have : 0 ≤ z ^ i := by positivity
      have := le_abs_self (A * r ^ i + B * r ^ (-i))
      nlinarith
    · refine geo_nosum _ (r⁻¹ * z) B (by positivity) hB' (fun i => ?_)
      rw [hab, mul_zpow, inv_zpow', ]
      have : 0 ≤ A * r ^ i := by positivity
      have : 0 ≤ z ^ i := by positivity
      have := le_abs_self (A * r ^ i + B * r ^ (-i))
      nlinarith
  · obtain ⟨per, -⟩ := (c2 a).1 h
    have hall := per_all a per
    have hp : 0 < |a i0| * z ^ i0 := mul_pos (abs_pos.2 hi0) (zpow_pos hz _)
    refine nosum _ (z ^ 2) (|a i0| * z ^ i0) (by positivity) hp (fun n => i0 + 2 * n)
      (fun n => i0 - 2 * n) (fun p q e => by simpa using e) (fun p q e => by simpa using e)
      (fun n => ?_) (fun n => ?_)
    · show _ ≤ |a (i0 + 2 * n)| * z ^ (i0 + 2 * n)
      rw [hall, zpow_add₀ hz.ne', zpow_mul, zpow_natCast]
      norm_num
      ring_nf
      rfl
    · show _ ≤ |a (i0 - 2 * n)| * z ^ (i0 - 2 * n)
      rw [show i0 - 2 * (n : ℤ) = i0 + 2 * (-(n : ℤ)) by ring, hall, zpow_add₀ hz.ne', zpow_mul,
        zpow_neg, zpow_natCast]
      norm_num
      ring_nf
      rfl


theorem mono_lem (A B r : ℝ) (hr : 1 < r) (hB : 0 ≤ B) (hAB : B ≤ A) :
    Monotone (fun i : ℕ => A * r ^ i + B * (r ^ i)⁻¹) := by
  refine monotone_nat_of_le_succ (fun n => ?_)
  have hx : 1 ≤ r ^ n := one_le_pow₀ hr.le
  have hx0 : 0 < r ^ n := by positivity
  simp only [pow_succ, mul_inv]
  set x := r ^ n
  have hp : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
  have hq : r * r⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hp1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have hq1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr.le
  have hp0 : 0 < x⁻¹ := inv_pos.2 hx0
  have hq0 : 0 < r⁻¹ := inv_pos.2 (by linarith)
  have hA : 0 ≤ A := le_trans hB hAB
  have a1 : B * x⁻¹ ≤ B := mul_le_of_le_one_right hB hp1
  have a2 : A ≤ A * x := le_mul_of_one_le_right hA hx
  have a3 : A * x ≤ A * x * r := le_mul_of_one_le_right (by positivity) hr.le
  have k1 : B * x⁻¹ ≤ A * x * r := by linarith
  have k2 : 0 ≤ 1 - r⁻¹ := by linarith
  have k3 : B * x⁻¹ * (1 - r⁻¹) ≤ A * x * r * (1 - r⁻¹) := mul_le_mul_of_nonneg_right k1 k2
  have e : A * x * r * r⁻¹ = A * x := by rw [mul_assoc, hq, mul_one]
  linear_combination k3 - e

theorem c4 (c A B r : ℝ) (a : ℤ → ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) (hr : 1 < r)
    (ha : ∀ i : ℤ, a i = c + A * r ^ i + B * r ^ (-i)) :
    ((TN (posKernel a) ∧ TN (negKernel a)) ↔ B ≤ A) := by
  have hr0 : r ≠ 0 := by positivity
  constructor
  · rintro ⟨-, h⟩
    have := tn1 h 0 1
    simp only [negKernel, minus, ha] at this
    norm_num at this
    have hs : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
    nlinarith
  · intro hAB
    have hA : 0 ≤ A := le_trans hB hAB
    have mu := mono_lem A B r hr hB hAB
    have mv := mono_lem 1 1 r hr zero_le_one le_rfl
    have hu : ∀ i : ℕ, 0 ≤ A * r ^ i + B * (r ^ i)⁻¹ := fun i => by positivity
    have hv : ∀ j : ℕ, 0 ≤ 1 * r ^ j + 1 * (r ^ j)⁻¹ := fun j => by positivity
    have hpk : ∀ i j : ℕ, posKernel a i j =
        2 * c + (A * r ^ i + B * (r ^ i)⁻¹) * (1 * r ^ j + 1 * (r ^ j)⁻¹) := by
      intro i j
      simp only [posKernel, plus, ha]
      simp only [zpow_add₀ hr0, zpow_sub₀ hr0, zpow_neg, zpow_natCast, neg_add, neg_sub]
      field_simp
      ring
    have hnk : ∀ i j : ℕ, negKernel a i j =
        (A * r ^ i - B * (r ^ i)⁻¹) * (r ^ j - (r ^ j)⁻¹) := by
      intro i j
      simp only [negKernel, minus, ha]
      simp only [zpow_add₀ hr0, zpow_sub₀ hr0, zpow_neg, zpow_natCast, neg_add, neg_sub]
      field_simp
      ring
    have hu' : ∀ i : ℕ, 0 ≤ A * r ^ i - B * (r ^ i)⁻¹ := by
      intro i
      have hx : 1 ≤ r ^ i := one_le_pow₀ hr.le
      have hp1 : (r ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
      nlinarith
    have hv' : ∀ j : ℕ, 0 ≤ r ^ j - (r ^ j)⁻¹ := by
      intro j
      have hx : 1 ≤ r ^ j := one_le_pow₀ hr.le
      have hp1 : (r ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
      linarith
    constructor
    · refine tn_rank2 _ (2 * c) _ _ hpk (fun i j => ?_) (by linarith) mu mv
      rw [hpk]
      exact add_nonneg (by linarith) (mul_nonneg (hu i) (hv j))
    · refine tn_rank1 _ _ _ hnk (fun i j => ?_)
      rw [hnk]
      exact mul_nonneg (hu' i) (hv' j)

theorem c5 : TN (posKernel exampleSeq) ∧ TN (negKernel exampleSeq) ∧
      ¬TN (plus exampleSeq) ∧ ¬TN (minus exampleSeq) := by
  have := (c4 1 1 0 2 exampleSeq zero_le_one le_rfl one_lt_two (fun i => by
    simp [exampleSeq])).2 zero_le_one
  refine ⟨this.1, this.2, fun h => ?_, fun h => ?_⟩
  · have := tn2 h (show (0 : ℤ) < 1 by norm_num) (show (-1 : ℤ) < 0 by norm_num)
    simp only [plus, exampleSeq] at this
    norm_num at this
  · have := tn1 h 0 (-1)
    simp only [minus, exampleSeq] at this
    norm_num at this

end OMA.W290.H

theorem OMA.solution : type_of% @OMA.S_mo_396914.main :=
  ⟨OMA.W290.H.c1, OMA.W290.H.c2, OMA.W290.H.c3, OMA.W290.H.c4, OMA.W290.H.c5⟩

