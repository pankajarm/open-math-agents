import OMAStatements.S_oeis_a151341_c2
import Mathlib

namespace OMA.P_oeis_a151341_c2

open OMA.S_oeis_a151341_c2 PowerSeries

/-- Walks from the point `p` that stay in N^2 and end at (0,0). -/
def Good (p : ℤ × ℤ) (w : List (ℤ × ℤ)) : Prop :=
  (∀ k ≤ w.length, 0 ≤ (p + (w.take k).sum).1 ∧ 0 ≤ (p + (w.take k).sum).2) ∧ p + w.sum = 0

lemma good_nil (p : ℤ × ℤ) : Good p [] ↔ p = 0 := by
  constructor
  · rintro ⟨-, h⟩
    simpa using h
  · rintro rfl
    simp [Good]

lemma good_cons (p s : ℤ × ℤ) (w : List (ℤ × ℤ)) :
    Good p (s :: w) ↔ (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ Good (p + s) w := by
  simp only [Good, List.length_cons, List.sum_cons]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1 0 (by omega), fun k hk => ?_, by rw [add_assoc]; exact h2⟩
    have := h1 (k + 1) (by omega)
    simpa [List.take_succ_cons, add_assoc] using this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun k hk => ?_, by rw [← add_assoc]; exact h2⟩
    rcases k with _ | k
    · simpa using h0
    · simpa [List.take_succ_cons, add_assoc] using h1 k (by omega)

lemma good_pos {p : ℤ × ℤ} {w : List (ℤ × ℤ)} (h : Good p w) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have := h.1 0 (by omega)
  simpa using this

/-- All step lists of length `m`. -/
def ws : ℕ → List (List (ℤ × ℤ))
  | 0 => [[]]
  | (m + 1) => (ws m).map (List.cons (1, 0)) ++ (ws m).map (List.cons (-1, -1)) ++
      (ws m).map (List.cons (-1, 0)) ++ (ws m).map (List.cons (-1, 1))

lemma mem_ws : ∀ (m : ℕ) (w : List (ℤ × ℤ)),
    w ∈ ws m ↔ w.length = m ∧ ∀ s ∈ w, s ∈ steps
  | 0, w => by cases w <;> simp [ws]
  | (m + 1), [] => by simp [ws]
  | (m + 1), (s :: q) => by
    have ih := mem_ws m q
    simp only [ws, List.mem_append, List.mem_map, List.cons.injEq, List.length_cons,
      List.mem_cons, forall_eq_or_imp, steps, List.not_mem_nil, or_false]
    constructor
    · rintro (((⟨r, hr, rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩) | ⟨r, hr, rfl, rfl⟩) | ⟨r, hr, rfl, rfl⟩) <;>
        exact ⟨by rw [(ih.1 hr).1], by simp, by simpa [steps] using (ih.1 hr).2⟩
    · rintro ⟨hl, hs, hq⟩
      have hq' : q ∈ ws m := ih.2 ⟨by omega, by simpa [steps] using hq⟩
      rcases hs with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl (Or.inl ⟨q, hq', rfl, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨q, hq', rfl, rfl⟩))
      · exact Or.inl (Or.inr ⟨q, hq', rfl, rfl⟩)
      · exact Or.inr ⟨q, hq', rfl, rfl⟩

theorem nodup_ws : ∀ m, (ws m).Nodup
  | 0 => by simp [ws]
  | (m + 1) => by
    have h0 := nodup_ws m
    simp only [ws]
    simp [List.nodup_append, List.Nodup.map List.cons_injective h0]
    all_goals aesop

open Classical in
/-- The number of step lists of length `m` that are good from `p`. -/
noncomputable def g (m : ℕ) (p : ℤ × ℤ) : ℕ := (ws m).countP (fun w => decide (Good p w))

lemma g_zero (p : ℤ × ℤ) : g 0 p = if p = 0 then 1 else 0 := by
  classical
  by_cases hp : p = 0 <;> simp [g, ws, good_nil, hp]

lemma g_succ (m : ℕ) (p : ℤ × ℤ) :
    g (m + 1) p = if 0 ≤ p.1 ∧ 0 ≤ p.2 then
      g m (p + (1, 0)) + g m (p + (-1, -1)) + g m (p + (-1, 0)) + g m (p + (-1, 1)) else 0 := by
  classical
  have e : ∀ s : ℤ × ℤ, List.countP (fun w => decide (Good p (s :: w))) (ws m) =
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then g m (p + s) else 0 := by
    intro s
    split_ifs with hp
    · simp only [g, good_cons, hp, true_and]
    · simp [good_cons, hp]
  simp only [g, ws, List.countP_append, List.countP_map, Function.comp_def]
  rw [e, e, e, e]
  split_ifs <;> simp [g]

lemma g_neg (m : ℕ) (p : ℤ × ℤ) (hp : ¬ (0 ≤ p.1 ∧ 0 ≤ p.2)) : g m p = 0 := by
  rcases m with _ | m
  · rw [g_zero, if_neg]
    rintro rfl
    exact hp ⟨le_rfl, le_rfl⟩
  · rw [g_succ, if_neg hp]

/-- Ballot numbers: paths of `m` steps up or down from height `x` to 0, never below 0. -/
def B : ℕ → ℕ → ℕ
  | 0, x => if x = 0 then 1 else 0
  | (m + 1), x => B m (x + 1) + (if x = 0 then 0 else B m (x - 1))

/-- Motzkin paths of `k` steps from height `y` to 0, never below 0. -/
def Mz : ℕ → ℕ → ℕ
  | 0, y => if y = 0 then 1 else 0
  | (k + 1), y => Mz k (y + 1) + Mz k y + (if y = 0 then 0 else Mz k (y - 1))

/-- The walks split into their horizontal Dyck part and the Motzkin part of the westward steps. -/
theorem g_eq : ∀ (m x y : ℕ), g m ((x : ℤ), (y : ℤ)) = B m x * Mz ((m + x) / 2) y
  | 0, x, y => by
    rw [g_zero]
    rcases x with _ | x <;> rcases y with _ | y <;> simp [B, Mz, Prod.ext_iff] <;> omega
  | (m + 1), x, y => by
    rw [g_succ, if_pos ⟨by positivity, by positivity⟩]
    have e1 : ((x : ℤ), (y : ℤ)) + (1, 0) = (((x + 1 : ℕ) : ℤ), (y : ℤ)) := by
      ext <;> simp
    rw [e1, g_eq m (x + 1) y]
    rcases x with _ | x
    · rw [g_neg m _ (by simp), g_neg m _ (by simp), g_neg m _ (by simp)]
      simp only [B, if_true, add_zero]
    · have e2 : ∀ d : ℤ, (((x + 1 : ℕ) : ℤ), (y : ℤ)) + (-1, d) = ((x : ℤ), (y : ℤ) + d) := by
        intro d
        ext <;> simp
      have e1' : ((((x + 1 : ℕ) : ℕ) : ℤ), (y : ℤ)) = (((x + 1 : ℕ) : ℤ), (y : ℤ)) := rfl
      rw [e2, e2, e2]
      have k1 : (m + (x + 1 + 1)) / 2 = (m + 1 + (x + 1)) / 2 := by omega
      have k2 : (m + 1 + (x + 1)) / 2 = (m + x) / 2 + 1 := by omega
      have hy1 : ((x : ℤ), (y : ℤ) + 1) = ((x : ℤ), ((y + 1 : ℕ) : ℤ)) := by ext <;> simp
      have hy0 : ((x : ℤ), (y : ℤ) + 0) = ((x : ℤ), (y : ℤ)) := by simp
      rw [hy1, hy0, g_eq m x (y + 1), g_eq m x y, k1]
      rcases y with _ | y
      · rw [g_neg m _ (by simp)]
        simp only [B, Mz, k2, if_true, add_zero, Nat.add_sub_cancel,
          show x + 1 ≠ 0 by omega, if_false]
        ring
      · have hy2 : ((x : ℤ), ((y + 1 : ℕ) : ℤ) + -1) = ((x : ℤ), (y : ℤ)) := by ext <;> simp
        rw [hy2, g_eq m x y]
        simp only [B, Mz, k2, Nat.add_sub_cancel, show x + 1 ≠ 0 by omega,
          show y + 1 ≠ 0 by omega, if_false]
        ring

noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def δ (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

/-! The ballot part. -/

noncomputable def ΦB (x : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (B m x : ℚ)

lemma ΦB_rec (x : ℕ) : ΦB x = δ x + X * (ΦB (x + 1) + c2 x * ΦB (x - 1)) := by
  ext n
  rcases n with _ | m
  · by_cases hx : x = 0 <;> simp [ΦB, δ, B, hx]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 1) (δ x) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [ΦB, coeff_mk]
    by_cases hx : x = 0 <;> simp [c2, B, hx]

lemma uniqB (D : ℕ → ℚ⟦X⟧) (hD : ∀ h, D h = X * (D (h + 1) + c2 h * D (h - 1))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (ih (h + 1)) (Dvd.dvd.mul_left (ih (h - 1)) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

noncomputable def Cq : ℚ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

lemma hCq : Cq = 1 + X * Cq ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_X, map_one] at h
  rw [Cq]
  linear_combination -h

noncomputable def AC : ℚ⟦X⟧ := expand 2 two_ne_zero Cq

lemma hAC : AC = 1 + X ^ 2 * AC ^ 2 := by
  have h := congrArg (expand 2 two_ne_zero (R := ℚ)) hCq
  simp only [map_add, map_mul, map_pow, expand_X, map_one] at h
  exact h

noncomputable def ΨB (x : ℕ) : ℚ⟦X⟧ := AC * (X * AC) ^ x

lemma ΨB_rec (x : ℕ) : ΨB x = δ x + X * (ΨB (x + 1) + c2 x * ΨB (x - 1)) := by
  rcases x with _ | k
  · simp only [ΨB, δ, c2, if_true, zero_mul, add_zero, pow_zero, mul_one]
    linear_combination hAC
  · simp only [ΨB, δ, c2, show ¬ (k + 1 = 0) by omega, if_false, one_mul,
      show k + 1 - 1 = k by omega, zero_add]
    linear_combination (X * AC * (X * AC) ^ k) * hAC

lemma ΦB_eq (x : ℕ) : ΦB x = ΨB x := by
  have := uniqB (fun h => ΦB h - ΨB h) (fun h => by
    have e1 := ΦB_rec h
    have e2 := ΨB_rec h
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this x)

lemma B_catalan (n : ℕ) : B (2 * n) 0 = catalan n := by
  have h := congrArg (coeff (2 * n)) (ΦB_eq 0)
  simp only [ΨB, pow_zero, mul_one, ΦB, coeff_mk, AC, coeff_expand_mul, Cq, coeff_map,
    catalanSeries_coeff] at h
  exact_mod_cast (by simpa using h : ((B (2 * n) 0 : ℕ) : ℚ) = (catalan n : ℚ))

/-! The Motzkin part. -/

noncomputable def ΦM (y : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun k => (Mz k y : ℚ)

lemma ΦM_rec (y : ℕ) : ΦM y = δ y + X * (ΦM (y + 1) + ΦM y + c2 y * ΦM (y - 1)) := by
  ext n
  rcases n with _ | m
  · by_cases hy : y = 0 <;> simp [ΦM, δ, Mz, hy]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 1) (δ y) = 0 := by
      unfold δ
      split_ifs <;> simp
    rw [hδ]
    simp only [ΦM, coeff_mk]
    by_cases hy : y = 0 <;> simp [c2, Mz, hy]

lemma uniqM (D : ℕ → ℚ⟦X⟧) (hD : ∀ h, D h = X * (D (h + 1) + D h + c2 h * D (h - 1))) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_add (dvd_add (ih (h + 1)) (ih h)) (Dvd.dvd.mul_left (ih (h - 1)) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

/-- Motzkin numbers by their convolution recurrence. -/
def mc : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => mc (n + 1) + ∑ k : Fin (n + 1), mc k * mc (n - k)

noncomputable def AM : ℚ⟦X⟧ := PowerSeries.mk fun n => (mc n : ℚ)

lemma hAM : 1 + X * (AM + X * (AM * AM)) = AM := by
  ext (_|_|n) <;> simp [AM, mc]
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]

noncomputable def ΨM (y : ℕ) : ℚ⟦X⟧ := AM * (X * AM) ^ y

lemma ΨM_rec (y : ℕ) : ΨM y = δ y + X * (ΨM (y + 1) + ΨM y + c2 y * ΨM (y - 1)) := by
  rcases y with _ | k
  · simp only [ΨM, δ, c2, if_true, zero_mul, add_zero, pow_zero, mul_one]
    linear_combination -hAM
  · simp only [ΨM, δ, c2, show ¬ (k + 1 = 0) by omega, if_false, one_mul,
      show k + 1 - 1 = k by omega, zero_add]
    linear_combination (-(X * AM * (X * AM) ^ k)) * hAM

lemma ΦM_eq (y : ℕ) : ΦM y = ΨM y := by
  have := uniqM (fun h => ΦM h - ΨM h) (fun h => by
    have e1 := ΦM_rec h
    have e2 := ΨM_rec h
    linear_combination e1 - e2)
  exact sub_eq_zero.1 (this y)

lemma Mz_mc (n : ℕ) : Mz n 0 = mc n := by
  have h := congrArg (coeff n) (ΦM_eq 0)
  simp only [ΨM, pow_zero, mul_one, ΦM, AM, coeff_mk] at h
  exact_mod_cast h

/-- The P-recurrence of the Motzkin numbers, from the quadratic equation of their series
(the argument of the proof of oeis-a132900 on upstream main). -/
theorem mc_rec (m : ℕ) :
    ((m : ℚ) + 5) * mc (m + 3) = (2 * (m : ℚ) + 7) * mc (m + 2) + 3 * ((m : ℚ) + 2) * mc (m + 1) := by
  set A := mk fun n => (mc n : ℤ)
  have e : 1 + X * (A + X * (A * A)) = A := by
    ext (_|_|n) <;> simp [A, mc]
    simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  have e1 := congrArg (d⁄dX ℤ) e
  simp at e1
  set B := d⁄dX ℤ A
  have h : X * (X * B + 2 • A) = 2 • (X * (X * (X * B) + 1)) + 3 • (X * (X * (X * (X * B + A) + A))) := by
    linear_combination X ^ 2 * (2 * X ^ 2 * A + X - 1) * e1 - 2 * X * (2 * X ^ 3 * B + 2 * X ^ 2 * A + 1) * e
  apply_fun coeff (m + 4) at h
  simp [-nsmul_eq_mul, A, B, coeff_derivative] at h
  have h' : ((m : ℤ) + 5) * mc (m + 3) = (2 * (m : ℤ) + 7) * mc (m + 2) + 3 * ((m : ℤ) + 2) * mc (m + 1) := by
    linear_combination h
  exact_mod_cast h'

lemma mc_motzkin : ∀ n : ℕ, (mc n : ℚ) = motzkin n
  | 0 => by simp [mc, motzkin]
  | 1 => by simp [mc, motzkin]
  | 2 => by norm_num [mc, motzkin, Fin.sum_univ_succ]
  | (k + 3) => by
    have h1 := mc_motzkin (k + 2)
    have h2 := mc_motzkin (k + 1)
    have r := mc_rec k
    rw [motzkin, ← h1, ← h2]
    have hk : ((k + 1 : ℕ) : ℚ) + 4 ≠ 0 := by positivity
    field_simp
    push_cast at r ⊢
    linear_combination r

lemma walks_eq_g (n : ℕ) : walks n = g (2 * n) 0 := by
  classical
  have hs : {w : List (ℤ × ℤ) | w.length = 2 * n ∧ (∀ s ∈ w, s ∈ steps) ∧ InQuadrant w ∧
      w.sum = 0} = ↑(((ws (2 * n)).filter (fun w => decide (Good 0 w))).toFinset) := by
    ext w
    simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_filter, mem_ws,
      decide_eq_true_eq, Good, InQuadrant, zero_add]
    tauto
  rw [walks, hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((nodup_ws _).filter _), g,
    List.countP_eq_length_filter]

lemma walks_eq (n : ℕ) : (walks n : ℚ) = a n := by
  rw [walks_eq_g, show ((0 : ℤ × ℤ)) = (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) from Prod.ext (by simp) (by simp), g_eq,
    show (2 * n + 0) / 2 = n by omega, B_catalan, Mz_mc, a]
  push_cast
  rw [mc_motzkin]

end OMA.P_oeis_a151341_c2

namespace OMA.P_oeis_a151341_c2

open OMA.S_oeis_a151341_c2

/-- The former edition's conjunct (the proof of oeis-a151341 on upstream main, copied). -/
theorem parent_rec : ∀ n : ℕ, 2 ≤ n →
    (n : ℚ)*((n : ℚ)+2)*((n : ℚ)+1)*a n
      - 2*(n : ℚ)*(2*(n : ℚ)-1)*(2*(n : ℚ)+1)*a (n-1)
      - 12*((n : ℚ)-1)*(2*(n : ℚ)-1)*(2*(n : ℚ)-3)*a (n-2) = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have r (j : ℕ) : ((j:ℚ)+2) * catalan (j+1) = 2*(2*j+1) * catalan j := by
    have h := j.succ_mul_centralBinom_succ
    simp [← succ_mul_catalan_eq_centralBinom] at h
    qify at h
    nlinarith
  have m : ((k:ℚ)+4) * motzkin (k+2) = (2*k+5) * motzkin (k+1) + 3*(k+1) * motzkin k := by
    rw [motzkin]
    field_simp
  have r1 := r (k+1)
  simp [a, add_assoc] at r1 ⊢
  linear_combination (k+2)*(k+4)*motzkin (k+2)*r1 + 2*(k+2)*(2*k+3)*catalan (k+1)*m
    + 6*(k+1)*(2*k+3)*motzkin k*r k

end OMA.P_oeis_a151341_c2

open OMA.P_oeis_a151341_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a151341_c2.main := by
  refine ⟨parent_rec, walks_eq, fun n hn => ?_⟩
  simp only [walks_eq]
  exact parent_rec n hn
