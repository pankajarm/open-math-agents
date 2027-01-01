import OMAStatements.S_oeis_a034950_c2
import Mathlib

namespace EtaTheta
open OMA.S_oeis_a034950_c2 Polynomial

/-! vanishing -/

def Supp (S : ℕ → Prop) (p : ℤ[X]) : Prop := ∀ k, p.coeff k ≠ 0 → S k

lemma supp_mul {S T U : ℕ → Prop} {p q : ℤ[X]} (hp : Supp S p) (hq : Supp T q)
    (h : ∀ i j, S i → T j → U (i + j)) : Supp U (p * q) := by
  intro k hk
  rw [coeff_mul] at hk
  obtain ⟨x, hx, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hx2 : x.1 + x.2 = k := by simpa using hx
  rw [← hx2]
  exact h _ _ (hp _ (left_ne_zero_of_mul h1)) (hq _ (right_ne_zero_of_mul h1))

lemma supp_fac (d : ℕ) (hd : d % 8 = 0) : Supp (fun k => k % 8 = 0) (1 - X ^ d) := by
  intro k hk
  by_contra h
  apply hk
  have h1 : k ≠ 0 := by rintro rfl; simp at h
  have h2 : k ≠ d := by rintro rfl; exact h hd
  simp [coeff_one, coeff_X_pow, h1, h2]

lemma supp_prod (N : ℕ) : Supp (fun k => k % 8 = 0)
    (∏ m ∈ Finset.Icc 1 N, ((1 - X ^ (8 * m)) * (1 - X ^ (16 * m)) : ℤ[X])) := by
  induction N with
  | zero =>
    intro k hk
    by_contra h
    apply hk
    have h1 : k ≠ 0 := by rintro rfl; simp at h
    simp [coeff_one, h1]
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    exact supp_mul ih (supp_mul (supp_fac _ (by omega)) (supp_fac _ (by omega))
      (U := fun k => k % 8 = 0) (by intro i j; omega)) (by intro i j; omega)

lemma coeff_theta (N k : ℕ) : (1 + 2 * ∑ m ∈ Finset.Icc 1 N, X ^ (2 * m ^ 2) : ℤ[X]).coeff k =
    (if k = 0 then 1 else 0) + 2 * ∑ m ∈ Finset.Icc 1 N, if k = 2 * m ^ 2 then 1 else 0 := by
  have : (2 : ℤ[X]) = C 2 := rfl
  rw [this, coeff_add, coeff_C_mul, finsetSum_coeff]
  simp [coeff_one, coeff_X_pow]

lemma supp_theta (N : ℕ) : Supp (fun k => k % 8 = 0 ∨ k % 8 = 2)
    (1 + 2 * ∑ m ∈ Finset.Icc 1 N, X ^ (2 * m ^ 2) : ℤ[X]) := by
  intro k hk
  by_contra h
  apply hk
  rw [coeff_theta]
  have h1 : k ≠ 0 := by rintro rfl; simp at h
  rw [if_neg h1, Finset.sum_eq_zero]
  · simp
  · intro m _
    rw [if_neg]
    rintro rfl
    apply h
    have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    obtain ⟨t, r, rfl, hr⟩ : ∃ t r, m = 4 * t + r ∧ r < 4 := ⟨m / 4, m % 4, by omega, by omega⟩
    have e : 2 * (4 * t + r) ^ 2 = 8 * (4 * t ^ 2 + 2 * t * r) + 2 * r ^ 2 := by ring
    rw [e]
    interval_cases r <;> omega

lemma supp_trunc (N : ℕ) : Supp (fun k => k % 8 = 1 ∨ k % 8 = 3) (trunc N) := by
  have hX : Supp (fun k => k = 1) (X : ℤ[X]) := by
    intro k hk; by_contra h; apply hk; rw [coeff_X, if_neg (Ne.symm h)]
  exact supp_mul (supp_mul hX (supp_prod N) (U := fun k => k % 8 = 1) (by intro i j; omega))
    (supp_theta N) (by intro i j; omega)

lemma van (n : ℕ) : a (4 * n + 2) = 0 ∧ a (4 * n + 3) = 0 := by
  constructor <;>
  · by_contra h
    have := supp_trunc _ _ h
    omega

/-! independence of the cut -/

lemma dvd_step (N : ℕ) : (X ^ (N + 1) : ℤ[X]) ∣ trunc (N + 1) - trunc N := by
  unfold trunc
  rw [Finset.prod_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  generalize (∏ m ∈ Finset.Icc 1 N, ((1 - X ^ (8 * m)) * (1 - X ^ (16 * m)) : ℤ[X])) = P
  generalize (∑ m ∈ Finset.Icc 1 N, X ^ (2 * m ^ 2) : ℤ[X]) = S
  obtain ⟨u, hu⟩ : (X ^ (N + 1) : ℤ[X]) ∣ X ^ (8 * (N + 1)) := pow_dvd_pow _ (by omega)
  obtain ⟨v, hv⟩ : (X ^ (N + 1) : ℤ[X]) ∣ X ^ (16 * (N + 1)) := pow_dvd_pow _ (by omega)
  obtain ⟨w, hw⟩ : (X ^ (N + 1) : ℤ[X]) ∣ X ^ (2 * (N + 1) ^ 2) := pow_dvd_pow _ (by nlinarith)
  rw [hu, hv, hw]
  generalize (X ^ (N + 1) : ℤ[X]) = Y
  refine ⟨X * P * (-u - v + Y * u * v) * (1 + 2 * (S + Y * w)) + X * P * 2 * w, ?_⟩
  ring

lemma stable (k M : ℕ) : (trunc (k + M)).coeff k = (trunc k).coeff k := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [← ih, ← sub_eq_zero, ← coeff_sub]
    obtain ⟨c, hc⟩ := dvd_step (k + M)
    rw [← add_assoc, hc, coeff_X_pow_mul', if_neg (by omega)]

/-! values -/

def F (N : ℕ) : ℕ → ℕ → ℤ
  | 0, k => if 1 ≤ k then (if k - 1 = 0 then 1 else 0) + 2 * ∑ m ∈ Finset.Icc 1 N, (if k - 1 = 2 * m ^ 2 then 1 else 0) else 0
  | M + 1, k =>
    (F N M k - if 8 * (M + 1) ≤ k then F N M (k - 8 * (M + 1)) else 0) -
    if 16 * (M + 1) ≤ k then
      (F N M (k - 16 * (M + 1)) - if 8 * (M + 1) ≤ k - 16 * (M + 1) then F N M (k - 16 * (M + 1) - 8 * (M + 1)) else 0)
    else 0

lemma coeff_fac (p : ℤ[X]) (d k : ℕ) : (p * (1 - X ^ d)).coeff k = p.coeff k - if d ≤ k then p.coeff (k - d) else 0 := by
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow']

lemma F_eq (N M : ℕ) : ∀ k, F N M k = (X * (1 + 2 * ∑ m ∈ Finset.Icc 1 N, X ^ (2 * m ^ 2)) *
    ∏ m ∈ Finset.Icc 1 M, (1 - X ^ (8 * m)) * (1 - X ^ (16 * m)) : ℤ[X]).coeff k := by
  induction M with
  | zero =>
    intro k
    have h := coeff_X_pow_mul' (1 + 2 * ∑ m ∈ Finset.Icc 1 N, X ^ (2 * m ^ 2) : ℤ[X]) 1 k
    rw [pow_one, coeff_theta] at h
    simpa [F] using h.symm
  | succ M ih =>
    intro k
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← mul_assoc, coeff_fac, coeff_fac, coeff_fac]
    simp only [F, ih]

lemma a_eq (n : ℕ) : a n = F (2 * n + 1) (2 * n + 1) (2 * n + 1) := by
  rw [F_eq, a, trunc]
  congr 1
  ring

lemma vals : (List.range 13).map a = [1, 2, 0, 0, 1, -2, 0, 0, -4, -2, 0, 0, -3] := by
  rw [List.map_congr_left (fun n _ => a_eq n)]
  decide +kernel

end EtaTheta

theorem OMA.solution : type_of% @OMA.S_oeis_a034950_c2.main :=
  ⟨fun n N h => by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
    exact EtaTheta.stable _ _, EtaTheta.vals, EtaTheta.van⟩
