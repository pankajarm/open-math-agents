import OMAStatements.S_oeis_a292035_c2
import Mathlib

/-!
Proof of (i): the proof of @zanperko now on upstream main (proofs/oeis-a292035.lean), copied with
names moved into a namespace. Proof of (ii): in the ring Z[w] with w^2 = 7w - 5, the sequence
X(0) = 2, X(1) = w, X(n+2) = w X(n+1) - X(n) has w-coordinate a(n), and the product rule
X(n+m) X(m) = X(n+2m) + X(n) gives X((k+2)m) = X(m) X((k+1)m) - X(km); reducing modulo the
w-coordinate of X(m) gives the divisibility.
-/

namespace P3a292035

def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 41
  | n + 4 => 7 * u (n + 3) - 7 * u (n + 2) + 7 * u (n + 1) - u n

noncomputable def f (s : ℝ) n := u (n + 2) + u n - (7 + s) / 2 * u (n + 1)

theorem i {s : ℝ} (p : s ^ 2 = 29) n :
    2 * (31 - 7 * s) * (f s n ^ 2 - 2 ^ 2) = (4 * f s (n + 1) - (7 - s) * f s n) ^ 2 := by
  induction n <;> simp [f, u] at * <;> grind

theorem l {s x y : ℝ} (p : s ^ 2 = 29) (q : x * y = 1) (r : x + y = (7 + s) / 2) :
    ∀ n, x ^ (n + 1) + y ^ (n + 1) = s * u (n + 1) + f s n
  | 0 | 1 => by simp [f, u]; grind
  | n + 2 => by
    have a := l p q r n
    have b := l p q r (n + 1)
    simp [f, u] at *
    linear_combination (7+s)/2*b - a + (x^(n+2)+y^(n+2))*r - (x^(n+1)+y^(n+1))*q + u (n+2)/4*p

theorem k {s v x y : ℝ} (p : s ^ 2 = 29) (h : 0 ≤ s) (j : 0 ≤ s → v ^ 2 = 14 * s + 62)
    (r : 0 ≤ v) (a : x = (7 + s + v) / 4) (b : y = (7 + s - v) / 4) n :
    round (1 / s * x ^ (n + 1)) = u (n + 1) := by
  have q : x * y = 1 := by grind
  have d : 5 < s := by nlinarith
  have e : 0 < y := by nlinarith
  have g : y ≤ 1 / 3 := by nlinarith
  have t := abs_le_of_sq_le_sq' (by nlinarith [(sq_nonneg _).trans (i p n).ge] : f s n ^ 2 ≤ 2 ^ 2) zero_le_two
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> nlinarith only [(by field_simp : s * (1 / s * x ^ (n + 1)) = x ^ (n + 1)), l p q (by linarith) n, d, g, pow_le_of_le_one e.le (by linarith) n.add_one_ne_zero, t.1, t.2, pow_pos e (n + 1)]

theorem g n : OMA.S_oeis_a292035_c2.a (n + 1) = u (n + 1) :=
  k (by norm_num [Real.sq_sqrt]) (Real.sqrt_nonneg _)
    (fun h => by rw [← Real.sqrt_mul, Real.sq_sqrt] <;> linarith) (by positivity) rfl rfl n

theorem partOne : ∀ n : ℕ, 4 < n →
    OMA.S_oeis_a292035_c2.a n = 7 * OMA.S_oeis_a292035_c2.a (n - 1) - 7 * OMA.S_oeis_a292035_c2.a (n - 2)
      + 7 * OMA.S_oeis_a292035_c2.a (n - 3) - OMA.S_oeis_a292035_c2.a (n - 4) := by
  rintro (_ | _ | _ | _ | _ | n) h <;> simp [g, u] at *

abbrev Q := QuadraticAlgebra ℤ (-5) 7

def w : Q := ⟨0, 1⟩

theorem w_sq : w * w = 7 * w - 5 := by
  ext <;> simp [w, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

def X : ℕ → Q
  | 0 => 2
  | 1 => w
  | n + 2 => w * X (n + 1) - X n

theorem X_rec4 (n : ℕ) : X (n + 4) = 7 * X (n + 3) - 7 * X (n + 2) + 7 * X (n + 1) - X n := by
  simp only [X]
  linear_combination (w * X (n + 1) - X n) * w_sq

theorem im_rec4 (n : ℕ) :
    (X (n + 4)).im = 7 * (X (n + 3)).im - 7 * (X (n + 2)).im + 7 * (X (n + 1)).im - (X n).im := by
  rw [X_rec4]
  simp [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_add, QuadraticAlgebra.re_ofNat,
    QuadraticAlgebra.im_ofNat]

theorem im_eq_u : ∀ n, (X n).im = u n
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n + 4 => by rw [im_rec4, im_eq_u n, im_eq_u (n + 1), im_eq_u (n + 2), im_eq_u (n + 3), u]

theorem prod_rule : ∀ m n : ℕ, X (n + m) * X m = X (n + 2 * m) + X n
  | 0, n => by simp [X]; ring
  | 1, n => by simp [X]; ring
  | m + 2, n => by
    have h1 := prod_rule (m + 1) (n + 1)
    have h0 := prod_rule m (n + 2)
    have e1 : n + 1 + (m + 1) = n + (m + 2) := by omega
    have e2 : n + 1 + 2 * (m + 1) = n + 2 * m + 3 := by omega
    have e3 : n + 2 + m = n + (m + 2) := by omega
    have e4 : n + 2 + 2 * m = n + 2 * m + 2 := by omega
    rw [e1, e2] at h1
    rw [e3, e4] at h0
    have r1 : X (n + 2 * (m + 2)) = w * X (n + 2 * m + 3) - X (n + 2 * m + 2) := by
      rw [show n + 2 * (m + 2) = (n + 2 * m + 2) + 2 by omega, X]
    have r2 : X (m + 2) = w * X (m + 1) - X m := rfl
    have r3 : X (n + 2) = w * X (n + 1) - X n := rfl
    rw [r1, r2]
    linear_combination w * h1 - h0 - r3
  
theorem dvd_mul (m : ℕ) : ∀ k, (X m).im ∣ (X (k * m)).im
  | 0 => by simp [X, QuadraticAlgebra.im_ofNat]
  | 1 => by simp
  | k + 2 => by
    have h := prod_rule m (k * m)
    have e1 : k * m + m = (k + 1) * m := by ring
    have e2 : k * m + 2 * m = (k + 2) * m := by ring
    rw [e1, e2] at h
    have : X ((k + 2) * m) = X m * X ((k + 1) * m) - X (k * m) := by
      rw [mul_comm (X m)]; linear_combination -h
    rw [this, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul]
    have h1 := dvd_mul m (k + 1)
    have h0 := dvd_mul m k
    apply dvd_sub _ h0
    apply dvd_add (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_right _ _))
    exact Dvd.dvd.mul_right (dvd_mul_left _ _) _

end P3a292035

open P3a292035 in
theorem OMA.solution : type_of% @OMA.S_oeis_a292035_c2.main := by
  refine ⟨partOne, ?_⟩
  intro m n hm hn ⟨k, hk⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [g, g, ← im_eq_u, ← im_eq_u, hk, mul_comm]
  exact dvd_mul _ k
