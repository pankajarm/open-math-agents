import OMAStatements.S_mo_429175_c2
import Mathlib

namespace P429175

open Matrix

/-- If `x² + xy + y² - 2yz - 2z² + 4r = 0` then `x`, `y`, `z` are even. -/
lemma even_of_form (x y z r : ℤ)
    (h : x * x + x * y + y * y - 2 * (y * z) - 2 * (z * z) + 4 * r = 0) :
    (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y ∧ (2 : ℤ) ∣ z := by
  obtain ⟨a, rfl | rfl⟩ : ∃ a, x = 2 * a ∨ x = 2 * a + 1 := ⟨x / 2, by omega⟩ <;>
  obtain ⟨b, rfl | rfl⟩ : ∃ b, y = 2 * b ∨ y = 2 * b + 1 := ⟨y / 2, by omega⟩ <;>
  obtain ⟨c, rfl | rfl⟩ : ∃ c, z = 2 * c ∨ z = 2 * c + 1 := ⟨z / 2, by omega⟩ <;>
  ring_nf at h <;> omega

/-- If `x² + y² + z²` is divisible by 4 then `x`, `y`, `z` are even. -/
lemma even_of_sq_sum (x y z : ℤ) (h : (x * x + y * y + z * z) % 4 = 0) :
    (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y ∧ (2 : ℤ) ∣ z := by
  obtain ⟨a, rfl | rfl⟩ : ∃ a, x = 2 * a ∨ x = 2 * a + 1 := ⟨x / 2, by omega⟩ <;>
  obtain ⟨b, rfl | rfl⟩ : ∃ b, y = 2 * b ∨ y = 2 * b + 1 := ⟨y / 2, by omega⟩ <;>
  obtain ⟨c, rfl | rfl⟩ : ∃ c, z = 2 * c ∨ z = 2 * c + 1 := ⟨z / 2, by omega⟩ <;>
  ring_nf at h <;> omega

/-- If `n` is not divisible by 4 and `2 ^ (m + 1)` divides `d * n`, then `2 ^ m` divides `d`. -/
lemma pow_dvd_of (m : ℕ) :
    ∀ d n : ℤ, n % 4 ≠ 0 → (2 : ℤ) ^ (m + 1) ∣ d * n → (2 : ℤ) ^ m ∣ d := by
  induction m with
  | zero => intro d n _ _; simp
  | succ m ih =>
    intro d n hn h
    have hd : (2 : ℤ) ∣ d := by
      by_contra hd
      have h4 : (4 : ℤ) ∣ d * n := Dvd.dvd.trans ⟨2 ^ m, by ring⟩ h
      obtain ⟨q, hq⟩ := h4
      obtain ⟨e, rfl | rfl⟩ : ∃ e, d = 4 * e + 1 ∨ d = 4 * e + 3 := ⟨d / 4, by omega⟩ <;>
      ring_nf at hq <;> omega
    obtain ⟨d', rfl⟩ := hd
    have h' : (2 : ℤ) * 2 ^ (m + 1) ∣ 2 * (d' * n) := by
      have e1 : (2 : ℤ) * 2 ^ (m + 1) = 2 ^ (m + 1 + 1) := by ring
      have e2 : 2 * (d' * n) = 2 * d' * n := by ring
      rw [e1, e2]; exact h
    have h'' : (2 : ℤ) ^ (m + 1) ∣ d' * n :=
      (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h'
    have h3 := ih d' n hn h''
    have e3 : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
    rw [e3]
    exact mul_dvd_mul_left 2 h3

/-- Infinite descent: a homogeneous condition all of whose integer solutions are even has only the
zero solution. -/
lemma descent (P : ℤ → ℤ → ℤ → Prop)
    (h2 : ∀ x y z, P x y z → (2 : ℤ) ∣ x ∧ (2 : ℤ) ∣ y ∧ (2 : ℤ) ∣ z)
    (hh : ∀ x y z, P (2 * x) (2 * y) (2 * z) → P x y z) :
    ∀ x y z, P x y z → x = 0 ∧ y = 0 ∧ z = 0 := by
  have key : ∀ n : ℕ, ∀ x y z, P x y z →
      (2 : ℤ) ^ n ∣ x ∧ (2 : ℤ) ^ n ∣ y ∧ (2 : ℤ) ^ n ∣ z := by
    intro n
    induction n with
    | zero => intro x y z _; simp
    | succ n ih =>
      intro x y z h
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩ := h2 x y z h
      obtain ⟨ha, hb, hc⟩ := ih a b c (hh a b c h)
      have e : (2 : ℤ) ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [e]
      exact ⟨mul_dvd_mul_left 2 ha, mul_dvd_mul_left 2 hb, mul_dvd_mul_left 2 hc⟩
  have hz : ∀ w : ℤ, (∀ n : ℕ, (2 : ℤ) ^ n ∣ w) → w = 0 := by
    intro w hw
    by_contra hne
    have h1 : (2 : ℤ) ^ w.natAbs ∣ |w| := (dvd_abs _ _).mpr (hw w.natAbs)
    have h2' : (2 : ℤ) ^ w.natAbs ≤ |w| := Int.le_of_dvd (abs_pos.mpr hne) h1
    have h3 : (w.natAbs : ℤ) < 2 ^ w.natAbs := by exact_mod_cast Nat.lt_two_pow_self
    have h4 : |w| = (w.natAbs : ℤ) := Int.abs_eq_natAbs w
    omega
  intro x y z h
  exact ⟨hz x fun n => (key n x y z h).1, hz y fun n => (key n x y z h).2.1,
    hz z fun n => (key n x y z h).2.2⟩

/-- A rational zero of an integral ternary form gives an integral zero. -/
lemma int_zero_of_isotropic (M : Matrix (Fin 3) (Fin 3) ℤ)
    (h : OMA.S_mo_429175_c2.IsotropicQ M) :
    ∃ X : Fin 3 → ℤ, X ≠ 0 ∧ ∑ i, ∑ j, X i * M i j * X j = 0 := by
  obtain ⟨x, hx, hsum⟩ := h
  have hd0 : ((x 0).den : ℚ) ≠ 0 := by exact_mod_cast (x 0).den_nz
  have hd1 : ((x 1).den : ℚ) ≠ 0 := by exact_mod_cast (x 1).den_nz
  have hd2 : ((x 2).den : ℚ) ≠ 0 := by exact_mod_cast (x 2).den_nz
  have e0 := Rat.mul_den_eq_num (x 0)
  have e1 := Rat.mul_den_eq_num (x 1)
  have e2 := Rat.mul_den_eq_num (x 2)
  let D : ℚ := (x 0).den * (x 1).den * (x 2).den
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hd0 hd1) hd2
  let X : Fin 3 → ℤ := ![(x 0).num * (x 1).den * (x 2).den, (x 1).num * (x 0).den * (x 2).den,
    (x 2).num * (x 0).den * (x 1).den]
  have hX : ∀ i, ((X i : ℤ) : ℚ) = x i * D := by
    intro i
    fin_cases i
    · show (((x 0).num * (x 1).den * (x 2).den : ℤ) : ℚ) = x 0 * D
      push_cast; rw [← e0]; ring
    · show (((x 1).num * (x 0).den * (x 2).den : ℤ) : ℚ) = x 1 * D
      push_cast; rw [← e1]; ring
    · show (((x 2).num * (x 0).den * (x 1).den : ℤ) : ℚ) = x 2 * D
      push_cast; rw [← e2]; ring
  refine ⟨X, ?_, ?_⟩
  · intro hX0
    apply hx
    funext i
    have h1 : ((X i : ℤ) : ℚ) = 0 := by rw [hX0]; simp
    rw [hX i] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · simpa using h2
    · exact absurd h2 hD
  · have hq : ((∑ i, ∑ j, X i * M i j * X j : ℤ) : ℚ) = 0 := by
      push_cast
      have : ∀ i j, ((X i : ℤ) : ℚ) * (M i j : ℚ) * ((X j : ℤ) : ℚ)
          = D * D * (x i * (M i j : ℚ) * x j) := by
        intro i j; rw [hX i, hX j]; ring
      simp_rw [this, ← Finset.mul_sum]
      rw [hsum, mul_zero]
    exact_mod_cast hq

/-- The matrix `g`, of determinant 1 and congruent to the identity modulo `t`. -/
def gmat (t : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1 + t, t, t + t ^ 2; 0, 1 + t, t; -t, -(3 * t), 1 - 2 * t - t ^ 2]

lemma det_gmat (t : ℤ) : (gmat t).det = 1 := by
  simp [gmat, Matrix.det_fin_three]
  ring

/-- The value of the form `u (x² + y² + z²) - v |g x|²`. -/
def E (u v t x y z : ℤ) : ℤ :=
  u * (x * x + y * y + z * z) -
    v * (((1 + t) * x + t * y + (t + t ^ 2) * z) ^ 2 + ((1 + t) * y + t * z) ^ 2 +
      (-t * x - 3 * t * y + (1 - 2 * t - t ^ 2) * z) ^ 2)

lemma form_eq (u v t : ℤ) (X : Fin 3 → ℤ) :
    ∑ i, ∑ j, X i * (u • (1 : Matrix (Fin 3) (Fin 3) ℤ) - v • ((gmat t)ᵀ * gmat t)) i j * X j
      = E u v t (X 0) (X 1) (X 2) := by
  simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, smul_eq_mul, gmat, E]
  simp
  ring

/-- The remainder term in `|g x|² = |x|² + 16 s (x² + xy + y² - 2yz - 2z² + 4 R)` for `t = 8 s`. -/
def R (s x y z : ℤ) : ℤ :=
  2 * s * (x * z - z * z) +
    s * ((x + y + (1 + 8 * s) * z) ^ 2 + (y + z) ^ 2 + (x + 3 * y + (2 + 8 * s) * z) ^ 2)

lemma E_eq (u v s x y z : ℤ) :
    E u v (8 * s) x y z = (u - v) * (x * x + y * y + z * z) -
      v * (16 * s) * (x * x + x * y + y * y - 2 * (y * z) - 2 * (z * z) + 4 * R s x y z) := by
  simp only [E, R]
  ring

lemma E_two (u v t x y z : ℤ) : E u v t (2 * x) (2 * y) (2 * z) = 4 * E u v t x y z := by
  simp only [E]
  ring

/-- The key fact: for `t = 8 * 2 ^ K` the form `u (x² + y² + z²) - v |g x|²` has no nonzero integral
zero as soon as `(u, v) ≠ (0, 0)` and `|u|, |v| ≤ K`. -/
lemma no_zero (K : ℕ) (u v : ℤ) (huv : u ≠ 0 ∨ v ≠ 0) (hu : |u| ≤ (K : ℤ)) (hv : |v| ≤ (K : ℤ))
    (x y z : ℤ) (h : E u v (8 * 2 ^ K) x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hK : (K : ℤ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  have hs : (0 : ℤ) < 2 ^ K := by positivity
  refine descent (fun x y z => E u v (8 * 2 ^ K) x y z = 0) ?_ ?_ x y z h
  · intro x y z h
    rw [E_eq] at h
    by_cases huv' : u = v
    · subst huv'
      have hu0 : u ≠ 0 := by rcases huv with h1 | h1 <;> exact h1
      rw [sub_self, zero_mul, zero_sub, neg_eq_zero] at h
      have h16 : u * (16 * 2 ^ K) ≠ 0 := mul_ne_zero hu0 (by positivity)
      have h0 := (mul_eq_zero.mp h).resolve_left h16
      exact even_of_form x y z _ h0
    · apply even_of_sq_sum
      by_contra hn
      have hdvd : (2 : ℤ) ^ (K + 3 + 1) ∣ (u - v) * (x * x + y * y + z * z) := by
        refine ⟨v * (x * x + x * y + y * y - 2 * (y * z) - 2 * (z * z) + 4 * R (2 ^ K) x y z), ?_⟩
        have e : (2 : ℤ) ^ (K + 3 + 1) = 16 * 2 ^ K := by ring
        rw [e]
        linear_combination h
      have h2 := pow_dvd_of (K + 3) (u - v) _ hn hdvd
      have hne : u - v ≠ 0 := sub_ne_zero.mpr huv'
      have h3 : (2 : ℤ) ^ (K + 3) ≤ |u - v| :=
        Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr h2)
      have h4 : |u - v| ≤ |u| + |v| := abs_sub u v
      have e : (2 : ℤ) ^ (K + 3) = 8 * 2 ^ K := by ring
      omega
  · intro x y z h
    rw [E_two] at h
    omega

/-- Part 3. -/
lemma part3 (K : ℕ) : ∃ B : Matrix (Fin 3) (Fin 3) ℤ, B.IsSymm ∧ B.det = 1 ∧
    ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → |u| ≤ (K : ℤ) → |v| ≤ (K : ℤ) →
      ¬ OMA.S_mo_429175_c2.IsotropicQ (u • (1 : Matrix (Fin 3) (Fin 3) ℤ) - v • B) := by
  refine ⟨(gmat (8 * 2 ^ K))ᵀ * gmat (8 * 2 ^ K), ?_, ?_, ?_⟩
  · exact Matrix.isSymm_transpose_mul_self _
  · rw [Matrix.det_mul, Matrix.det_transpose, det_gmat, mul_one]
  · intro u v huv hu hv hiso
    obtain ⟨X, hX, hsum⟩ := int_zero_of_isotropic _ hiso
    rw [form_eq] at hsum
    obtain ⟨h0, h1, h2⟩ := no_zero K u v huv hu hv _ _ _ hsum
    apply hX
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- Part 1. -/
lemma part1 (A B : Matrix (Fin 3) (Fin 3) ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ OMA.S_mo_429175_c2.IsotropicQ (u • A - v • B) := by
  by_cases h : A 0 0 = 0 ∧ B 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ![1, 0, 0], ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      simp at this
    · simp [Fin.sum_univ_three, h.1]
  · refine ⟨B 0 0, A 0 0, ?_, ![1, 0, 0], ?_, ?_⟩
    · by_contra hc
      apply h
      constructor
      · by_contra h1; exact hc (Or.inr h1)
      · by_contra h1; exact hc (Or.inl h1)
    · intro h0
      have := congrFun h0 0
      simp at this
    · simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      simp
      ring

end P429175

theorem OMA.solution : type_of% @OMA.S_mo_429175_c2.main := by
  refine ⟨fun A B _ _ => P429175.part1 A B, ?_, P429175.part3⟩
  rintro ⟨Φ, Ψ, hΦ⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (max (Φ 1 1) (Ψ 1 1))
  obtain ⟨B, hBs, hBd, hB⟩ := P429175.part3 K
  obtain ⟨u, v, huv, hu, hv, hiso⟩ := hΦ 1 B Matrix.isSymm_one hBs
  rw [Matrix.det_one, hBd] at hu hv
  have hu' : |u| ≤ (K : ℤ) := by
    have h1 : ((|u| : ℤ) : ℝ) ≤ (K : ℝ) := by
      push_cast
      exact le_trans hu (le_trans (le_max_left _ _) hK)
    exact_mod_cast h1
  have hv' : |v| ≤ (K : ℤ) := by
    have h1 : ((|v| : ℤ) : ℝ) ≤ (K : ℝ) := by
      push_cast
      exact le_trans hv (le_trans (le_max_right _ _) hK)
    exact_mod_cast h1
  exact hB u v huv hu' hv' hiso
