import OMAStatements.S_mo_188119
import Mathlib

namespace OMA.W2691

open Finset

theorem abs_ineq {V : Type} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (T : V →ₗ[ℝ] V) (hsymm : ∀ x y, B x y = B y x) (hadj : ∀ x y, B (T x) y = B x (T y))
    (hm : ∀ x, B x (T x) ≤ B x x) (hp : ∀ x, -B x x ≤ B x (T x)) (f : V) (n : ℕ) :
    B f f - B f ((T ^ n) f) ≤ n * (B f f - B f (T f)) := by
  have hpow : ∀ a b : ℕ, ∀ x y, B x ((T ^ (a + b)) y) = B ((T ^ a) x) ((T ^ b) y) := by
    intro a
    induction a with
    | zero => intro b x y; simp
    | succ a ih =>
      intro b x y
      rw [show a + 1 + b = a + (b + 1) by omega, ih, pow_succ', pow_succ', Module.End.mul_apply,
        Module.End.mul_apply, hadj]
  have hpos : ∀ x, 0 ≤ B x x := by
    intro x; have := hm x; have := hp x; linarith
  set D : V → ℝ := fun g => B g g - B g (T g) with hD
  have hDmono : ∀ g, D (T g) ≤ D g := by
    intro g
    have h1 := hp (g - T g)
    have h2 : B g ((T * T) g) = B (T g) (T g) := by
      rw [Module.End.mul_apply, ← hadj]
    simp only [hD, map_sub, LinearMap.sub_apply] at h1 ⊢
    rw [Module.End.mul_apply] at h2
    have h3 := hsymm g (T g)
    have h4 := hsymm (T g) (T (T g))
    have h5 := hsymm g (T (T g))
    nlinarith
  have hDiter : ∀ j, D ((T ^ j) f) ≤ D f := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]; exact (hDmono _).trans ih
  set c : ℕ → ℝ := fun k => B f ((T ^ k) f) with hc
  have hd : ∀ k, c k - c (k + 1) ≤ D f := by
    intro k
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have e1 : c (2 * j) = B ((T ^ j) f) ((T ^ j) f) := by
        simp only [hc]; rw [two_mul, hpow]
      have e2 : c (2 * j + 1) = B ((T ^ j) f) (T ((T ^ j) f)) := by
        simp only [hc]; rw [two_mul, add_assoc, hpow, pow_succ', Module.End.mul_apply]
      rw [e1, e2]; exact hDiter j
    · have e1 : c (2 * j) = B ((T ^ j) f) ((T ^ j) f) := by
        simp only [hc]; rw [two_mul, hpow]
      have e2 : c (2 * j + 1) = B ((T ^ j) f) (T ((T ^ j) f)) := by
        simp only [hc]; rw [two_mul, add_assoc, hpow, pow_succ', Module.End.mul_apply]
      have e3 : c (2 * j + 1 + 1) = B (T ((T ^ j) f)) (T ((T ^ j) f)) := by
        simp only [hc]; rw [show 2 * j + 1 + 1 = (j + 1) + (j + 1) by ring, hpow, pow_succ',
          Module.End.mul_apply]
      have hx := hpos ((T ^ j) f - T ((T ^ j) f))
      simp only [map_sub, LinearMap.sub_apply] at hx
      have h3 := hsymm ((T ^ j) f) (T ((T ^ j) f))
      have := hDiter j
      simp only [hD] at this
      rw [e2, e3]; linarith
  have htel : ∀ n : ℕ, c 0 - c n ≤ n * D f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hd n; push_cast; linarith
  have := htel n
  simpa [hc, hD] using this


section conc
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}

def Tm (Q : Matrix (Fin m) (Fin m) ℝ) : (Fin m → H) →ₗ[ℝ] (Fin m → H) where
  toFun g := fun i => ∑ j, Q i j • g j
  map_add' x y := by ext i; simp [smul_add, sum_add_distrib]
  map_smul' c x := by
    ext i; simp [smul_smul, mul_comm, Finset.smul_sum]

theorem Tm_apply (Q : Matrix (Fin m) (Fin m) ℝ) (g : Fin m → H) (i : Fin m) :
    (Tm Q g) i = ∑ j, Q i j • g j := rfl

def Bm : (Fin m → H) →ₗ[ℝ] (Fin m → H) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun g h => ∑ i, inner ℝ (g i) (h i))
    (by intro a b c; simp [inner_add_left, sum_add_distrib])
    (by intro c a b; simp [inner_smul_left, Finset.mul_sum])
    (by intro a b c; simp [inner_add_right, sum_add_distrib])
    (by intro c a b; simp [inner_smul_right, Finset.mul_sum])

theorem Bm_apply (g h : Fin m → H) : (Bm g h : ℝ) = ∑ i, inner ℝ (g i) (h i) := rfl

theorem Tm_pow (P : Matrix (Fin m) (Fin m) ℝ) (n : ℕ) :
    (Tm (H := H) (P ^ n)) = (Tm P) ^ n := by
  induction n with
  | zero =>
    apply LinearMap.ext; intro g; funext i
    simp [Tm_apply, Matrix.one_apply]
  | succ n ih =>
    apply LinearMap.ext; intro g; funext i
    rw [pow_succ', pow_succ', Module.End.mul_apply, ← ih, Tm_apply, Tm_apply]
    simp only [Tm_apply, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]

theorem quad (Q : Matrix (Fin m) (Fin m) ℝ) (hs : ∀ i j, Q i j = Q j i)
    (hr : ∀ i, ∑ j, Q i j = 1) (g : Fin m → H) (s : ℝ) (hs1 : s = 1 ∨ s = -1) :
    ∑ i, ∑ j, Q i j * ‖g i - s • g j‖ ^ 2 = 2 * (Bm g g - s * Bm g (Tm Q g)) := by
  have hn : ∀ i j, ‖g i - s • g j‖ ^ 2 = ‖g i‖ ^ 2 - 2 * s * inner ℝ (g i) (g j) + ‖g j‖ ^ 2 := by
    intro i j
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rcases hs1 with rfl | rfl <;> ring
  simp only [hn, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 : ∑ i, ∑ j, Q i j * ‖g i‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_mul, hr, one_mul]
  have e2 : ∑ i, ∑ j, Q i j * ‖g j‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    simp_rw [hs _ i]
    rw [← Finset.sum_mul, hr, one_mul]
  have e3 : ∑ i, ∑ j, Q i j * (2 * s * inner ℝ (g i) (g j)) = 2 * s * Bm g (Tm Q g) := by
    rw [Bm_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Tm_apply, inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [inner_smul_right]; ring
  have e4 : Bm g g = ∑ i, ‖g i‖ ^ 2 := by
    rw [Bm_apply]; simp
  rw [e1, e2, e3, e4]; ring

end conc

theorem final : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (m : ℕ) (P : Matrix (Fin m) (Fin m) ℝ),
      P.transpose = P →
      (∀ i j, 0 ≤ P i j) →
      (∀ i, ∑ j, P i j = 1) →
      ∀ (f : Fin m → H) (n : ℕ),
        ∑ i, ∑ j, (P ^ n) i j * ‖f i - f j‖ ^ 2 ≤
          (n : ℝ) * ∑ i, ∑ j, P i j * ‖f i - f j‖ ^ 2 := by
  intro H _ _ m P hT hnn hr f n
  have hsP : ∀ i j, P i j = P j i := fun i j => by
    have := congrFun (congrFun hT j) i; simpa [Matrix.transpose_apply] using this
  have hsPn : ∀ i j, (P ^ n) i j = (P ^ n) j i := by
    have : (P ^ n).transpose = P ^ n := by rw [Matrix.transpose_pow, hT]
    intro i j; have := congrFun (congrFun this j) i; simpa [Matrix.transpose_apply] using this
  have hrPn : ∀ k : ℕ, ∀ i, ∑ j, (P ^ k) i j = 1 := by
    intro k
    induction k with
    | zero => intro i; simp [Matrix.one_apply]
    | succ k ih =>
      intro i
      simp only [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hr, mul_one]
      exact ih i
  have key : ∀ (Q : Matrix (Fin m) (Fin m) ℝ), (∀ i j, Q i j = Q j i) → (∀ i, ∑ j, Q i j = 1) →
      ∑ i, ∑ j, Q i j * ‖f i - f j‖ ^ 2 = 2 * (Bm f f - Bm f (Tm Q f)) := by
    intro Q h1 h2
    have := quad Q h1 h2 f 1 (Or.inl rfl)
    simpa using this
  rw [key _ hsPn (hrPn n), key _ hsP hr, Tm_pow]
  have hadj : ∀ x y : Fin m → H, Bm (Tm P x) y = Bm x (Tm P y) := by
    intro x y
    simp only [Bm_apply, Tm_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hsP j i, real_inner_comm]; simp
  have hsymm : ∀ x y : Fin m → H, Bm x y = Bm y x := by
    intro x y; simp only [Bm_apply]
    apply Finset.sum_congr rfl; intro i _; rw [real_inner_comm]
  have hm : ∀ x : Fin m → H, Bm x (Tm P x) ≤ Bm x x := by
    intro x
    have h := quad P hsP hr x 1 (Or.inl rfl)
    have : 0 ≤ ∑ i, ∑ j, P i j * ‖x i - (1 : ℝ) • x j‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _)
    linarith
  have hp : ∀ x : Fin m → H, -Bm x x ≤ Bm x (Tm P x) := by
    intro x
    have h := quad P hsP hr x (-1) (Or.inr rfl)
    have : 0 ≤ ∑ i, ∑ j, P i j * ‖x i - (-1 : ℝ) • x j‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _)
    linarith
  have := abs_ineq Bm (Tm P) hsymm hadj hm hp f n
  nlinarith

end OMA.W2691

theorem OMA.solution : type_of% @OMA.S_mo_188119.main := OMA.W2691.final
