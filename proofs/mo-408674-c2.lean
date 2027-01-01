import OMAStatements.S_mo_408674_c2
import Mathlib

namespace Y4K
open OMA.S_mo_408674_c2 MvPolynomial

def P (l x y z t : ℂ) : ℂ := 4 * l * (x + y + z + t) ^ 2 + (x * y + x * z + x * t + y * z + y * t + z * t)
def D (l x y z t : ℂ) : ℂ := 8 * l * (x + y + z + t) + (y + z + t)
def G (l x y z t : ℂ) : ℂ := (1 + 12 * l) * (y * z * t) + 2 * l * P l x y z t * D l x y z t
def row (l x y z t a b c d : ℂ) : ℂ :=
  (1 + 12 * l) * (z * t * b + y * t * c + y * z * d) +
  2 * l * D l x y z t * (D l x y z t * a + D l y x z t * b + D l z x y t * c + D l t x y z * d) +
  2 * l * P l x y z t * (8 * l * (a + b + c + d) + (b + c + d))

lemma sing_iff (l : ℂ) (v : Fin 4 → ℂ) : IsSing l v ↔
    ((1 + 12 * l) * (v 0 * v 1 * v 2 * v 3) + l * P l (v 0) (v 1) (v 2) (v 3) ^ 2 = 0 ∧
     G l (v 0) (v 1) (v 2) (v 3) = 0 ∧ G l (v 1) (v 0) (v 2) (v 3) = 0 ∧
     G l (v 2) (v 0) (v 1) (v 3) = 0 ∧ G l (v 3) (v 0) (v 1) (v 2) = 0) := by
  have e0 : eval v (quartic l) = (1 + 12 * l) * (v 0 * v 1 * v 2 * v 3) + l * P l (v 0) (v 1) (v 2) (v 3) ^ 2 := by
    simp [quartic, P]
  have e1 : eval v (pderiv 0 (quartic l)) = G l (v 0) (v 1) (v 2) (v 3) := by
    simp [quartic, P, G, D, pderiv_X, Pi.single_apply]; ring
  have e2 : eval v (pderiv 1 (quartic l)) = G l (v 1) (v 0) (v 2) (v 3) := by
    simp [quartic, P, G, D, pderiv_X]; ring
  have e3 : eval v (pderiv 2 (quartic l)) = G l (v 2) (v 0) (v 1) (v 3) := by
    simp [quartic, P, G, D, pderiv_X]; ring
  have e4 : eval v (pderiv 3 (quartic l)) = G l (v 3) (v 0) (v 1) (v 2) := by
    simp [quartic, P, G, D, pderiv_X]; ring
  rw [IsSing, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one, e0]
  change _ ∧ eval v (pderiv 0 _) = 0 ∧ eval v (pderiv 1 _) = 0 ∧ eval v (pderiv 2 _) = 0 ∧ eval v (pderiv 3 _) = 0 ↔ _
  rw [e1, e2, e3, e4]

lemma pd2 (i : Fin 4) : pderiv i (2 : MvPolynomial (Fin 4) ℂ) = 0 := by
  rw [show (2 : MvPolynomial (Fin 4) ℂ) = C 2 from (map_ofNat C 2).symm]; exact pderiv_C

set_option maxRecDepth 10000 in
lemma hess (l : ℂ) (v h : Fin 4 → ℂ)
    (H : ∀ i, ∑ j, eval v (pderiv j (pderiv i (quartic l))) * h j = 0) :
    row l (v 0) (v 1) (v 2) (v 3) (h 0) (h 1) (h 2) (h 3) = 0 ∧
    row l (v 1) (v 0) (v 2) (v 3) (h 1) (h 0) (h 2) (h 3) = 0 ∧
    row l (v 2) (v 0) (v 1) (v 3) (h 2) (h 0) (h 1) (h 3) = 0 ∧
    row l (v 3) (v 0) (v 1) (v 2) (h 3) (h 0) (h 1) (h 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← H 0]; simp [Fin.sum_univ_four, quartic, P, row, D, pd2, pderiv_X, Pi.single_apply]; ring
  · rw [← H 1]; simp [Fin.sum_univ_four, quartic, P, row, D, pd2, pderiv_X, Pi.single_apply]; ring
  · rw [← H 2]; simp [Fin.sum_univ_four, quartic, P, row, D, pd2, pderiv_X, Pi.single_apply]; ring
  · rw [← H 3]; simp [Fin.sum_univ_four, quartic, P, row, D, pd2, pderiv_X, Pi.single_apply]; ring

abbrev T := {p : Fin 4 × Fin 4 // p.1 ≠ p.2} ⊕ Fin 4

noncomputable def w (a b : ℂ) : T → Fin 4 → ℂ
  | .inl p => fun k => if k = p.1.1 then 1 else if k = p.1.2 then a else 0
  | .inr i => fun k => if k = i then b else 1

lemma two (l a b : ℂ) (hl : l ≠ 0) (ha : 4 * l * (a + 1) ^ 2 + a = 0) (v : Fin 4 → ℂ) (i j : Fin 4)
    (hij : i ≠ j) (h0 : ∀ k, k ≠ i → k ≠ j → v k = 0) (h : 4 * l * (v i + v j) ^ 2 + v i * v j = 0) :
    ∃ s, ∃ c : ℂ, v = c • w a b s := by
  have : 4 * l * ((v j - a * v i) * (a * v j - v i)) = 0 := by linear_combination a * h - v i * v j * ha
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by simpa using hl)) with h1 | h1
  · refine ⟨.inl ⟨(i, j), hij⟩, v i, ?_⟩
    funext k
    simp only [w, Pi.smul_apply, smul_eq_mul]
    split_ifs with h2 h3
    · rw [h2]; ring
    · rw [h3]; linear_combination h1
    · rw [h0 k h2 h3]; ring
  · refine ⟨.inl ⟨(j, i), hij.symm⟩, v j, ?_⟩
    funext k
    simp only [w, Pi.smul_apply, smul_eq_mul]
    split_ifs with h2 h3
    · rw [h2]; ring
    · rw [h3]; linear_combination -h1
    · rw [h0 k h3 h2]; ring

lemma one (l a b : ℂ) (hl : l ≠ 0) (hb : 4 * l * b + 12 * l + 1 = 0) (v : Fin 4 → ℂ) (i : Fin 4) (β : ℂ)
    (h0 : ∀ k, k ≠ i → v k = β) (h : 4 * l * v i + (1 + 12 * l) * β = 0) :
    ∃ s, ∃ c : ℂ, v = c • w a b s := by
  refine ⟨.inr i, β, ?_⟩
  funext k
  simp only [w, Pi.smul_apply, smul_eq_mul]
  split_ifs with h2
  · rw [h2]
    have : 4 * l * (v i - β * b) = 0 := by linear_combination h - β * hb
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by simpa using hl))
  · rw [h0 k h2]; ring

set_option maxHeartbeats 2000000 in
lemma classify (l a b : ℂ) (hl : l ≠ 0) (h12 : 1 + 12 * l ≠ 0) (h16 : 1 + 16 * l ≠ 0)
    (ha : 4 * l * (a + 1) ^ 2 + a = 0) (hb : 4 * l * b + 12 * l + 1 = 0)
    (v : Fin 4 → ℂ) (hv : IsSing l v) : ∃ s, ∃ c : ℂ, v = c • w a b s := by
  obtain ⟨q, g0, g1, g2, g3⟩ := (sing_iff l v).1 hv
  by_cases hP : P l (v 0) (v 1) (v 2) (v 3) = 0
  · have q1 : P l (v 1) (v 0) (v 2) (v 3) = 0 := by rw [← hP]; unfold P; ring
    have q2 : P l (v 2) (v 0) (v 1) (v 3) = 0 := by rw [← hP]; unfold P; ring
    have q3 : P l (v 3) (v 0) (v 1) (v 2) = 0 := by rw [← hP]; unfold P; ring
    simp only [G, hP, q1, q2, q3, mul_zero, zero_mul, add_zero, mul_eq_zero, h12, false_or] at g0 g1 g2 g3
    unfold P at hP
    have t : ∀ i j : Fin 4, i ≠ j → (∀ k, k ≠ i → k ≠ j → v k = 0) →
      4 * l * (v i + v j) ^ 2 + v i * v j = 0 → ∃ s, ∃ c : ℂ, v = c • w a b s := two l a b hl ha v
    have c01 : v 0 = 0 → v 1 = 0 → ∃ s, ∃ c : ℂ, v = c • w a b s := fun x y =>
      t 2 3 (by decide) (by intro k; fin_cases k <;> simp [x, y]) (by rw [x, y] at hP; linear_combination hP)
    have c02 : v 0 = 0 → v 2 = 0 → ∃ s, ∃ c : ℂ, v = c • w a b s := fun x y =>
      t 1 3 (by decide) (by intro k; fin_cases k <;> simp [x, y]) (by rw [x, y] at hP; linear_combination hP)
    have c03 : v 0 = 0 → v 3 = 0 → ∃ s, ∃ c : ℂ, v = c • w a b s := fun x y =>
      t 1 2 (by decide) (by intro k; fin_cases k <;> simp [x, y]) (by rw [x, y] at hP; linear_combination hP)
    have c12 : v 1 = 0 → v 2 = 0 → ∃ s, ∃ c : ℂ, v = c • w a b s := fun x y =>
      t 0 3 (by decide) (by intro k; fin_cases k <;> simp [x, y]) (by rw [x, y] at hP; linear_combination hP)
    have c13 : v 1 = 0 → v 3 = 0 → ∃ s, ∃ c : ℂ, v = c • w a b s := fun x y =>
      t 0 2 (by decide) (by intro k; fin_cases k <;> simp [x, y]) (by rw [x, y] at hP; linear_combination hP)
    have c23 : v 2 = 0 → v 3 = 0 → ∃ s, ∃ c : ℂ, v = c • w a b s := fun x y =>
      t 0 1 (by decide) (by intro k; fin_cases k <;> simp [x, y]) (by rw [x, y] at hP; linear_combination hP)
    clear t
    have f : ∀ x y z : ℂ, (x = 0 ∨ y = 0) ∨ z = 0 → x = 0 ∨ y = 0 ∨ z = 0 := fun _ _ _ h => or_assoc.1 h
    by_cases x0 : v 0 = 0
    · rcases f _ _ _ g0 with h | h | h
      · exact c01 x0 h
      · exact c02 x0 h
      · exact c03 x0 h
    · rcases f _ _ _ g1 with h | h | h
      · exact absurd h x0
      · rcases f _ _ _ g2 with h' | h' | h'
        · exact absurd h' x0
        · exact c12 h' h
        · exact c23 h h'
      · rcases f _ _ _ g3 with h' | h' | h'
        · exact absurd h' x0
        · exact c13 h' h
        · exact c23 h' h
  · have hlP := mul_ne_zero hl hP
    have k0 : P l (v 0) (v 1) (v 2) (v 3) = 2 * ((8 * l + 1) * (v 0 + v 1 + v 2 + v 3)) * v 0 - 2 * v 0 ^ 2 := by
      apply mul_left_cancel₀ hlP
      unfold G D at g0
      linear_combination q - v 0 * g0
    have k1 : P l (v 0) (v 1) (v 2) (v 3) = 2 * ((8 * l + 1) * (v 0 + v 1 + v 2 + v 3)) * v 1 - 2 * v 1 ^ 2 := by
      apply mul_left_cancel₀ hlP
      have e : P l (v 1) (v 0) (v 2) (v 3) = P l (v 0) (v 1) (v 2) (v 3) := by unfold P; ring
      unfold G D at g1; rw [e] at g1
      linear_combination q - v 1 * g1
    have k2 : P l (v 0) (v 1) (v 2) (v 3) = 2 * ((8 * l + 1) * (v 0 + v 1 + v 2 + v 3)) * v 2 - 2 * v 2 ^ 2 := by
      apply mul_left_cancel₀ hlP
      have e : P l (v 2) (v 0) (v 1) (v 3) = P l (v 0) (v 1) (v 2) (v 3) := by unfold P; ring
      unfold G D at g2; rw [e] at g2
      linear_combination q - v 2 * g2
    have k3 : P l (v 0) (v 1) (v 2) (v 3) = 2 * ((8 * l + 1) * (v 0 + v 1 + v 2 + v 3)) * v 3 - 2 * v 3 ^ 2 := by
      apply mul_left_cancel₀ hlP
      have e : P l (v 3) (v 0) (v 1) (v 2) = P l (v 0) (v 1) (v 2) (v 3) := by unfold P; ring
      unfold G D at g3; rw [e] at g3
      linear_combination q - v 3 * g3
    have d : ∀ x y σ p : ℂ, p = 2 * σ * x - 2 * x ^ 2 → p = 2 * σ * y - 2 * y ^ 2 → y = x ∨ y = σ - x := by
      intro x y σ p h1 h2
      have : (y - x) * (y - (σ - x)) = 0 := by linear_combination (h2 - h1) / 2
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (sub_eq_zero.1 h)
    have pair : ∀ x y : ℂ, x + y = (8 * l + 1) * (2 * (x + y)) →
        (1 + 12 * l) * (x * x * y * y) + l * P l x x y y ^ 2 = 0 → x = 0 ∧ y = 0 := by
      intro x y h1 h2
      have h3 : (1 + 16 * l) * (x + y) = 0 := by linear_combination -h1
      have h4 : y = -x := by linear_combination (mul_eq_zero.1 h3).resolve_left h16
      subst h4
      have h5 : (1 + 16 * l) * x ^ 4 = 0 := by unfold P at h2; linear_combination h2
      have := pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h5).resolve_left h16)
      simp [this]
    have zero : v 0 = 0 → v 1 = 0 → v 2 = 0 → v 3 = 0 → False := by
      intro a0 a1 a2 a3; apply hP; simp [P, a0, a1, a2, a3]
    unfold P at q
    rcases d _ _ _ _ k0 k1 with h1 | h1 <;> rcases d _ _ _ _ k0 k2 with h2 | h2 <;>
      rcases d _ _ _ _ k0 k3 with h3 | h3
    · exfalso
      rw [h1, h2, h3] at q
      have h5 : (1 + 16 * l) ^ 3 * v 0 ^ 4 = 0 := by linear_combination q
      have := pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h5).resolve_left (pow_ne_zero _ h16))
      exact zero this (h1.trans this) (h2.trans this) (h3.trans this)
    · refine one l a b hl hb v 3 (v 0) (by intro k; fin_cases k <;> simp [h1, h2]) ?_
      rw [h1, h2] at h3; linear_combination -h3 / 2
    · refine one l a b hl hb v 2 (v 0) (by intro k; fin_cases k <;> simp [h1, h3]) ?_
      rw [h1, h3] at h2; linear_combination -h2 / 2
    · exfalso
      have e : v 3 = v 2 := h3.trans h2.symm
      rw [h1, e] at h2 q
      obtain ⟨x, y⟩ := pair (v 0) (v 2) (by linear_combination h2) (by unfold P; linear_combination q)
      exact zero x (h1.trans x) y (e.trans y)
    · refine one l a b hl hb v 1 (v 0) (by intro k; fin_cases k <;> simp [h2, h3]) ?_
      rw [h2, h3] at h1; linear_combination -h1 / 2
    · exfalso
      have e : v 3 = v 1 := h3.trans h1.symm
      rw [h2, e] at h1 q
      obtain ⟨x, y⟩ := pair (v 0) (v 1) (by linear_combination h1) (by unfold P; linear_combination q)
      exact zero x y (h2.trans x) (e.trans y)
    · exfalso
      have e : v 2 = v 1 := h2.trans h1.symm
      rw [h3, e] at h1 q
      obtain ⟨x, y⟩ := pair (v 0) (v 1) (by linear_combination h1) (by unfold P; linear_combination q)
      exact zero x y (e.trans y) (h3.trans x)
    · have e : v 2 = v 1 := h2.trans h1.symm
      have e' : v 3 = v 1 := h3.trans h1.symm
      refine one l a b hl hb v 0 (v 1) (by intro k; fin_cases k <;> simp [e, e']) ?_
      rw [e, e'] at h1; linear_combination -h1 / 2

set_option maxHeartbeats 2000000 in
lemma sing_w (l a b : ℂ) (ha : 4 * l * (a + 1) ^ 2 + a = 0) (hb : 4 * l * b + 12 * l + 1 = 0)
    (s : T) (c : ℂ) : IsSing l (c • w a b s) := by
  have sc : IsSing l (w a b s) → IsSing l (c • w a b s) := by
    simp only [sing_iff, Pi.smul_apply, smul_eq_mul]
    rintro ⟨q, g0, g1, g2, g3⟩
    unfold G D P at *
    exact ⟨by linear_combination c ^ 4 * q, by linear_combination c ^ 3 * g0, by linear_combination c ^ 3 * g1,
      by linear_combination c ^ 3 * g2, by linear_combination c ^ 3 * g3⟩
  apply sc
  rw [sing_iff]
  rcases s with ⟨⟨i, j⟩, hij⟩ | i
  · have hP : ∀ x y z t : ℂ, P l x y z t = 0 → x * y * z = 0 → x * y * t = 0 → x * z * t = 0 → y * z * t = 0 →
        ((1 + 12 * l) * (x * y * z * t) + l * P l x y z t ^ 2 = 0 ∧
         G l x y z t = 0 ∧ G l y x z t = 0 ∧ G l z x y t = 0 ∧ G l t x y z = 0) := by
      intro x y z t h h1 h2 h3 h4
      have q1 : P l y x z t = 0 := by rw [← h]; unfold P; ring
      have q2 : P l z x y t = 0 := by rw [← h]; unfold P; ring
      have q3 : P l t x y z = 0 := by rw [← h]; unfold P; ring
      simp [G, h, q1, q2, q3, h1, h2, h3, h4]
    apply hP
    · fin_cases i <;> fin_cases j <;> first | (exact absurd rfl hij) | (simp [w, P]; linear_combination ha)
    all_goals fin_cases i <;> fin_cases j <;> first | (exact absurd rfl hij) | simp [w]
  · have hb3 : b + 3 ≠ 0 := by
      intro h
      have : (1 : ℂ) = 0 := by linear_combination hb - 4 * l * h
      exact one_ne_zero this
    have hl : l = -1 / (4 * (b + 3)) := by field_simp; linear_combination hb
    subst hl
    fin_cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [w, P, G, D] <;> field_simp <;> ring

lemma node2 (l z t p q r s : ℂ) (hl : l ≠ 0) (h12 : 1 + 12 * l ≠ 0) (h16 : 1 + 16 * l ≠ 0)
    (hz : z ≠ 0) (ht : t ≠ 0) (hP : 4 * l * (z + t) ^ 2 + z * t = 0)
    (h1 : row l 0 0 z t p q r s = 0) (h2 : row l 0 0 z t q p r s = 0)
    (h3 : row l z 0 0 t r p q s = 0) (h4 : row l t 0 0 z s p q r = 0) :
    p = 0 ∧ q = 0 ∧ s * z = r * t := by
  set Y := D l 0 0 z t * p + D l 0 0 z t * q + D l z 0 0 t * r + D l t 0 0 z * s with hY
  have a3 : 2 * l * (D l z 0 0 t * Y) = 0 := by
    rw [hY]; unfold row P D at *; linear_combination h3 - 2 * l * (8 * l * (p + q + r + s) + (p + q + s)) * hP
  have a4 : 2 * l * (D l t 0 0 z * Y) = 0 := by
    rw [hY]; unfold row P D at *; linear_combination h4 - 2 * l * (8 * l * (p + q + r + s) + (p + q + r)) * hP
  have l2 : (2 : ℂ) * l ≠ 0 := by simpa using hl
  have b3 := (mul_eq_zero.1 a3).resolve_left l2
  have b4 := (mul_eq_zero.1 a4).resolve_left l2
  have nd : ∀ e : ℂ, D l z 0 0 t * e = 0 → D l t 0 0 z * e = 0 → e = 0 := by
    intro e e1 e2
    by_contra he
    have f1 := (mul_eq_zero.1 e1).resolve_right he
    have f2 := (mul_eq_zero.1 e2).resolve_right he
    unfold D at f1 f2
    have : t = z := by linear_combination f1 - f2
    subst this
    have : (1 + 16 * l) * t = 0 := by linear_combination f1
    exact (mul_ne_zero h16 ht) this
  have hY0 := nd Y b3 b4
  have hq : (1 + 12 * l) * (z * t) * q = 0 := by
    have : 2 * l * D l 0 0 z t * Y = 0 := by rw [hY0]; ring
    rw [hY] at this; unfold row P D at *
    linear_combination h1 - this - 2 * l * (8 * l * (p + q + r + s) + (q + r + s)) * hP
  have hp : (1 + 12 * l) * (z * t) * p = 0 := by
    have : 2 * l * D l 0 0 z t * Y = 0 := by rw [hY0]; ring
    rw [hY] at this; unfold row P D at *
    linear_combination h2 - this - 2 * l * (8 * l * (p + q + r + s) + (p + r + s)) * hP
  have nz := mul_ne_zero h12 (mul_ne_zero hz ht)
  have hq := (mul_eq_zero.1 hq).resolve_left nz
  have hp := (mul_eq_zero.1 hp).resolve_left nz
  refine ⟨hp, hq, ?_⟩
  rw [hY0, hp, hq] at hY
  apply sub_eq_zero.1
  apply nd
  · unfold D at *; linear_combination t * hY + 2 * s * hP
  · unfold D at *; linear_combination -z * hY - 2 * r * hP

set_option maxHeartbeats 2000000 in
lemma node1 (l b β p q r s : ℂ) (hb : 4 * l * b + 12 * l + 1 = 0) (h12 : 1 + 12 * l ≠ 0)
    (h16 : 1 + 16 * l ≠ 0) (hβ : β ≠ 0)
    (h1 : row l (b * β) β β β p q r s = 0) (h2 : row l β (b * β) β β q p r s = 0)
    (h3 : row l β (b * β) β β r p q s = 0) (h4 : row l β (b * β) β β s p q r = 0) :
    q = r ∧ r = s ∧ p = b * s := by
  have hb3 : b + 3 ≠ 0 := by
    intro h
    have : (1 : ℂ) = 0 := by linear_combination hb - 4 * l * h
    exact one_ne_zero this
  have hl : l = -1 / (4 * (b + 3)) := by field_simp; linear_combination hb
  have e12 : 1 + 12 * l = b / (b + 3) := by rw [hl]; field_simp; ring
  have e16 : 1 + 16 * l = (b - 1) / (b + 3) := by rw [hl]; field_simp; ring
  have hb0 : b ≠ 0 := by rintro rfl; simp at e12; exact h12 e12
  have hb1 : b - 1 ≠ 0 := by intro h; rw [h] at e16; simp at e16; exact h16 e16
  have n : b * (1 + 16 * l) * β ^ 2 ≠ 0 := by positivity
  have qr : b * (1 + 16 * l) * β ^ 2 * (q - r) = 0 := by
    have : row l β (b * β) β β r p q s - row l β (b * β) β β q p r s = 0 := by rw [h2, h3]; ring
    rw [← this, hl]; unfold row P D; field_simp; ring
  have rs : b * (1 + 16 * l) * β ^ 2 * (r - s) = 0 := by
    have : row l β (b * β) β β s p q r - row l β (b * β) β β r p q s = 0 := by rw [h4, h3]; ring
    rw [← this, hl]; unfold row P D; field_simp; ring
  have qr := sub_eq_zero.1 ((mul_eq_zero.1 qr).resolve_left n)
  have rs := sub_eq_zero.1 ((mul_eq_zero.1 rs).resolve_left n)
  refine ⟨qr, rs, ?_⟩
  subst qr rs
  have n' : -6 * l * (1 + 16 * l) * β ^ 2 ≠ 0 := by
    have : l ≠ 0 := by rintro rfl; simp at hb
    have : -6 * l ≠ 0 := by simpa using this
    positivity
  have : -6 * l * (1 + 16 * l) * β ^ 2 * (p - b * q) = 0 := by
    rw [← h1, hl]; unfold row P D; field_simp; ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left n')

lemma w_ne (a b : ℂ) (s : T) : w a b s ≠ 0 := by
  intro h
  rcases s with ⟨⟨i, j⟩, hij⟩ | i
  · have := congrFun h i; simp [w] at this
  · obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ≠ i := exists_ne i
    have := congrFun h k; simp [w, hk] at this

lemma w_inj (a b : ℂ) (ha0 : a ≠ 0) (ha1 : a ^ 2 ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1) (s t : T) (c : ℂ)
    (h : c • w a b t = w a b s) : s = t := by
  have hc : c ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact w_ne a b s h.symm
  rcases s with ⟨⟨i, j⟩, hij⟩ | i <;> rcases t with ⟨⟨i', j'⟩, hij'⟩ | i'
  · have e1 := congrFun h i'
    have e2 := congrFun h j'
    simp only [ne_eq] at hij hij'
    have hji := Ne.symm hij'
    simp only [w, Pi.smul_apply, smul_eq_mul, if_true, if_neg hji, mul_one] at e1 e2
    have hca : c * a ≠ 0 := mul_ne_zero hc ha0
    by_cases h1 : i' = i
    · subst h1
      rw [if_neg hji] at e2
      by_cases h2 : j' = j
      · subst h2; rfl
      · rw [if_neg h2] at e2; exact absurd e2 hca
    · rw [if_neg h1] at e1
      by_cases h2 : i' = j
      · subst h2
        rw [if_pos rfl] at e1
        by_cases h3 : j' = i
        · rw [if_pos h3, e1] at e2; exact absurd (by rw [← e2]; ring) ha1
        · rw [if_neg h3, if_neg hji] at e2; exact absurd e2 hca
      · rw [if_neg h2] at e1; exact absurd e1 hc
  · exfalso
    obtain ⟨k, k1, k2⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by clear h hij; revert i j; decide
    have e := congrFun h k
    simp only [w, Pi.smul_apply, smul_eq_mul, if_neg k1, if_neg k2] at e
    split_ifs at e
    · exact mul_ne_zero hc hb0 e
    · exact mul_ne_zero hc one_ne_zero e
  · exfalso
    obtain ⟨k, k1, k2⟩ : ∃ k : Fin 4, k ≠ i' ∧ k ≠ j' := by clear h hij'; revert i' j'; decide
    have e := congrFun h k
    simp only [w, Pi.smul_apply, smul_eq_mul, if_neg k1, if_neg k2, mul_zero] at e
    split_ifs at e
    · exact hb0 e.symm
    · exact zero_ne_one e
  · by_contra hne
    have hi : i ≠ i' := fun h => hne (by rw [h])
    obtain ⟨k, k1, k2⟩ : ∃ k : Fin 4, k ≠ i ∧ k ≠ i' := by clear h hi hne; revert i i'; decide
    have e := congrFun h k
    have e' := congrFun h i
    simp only [w, Pi.smul_apply, smul_eq_mul, if_neg k1, if_neg k2, if_neg hi, if_true, mul_one] at e e'
    exact hb1 (e'.symm.trans e)

lemma exists_ab (l : ℂ) (hl : l ≠ 0) (h12 : 1 + 12 * l ≠ 0) (h16 : 1 + 16 * l ≠ 0) :
    ∃ a b : ℂ, 4 * l * (a + 1) ^ 2 + a = 0 ∧ 4 * l * b + 12 * l + 1 = 0 ∧
      a ≠ 0 ∧ a ^ 2 ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 16 * l) (n := 2) (by norm_num)
  have ha : 4 * l * ((r - (8 * l + 1)) / (8 * l) + 1) ^ 2 + (r - (8 * l + 1)) / (8 * l) = 0 := by
    field_simp; linear_combination 4 * hr
  refine ⟨(r - (8 * l + 1)) / (8 * l), -(1 + 12 * l) / (4 * l), ha, by field_simp; ring, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h] at ha; simp at ha; exact hl ha
  · intro h
    have : ((r - (8 * l + 1)) / (8 * l) - 1) * ((r - (8 * l + 1)) / (8 * l) + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h1 | h1
    · rw [sub_eq_zero.1 h1] at ha; exact h16 (by linear_combination ha)
    · rw [eq_neg_of_add_eq_zero_left h1] at ha; norm_num at ha
  · exact div_ne_zero (neg_ne_zero.2 h12) (by simpa using hl)
  · intro h
    rw [div_eq_iff (by simpa using hl)] at h
    exact h16 (by linear_combination -h)

set_option maxHeartbeats 2000000 in
lemma node (l a b : ℂ) (hl : l ≠ 0) (h12 : 1 + 12 * l ≠ 0) (h16 : 1 + 16 * l ≠ 0)
    (ha : 4 * l * (a + 1) ^ 2 + a = 0) (hb : 4 * l * b + 12 * l + 1 = 0) (ha0 : a ≠ 0)
    (s : T) (c : ℂ) (hc : c ≠ 0) (h : Fin 4 → ℂ)
    (H : ∀ i, ∑ j, eval (c • w a b s) (pderiv j (pderiv i (quartic l))) * h j = 0) :
    ∃ d : ℂ, h = d • (c • w a b s) := by
  obtain ⟨r0, r1, r2, r3⟩ := hess l _ h H
  have hca := mul_ne_zero hc ha0
  have hP : 4 * l * (c + c * a) ^ 2 + c * (c * a) = 0 := by linear_combination c ^ 2 * ha
  have hP' : 4 * l * (c * a + c) ^ 2 + c * a * c = 0 := by linear_combination c ^ 2 * ha
  rcases s with ⟨⟨i, j⟩, hij⟩ | i
  · suffices hh : (∀ k, k ≠ i → k ≠ j → h k = 0) ∧ h j * c = h i * (c * a) by
      refine ⟨h i / c, ?_⟩
      funext k
      simp only [w, Pi.smul_apply, smul_eq_mul]
      split_ifs with h2 h3
      · rw [h2]; field_simp
      · rw [h3]; apply mul_right_cancel₀ hc; rw [hh.2]; field_simp
      · rw [hh.1 k h2 h3]; ring
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 2) (h 3) (h 0) (h 1) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r2) (by unfold row P D at *; linear_combination r3)
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r1)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 1) (h 3) (h 0) (h 2) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r3)
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r2)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 1) (h 2) (h 0) (h 3) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r2)
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r3)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 2) (h 3) (h 1) (h 0) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r2) (by unfold row P D at *; linear_combination r3)
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r0)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · exact absurd rfl hij
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 0) (h 3) (h 1) (h 2) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r3)
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r2)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 0) (h 2) (h 1) (h 3) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r2)
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r3)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 1) (h 3) (h 2) (h 0) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r3)
        (by unfold row P D at *; linear_combination r2) (by unfold row P D at *; linear_combination r0)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 0) (h 3) (h 2) (h 1) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r3)
        (by unfold row P D at *; linear_combination r2) (by unfold row P D at *; linear_combination r1)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · exact absurd rfl hij
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 0) (h 1) (h 2) (h 3) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r1)
        (by unfold row P D at *; linear_combination r2) (by unfold row P D at *; linear_combination r3)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 1) (h 2) (h 3) (h 0) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r2)
        (by unfold row P D at *; linear_combination r3) (by unfold row P D at *; linear_combination r0)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 0) (h 2) (h 3) (h 1) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r2)
        (by unfold row P D at *; linear_combination r3) (by unfold row P D at *; linear_combination r1)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node2 l c (c * a) (h 0) (h 1) (h 3) (h 2) hl h12 h16 hc hca hP
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r1)
        (by unfold row P D at *; linear_combination r3) (by unfold row P D at *; linear_combination r2)
      exact ⟨by intro k k1 k2; fin_cases k <;> simp_all, u3⟩
    · exact absurd rfl hij
  · suffices hh : ∀ k, k ≠ i → ∀ k', k' ≠ i → h k = h k' ∧ h i = b * h k by
      obtain ⟨k0, hk0⟩ : ∃ k : Fin 4, k ≠ i := exists_ne i
      refine ⟨h k0 / c, ?_⟩
      funext k
      simp only [w, Pi.smul_apply, smul_eq_mul]
      split_ifs with h2
      · rw [h2, (hh k0 hk0 k0 hk0).2]; field_simp
      · rw [(hh k h2 k0 hk0).1]; field_simp
    fin_cases i
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node1 l b c (h 0) (h 1) (h 2) (h 3) hb h12 h16 hc
        (by unfold row P D at *; linear_combination r0) (by unfold row P D at *; linear_combination r1)
        (by unfold row P D at *; linear_combination r2) (by unfold row P D at *; linear_combination r3)
      intro k k1 k' k2
      fin_cases k <;> fin_cases k' <;> simp_all
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node1 l b c (h 1) (h 0) (h 2) (h 3) hb h12 h16 hc
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r0)
        (by unfold row P D at *; linear_combination r2) (by unfold row P D at *; linear_combination r3)
      intro k k1 k' k2
      fin_cases k <;> fin_cases k' <;> simp_all
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node1 l b c (h 2) (h 0) (h 1) (h 3) hb h12 h16 hc
        (by unfold row P D at *; linear_combination r2) (by unfold row P D at *; linear_combination r0)
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r3)
      intro k k1 k' k2
      fin_cases k <;> fin_cases k' <;> simp_all
    · simp [w] at r0 r1 r2 r3
      obtain ⟨u1, u2, u3⟩ := node1 l b c (h 3) (h 0) (h 1) (h 2) hb h12 h16 hc
        (by unfold row P D at *; linear_combination r3) (by unfold row P D at *; linear_combination r0)
        (by unfold row P D at *; linear_combination r1) (by unfold row P D at *; linear_combination r2)
      intro k k1 k' k2
      fin_cases k <;> fin_cases k' <;> simp_all

end Y4K

theorem OMA.solution : type_of% @OMA.S_mo_408674_c2.main := by
  refine ⟨by simp [OMA.S_mo_408674_c2.quartic], fun l hl h12 h16 => ?_⟩
  have h12 : 1 + 12 * l ≠ 0 := fun h => h12 (by linear_combination h / 12)
  have h16 : 1 + 16 * l ≠ 0 := fun h => h16 (by linear_combination h / 16)
  obtain ⟨a, b, ha, hb, ha0, ha1, hb0, hb1⟩ := Y4K.exists_ab l hl h12 h16
  constructor
  · let f : Y4K.T → Projectivization ℂ (Fin 4 → ℂ) := fun s => .mk ℂ (Y4K.w a b s) (Y4K.w_ne a b s)
    have hf : Function.Injective f := by
      intro s t h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
      exact Y4K.w_inj a b ha0 ha1 hb0 hb1 s t c hc
    have e : {p : Projectivization ℂ (Fin 4 → ℂ) | OMA.S_mo_408674_c2.IsSing l p.rep} = f '' Set.univ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.image_univ, Set.mem_range]
      constructor
      · intro hp
        obtain ⟨s, c, hs⟩ := Y4K.classify l a b hl h12 h16 ha hb _ hp
        refine ⟨s, ?_⟩
        rw [← p.mk_rep]
        refine ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, hs.symm⟩).symm
      · rintro ⟨s, rfl⟩
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (Y4K.w a b s) (Y4K.w_ne a b s)
        have := Y4K.sing_w l a b ha hb s c
        change OMA.S_mo_408674_c2.IsSing l (Projectivization.mk ℂ (Y4K.w a b s) _).rep
        rw [← hc]; exact this
    rw [e, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card]
    decide
  · intro v hv hs
    refine ⟨hs, fun h H => ?_⟩
    obtain ⟨s, c, hc⟩ := Y4K.classify l a b hl h12 h16 ha hb _ hs
    have hc0 : c ≠ 0 := by rintro rfl; exact hv (by rw [hc, zero_smul])
    subst hc
    exact Y4K.node l a b hl h12 h16 ha hb ha0 s c hc0 h H
