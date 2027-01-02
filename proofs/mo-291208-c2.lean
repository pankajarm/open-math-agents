import OMAStatements.S_mo_291208_c2
import Mathlib

namespace P291208c2
open OMA.S_mo_291208_c2

/-- If both `m` and `m'` are at distance at most one half from `u` and differ, then `u` is a half-integer. -/
lemma half {u : ℝ} {m m' : ℤ} (h : m ≠ m') (h1 : |u - m| ≤ 1 / 2) (h2 : |u - m'| ≤ 1 / 2) :
    ∃ k : ℤ, u = k + 1 / 2 := by
  rw [abs_le] at h1 h2
  rcases lt_or_gt_of_ne h with h | h
  · have h3 : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
    exact ⟨m, by linarith [h1.2, h2.1]⟩
  · have h3 : (m' : ℝ) + 1 ≤ m := by exact_mod_cast h
    exact ⟨m', by linarith [h1.1, h2.2]⟩

/-- A lattice coordinate that minimises the distance is within one half. -/
lemma near {a u : ℝ} {m : ℤ} (ha : 0 < a)
    (h1 : (a * (u - m)) ^ 2 ≤ (a * (u - (m + 1))) ^ 2)
    (h2 : (a * (u - m)) ^ 2 ≤ (a * (u - (m - 1))) ^ 2) : |u - m| ≤ 1 / 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  rw [mul_pow, mul_pow] at h1 h2
  have h1 := le_of_mul_le_mul_left h1 ha2
  have h2 := le_of_mul_le_mul_left h2 ha2
  rw [abs_le]
  constructor <;> nlinarith

lemma half_sq (k : ℤ) : (1 / 2 : ℝ) ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
  have h : (0 : ℤ) ≤ k * (k + 1) := by
    rcases le_or_gt 0 k with h | h
    · positivity
    · nlinarith
  have h' : (0 : ℝ) ≤ k * (k + 1) := by exact_mod_cast h
  nlinarith

lemma corners_lattice (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    corners (lattice a b x y) = lattice a b (x + a / 2) (y + b / 2) := by
  ext v
  constructor
  · rintro ⟨_, ⟨m₁, n₁, rfl⟩, _, ⟨m₂, n₂, rfl⟩, _, ⟨m₃, n₃, rfl⟩, h12, h13, h23, e2, e3, hmin⟩
    obtain ⟨u, hu⟩ : ∃ u, v.1 = x + a * u := ⟨(v.1 - x) / a, by field_simp; ring⟩
    obtain ⟨w, hw⟩ : ∃ w, v.2 = y + b * w := ⟨(v.2 - y) / b, by field_simp; ring⟩
    have hd : ∀ m n : ℤ, sqd v (x + a * m, y + b * n) = (a * (u - m)) ^ 2 + (b * (w - n)) ^ 2 := by
      intro m n
      simp only [sqd, hu, hw]
      ring
    have hnear : ∀ m n : ℤ, (∀ m' n' : ℤ, sqd v (x + a * m, y + b * n) ≤ sqd v (x + a * m', y + b * n')) →
        |u - m| ≤ 1 / 2 ∧ |w - n| ≤ 1 / 2 := by
      intro m n h
      have h1 := h (m + 1) n
      have h2 := h (m - 1) n
      have h3 := h m (n + 1)
      have h4 := h m (n - 1)
      simp only [hd] at h1 h2 h3 h4
      push_cast at h1 h2 h3 h4
      exact ⟨near ha (by linarith) (by linarith), near hb (by linarith) (by linarith)⟩
    have k1 := hnear m₁ n₁ fun m' n' => hmin _ ⟨m', n', rfl⟩
    have k2 := hnear m₂ n₂ fun m' n' => e2 ▸ hmin _ ⟨m', n', rfl⟩
    have k3 := hnear m₃ n₃ fun m' n' => e3 ▸ hmin _ ⟨m', n', rfl⟩
    have ne : ∀ {m n m' n' : ℤ}, ((x + a * m, y + b * n) : ℝ × ℝ) ≠ (x + a * m', y + b * n') →
        m = m' → n = n' → False := by
      rintro m n _ _ h rfl rfl
      exact h rfl
    -- three integers within one half of a real number cannot be pairwise different
    have pig : ∀ {t : ℝ} {i j l : ℤ}, |t - i| ≤ 1 / 2 → |t - j| ≤ 1 / 2 → |t - l| ≤ 1 / 2 →
        i = j ∨ i = l ∨ j = l := by
      intro t i j l h1 h2 h3
      rw [abs_le] at h1 h2 h3
      have b1 : (i : ℝ) - j ≤ 1 := by linarith [h1.1, h2.2]
      have b2 : (j : ℝ) - i ≤ 1 := by linarith [h2.1, h1.2]
      have b3 : (i : ℝ) - l ≤ 1 := by linarith [h1.1, h3.2]
      have b4 : (l : ℝ) - i ≤ 1 := by linarith [h3.1, h1.2]
      have b5 : (j : ℝ) - l ≤ 1 := by linarith [h2.1, h3.2]
      have b6 : (l : ℝ) - j ≤ 1 := by linarith [h3.1, h2.2]
      have b1 : i - j ≤ 1 := by exact_mod_cast b1
      have b2 : j - i ≤ 1 := by exact_mod_cast b2
      have b3 : i - l ≤ 1 := by exact_mod_cast b3
      have b4 : l - i ≤ 1 := by exact_mod_cast b4
      have b5 : j - l ≤ 1 := by exact_mod_cast b5
      have b6 : l - j ≤ 1 := by exact_mod_cast b6
      omega
    have hm : ∃ k : ℤ, u = k + 1 / 2 := by
      by_cases h1 : m₁ = m₂
      · by_cases h2 : m₁ = m₃
        · rcases pig k1.2 k2.2 k3.2 with h | h | h
          · exact (ne h12 h1 h).elim
          · exact (ne h13 h2 h).elim
          · exact (ne h23 (h1 ▸ h2) h).elim
        · exact half h2 k1.1 k3.1
      · exact half h1 k1.1 k2.1
    have hn : ∃ k : ℤ, w = k + 1 / 2 := by
      by_cases h1 : n₁ = n₂
      · by_cases h2 : n₁ = n₃
        · rcases pig k1.1 k2.1 k3.1 with h | h | h
          · exact (ne h12 h h1).elim
          · exact (ne h13 h h2).elim
          · exact (ne h23 h (h1 ▸ h2)).elim
        · exact half h2 k1.2 k3.2
      · exact half h1 k1.2 k2.2
    obtain ⟨k, hk⟩ := hm
    obtain ⟨l, hl⟩ := hn
    refine ⟨k, l, Prod.ext ?_ ?_⟩
    · simp only [hu, hk]; ring
    · simp only [hw, hl]; ring
  · rintro ⟨m, n, rfl⟩
    have h1 : ((x + a * m, y + b * n) : ℝ × ℝ) ≠ (x + a * (m + 1 : ℤ), y + b * n) := by
      intro h
      have := congrArg Prod.fst h
      push_cast at this
      nlinarith
    have h2 : ((x + a * m, y + b * n) : ℝ × ℝ) ≠ (x + a * m, y + b * (n + 1 : ℤ)) := by
      intro h
      have := congrArg Prod.snd h
      push_cast at this
      nlinarith
    have h3 : ((x + a * (m + 1 : ℤ), y + b * n) : ℝ × ℝ) ≠ (x + a * m, y + b * (n + 1 : ℤ)) := by
      intro h
      have := congrArg Prod.fst h
      push_cast at this
      nlinarith
    refine ⟨_, ⟨m, n, rfl⟩, _, ⟨m + 1, n, rfl⟩, _, ⟨m, n + 1, rfl⟩, h1, h2, h3, ?_, ?_, ?_⟩
    · simp only [sqd]; push_cast; ring
    · simp only [sqd]; push_cast; ring
    · rintro _ ⟨m', n', rfl⟩
      have q1 := mul_le_mul_of_nonneg_left (half_sq (m - m')) (sq_nonneg a)
      have q2 := mul_le_mul_of_nonneg_left (half_sq (n - n')) (sq_nonneg b)
      push_cast at q1 q2
      simp only [sqd]
      nlinarith

lemma lattice_shift (a b x y : ℝ) : lattice a b (x + a / 2 + a / 2) (y + b / 2 + b / 2) = lattice a b x y := by
  ext v
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m + 1, n + 1, by push_cast; ext <;> simp only <;> ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m - 1, n - 1, by push_cast; ext <;> simp only <;> ring⟩

lemma sum_pos {s t : ℝ} (h : ¬ (s = 0 ∧ t = 0)) : 0 < s ^ 2 + t ^ 2 := by
  by_cases hs : s = 0
  · have ht : t ≠ 0 := fun ht => h ⟨hs, ht⟩
    positivity
  · positivity

/-- Three different points have at most one common equidistant point. -/
lemma centre_unique {p q r v w : ℝ × ℝ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : sqd v p = sqd v q) (h2 : sqd v p = sqd v r) (h3 : sqd w p = sqd w q) (h4 : sqd w p = sqd w r) :
    v = w := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨r1, r2⟩ := r
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  simp only [sqd] at h1 h2 h3 h4
  simp only [ne_eq, Prod.mk.injEq] at hpq hpr hqr ⊢
  have e1 : (v1 - w1) * (q1 - p1) + (v2 - w2) * (q2 - p2) = 0 := by linarith
  have e2 : (v1 - w1) * (r1 - p1) + (v2 - w2) * (r2 - p2) = 0 := by linarith
  set D := (q1 - p1) * (r2 - p2) - (q2 - p2) * (r1 - p1) with hD
  have d1 : (v1 - w1) * D = 0 := by rw [hD]; linear_combination (r2 - p2) * e1 - (q2 - p2) * e2
  have d2 : (v2 - w2) * D = 0 := by rw [hD]; linear_combination (q1 - p1) * e2 - (r1 - p1) * e1
  by_cases hD0 : D = 0
  · exfalso
    -- collinear points with a common equidistant point
    have f1 : (q1 - p1) ^ 2 + (q2 - p2) ^ 2 = 2 * ((v1 - p1) * (q1 - p1) + (v2 - p2) * (q2 - p2)) := by
      linear_combination (-1 : ℝ) * h1
    have f2 : (r1 - p1) ^ 2 + (r2 - p2) ^ 2 = 2 * ((v1 - p1) * (r1 - p1) + (v2 - p2) * (r2 - p2)) := by
      linear_combination (-1 : ℝ) * h2
    have hr : 0 < (r1 - p1) ^ 2 + (r2 - p2) ^ 2 := sum_pos fun ⟨a1, a2⟩ => hpr ⟨by linarith, by linarith⟩
    have hq : 0 < (q1 - p1) ^ 2 + (q2 - p2) ^ 2 := sum_pos fun ⟨a1, a2⟩ => hpq ⟨by linarith, by linarith⟩
    -- with `q - p = s (r - p)`, the two equations force `s = 1`
    obtain ⟨s, hs⟩ : ∃ s, s * ((r1 - p1) ^ 2 + (r2 - p2) ^ 2) =
        (q1 - p1) * (r1 - p1) + (q2 - p2) * (r2 - p2) := ⟨_, div_mul_cancel₀ _ hr.ne'⟩
    have s1 : q1 - p1 = s * (r1 - p1) := by
      apply mul_right_cancel₀ hr.ne'
      linear_combination (r2 - p2) * hD0 - (r1 - p1) * hs
    have s2 : q2 - p2 = s * (r2 - p2) := by
      apply mul_right_cancel₀ hr.ne'
      linear_combination (-(r1 - p1)) * hD0 - (r2 - p2) * hs
    rw [s1, s2] at f1 hq
    have g : s * (s - 1) * ((r1 - p1) ^ 2 + (r2 - p2) ^ 2) = 0 := by linear_combination f1 - s * f2
    rcases mul_eq_zero.mp g with g | g
    · rcases mul_eq_zero.mp g with g | g
      · rw [g] at hq; simp at hq
      · have : s = 1 := by linarith
        rw [this] at s1 s2
        exact hqr ⟨by linarith, by linarith⟩
    · exact hr.ne' g
  · constructor
    · linarith [(mul_eq_zero.mp d1).resolve_right hD0]
    · linarith [(mul_eq_zero.mp d2).resolve_right hD0]

lemma corners_small (P : Set (ℝ × ℝ)) (hP : P.Finite) (h3 : P.ncard ≤ 3) : corners (corners P) = ∅ := by
  classical
  have hsub : ∀ v ∈ corners P, ∀ w ∈ corners P, v = w := by
    rintro v ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr, e1, e2, -⟩ w ⟨p', hp', q', hq', r', hr', hpq', hpr', hqr', e1', e2', -⟩
    have hc : ({p, q, r} : Set (ℝ × ℝ)).ncard = 3 := Set.ncard_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, rfl⟩
    have hc' : ({p', q', r'} : Set (ℝ × ℝ)).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨p', q', r', hpq', hpr', hqr', rfl⟩
    have i1 : ({p, q, r} : Set (ℝ × ℝ)) = P := Set.eq_of_subset_of_ncard_le
      (by rintro z (rfl | rfl | rfl) <;> assumption) (by omega) hP
    have i2 : ({p', q', r'} : Set (ℝ × ℝ)) = P := Set.eq_of_subset_of_ncard_le
      (by rintro z (rfl | rfl | rfl) <;> assumption) (by omega) hP
    have all : ∀ z ∈ P, sqd w p' = sqd w z := by
      rw [← i2]
      rintro z (rfl | rfl | rfl)
      exacts [rfl, e1', e2']
    exact centre_unique hpq hpr hqr e1 e2 ((all p hp).symm.trans (all q hq)) ((all p hp).symm.trans (all r hr))
  rw [Set.eq_empty_iff_forall_notMem]
  rintro v ⟨p, hp, q, hq, r, hr, hpq, -⟩
  exact hpq (hsub p hp q hq)

lemma lattice_ne (a b x y : ℝ) (ha : 0 < a) :
    lattice a b (x + a / 2) (y + b / 2) ≠ lattice a b x y := by
  intro h
  have h1 : ((x, y) : ℝ × ℝ) ∈ lattice a b x y := ⟨0, 0, by simp⟩
  rw [← h] at h1
  obtain ⟨m, n, hmn⟩ := h1
  have h2 := congrArg Prod.fst hmn
  simp only at h2
  have h3 : a * (1 + 2 * (m : ℝ)) = 0 := by linarith
  have h4 := (mul_eq_zero.mp h3).resolve_left ha.ne'
  have h5 : (1 : ℤ) + 2 * m = 0 := by exact_mod_cast h4
  omega

end P291208c2

theorem OMA.solution : type_of% @OMA.S_mo_291208_c2.main := by
  refine ⟨fun a b x y ha hb => ⟨P291208c2.corners_lattice a b x y ha hb, ?_, P291208c2.lattice_ne a b x y ha⟩,
    P291208c2.corners_small⟩
  rw [P291208c2.corners_lattice a b _ _ ha hb, P291208c2.lattice_shift]
