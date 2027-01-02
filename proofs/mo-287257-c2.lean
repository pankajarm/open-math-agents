import OMAStatements.S_mo_287257_c2
import Mathlib

namespace OMA.S_mo_287257_c2

theorem key (l : List H2) (h : ∀ x ∈ l, degree x = 0) :
    degree (c1 l) = 0 ∧ ∀ (N : ℤ) (y : H2), degree y = 0 →
      0 ≤ N ^ 2 * (2 * pair H (c2 l) - pair H (cup (c1 l) (c1 l)))
        + 2 * N * pair H (cup (c1 l) y) - l.length * pair H (cup y y) := by
  induction l with
  | nil => simp [c1, c2, degree, pair, cup]
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih fun z hz => h z (by simp [hz])
    have hx := h x (by simp)
    constructor
    · simp only [degree, pair, cup, H, c1, Prod.fst_add, Prod.snd_add] at *
      linarith
    · intro N y hy
      have h3 := h2 N y hy
      simp only [degree, pair, cup, H, c1, c2, Prod.fst_add, Prod.snd_add, List.length_cons] at *
      generalize (c1 l).1 = s1 at *
      generalize (c1 l).2.1 = s2 at *
      generalize (c1 l).2.2 = s3 at *
      push_cast
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      simp only at *
      obtain rfl : x3 = -x1 - x2 := by linarith
      obtain rfl : y3 = -y1 - y2 := by linarith
      nlinarith [sq_nonneg (N * x1 - y1), sq_nonneg (N * x2 - y2),
        sq_nonneg (N * x1 + N * x2 - y1 - y2)]

theorem ineq {r : ℕ} (hr : 3 ≤ r) {l : List H2} (h : Split r l) :
    pair H (cup (c1 l) (c1 l)) ≤ 0 ∧
      0 ≤ 2 * r * pair H (c2 l) - (r - 1) * pair H (cup (c1 l) (c1 l)) := by
  obtain ⟨h0, h1⟩ := key l h.2
  have h2 := h1 r (c1 l) h0
  rw [h.1] at h2
  constructor
  · simp only [degree, pair, cup, H] at *
    generalize (c1 l).1 = s1 at *
    generalize (c1 l).2.1 = s2 at *
    generalize (c1 l).2.2 = s3 at *
    have : s3 = -s1 - s2 := by linarith
    subst this
    nlinarith [sq_nonneg s1, sq_nonneg s2, sq_nonneg (s1 + s2)]
  · have hr0 : (0 : ℤ) < r := by omega
    refine nonneg_of_mul_nonneg_right (a := (r : ℤ)) ?_ hr0
    linarith

theorem rep0 (n : ℕ) : c1 (List.replicate n 0) = 0 ∧ c2 (List.replicate n 0) = 0 ∧ c3 (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [c1, c2, c3]
  | succ n ih => simp [List.replicate_succ, c1, c2, c3, ih, cup, pair]

theorem repx (x : H2) (n : ℕ) : c1 (List.replicate n x) = (n * x.1, n * x.2.1, n * x.2.2) ∧
    2 * pair H (c2 (List.replicate n x)) = n * (n - 1) * pair H (cup x x) := by
  induction n with
  | zero => exact ⟨by simp [c1]; rfl, by simp [c2, pair]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.replicate_succ, c1, c2, h1]
    constructor
    · ext <;> simp <;> ring
    · simp only [pair, cup, H, Prod.fst_add, Prod.snd_add] at *
      push_cast
      linarith

theorem cubic {A B K : ℝ} (h : ∀ n : ℤ, 0 ≤ A * (n : ℝ) ^ 3 + B * (n : ℝ) ^ 2 + K) : A = 0 := by
  by_contra hA
  have hp : 0 < |A| := abs_pos.2 hA
  obtain ⟨N, hN⟩ := exists_nat_gt ((|B| + |K|) / |A|)
  rw [div_lt_iff₀ hp] at hN
  have hN1 : (1 : ℝ) ≤ N + 1 := by linarith [N.cast_nonneg (α := ℝ)]
  have hM : |B| + |K| < (N + 1 : ℝ) * |A| := by linarith
  have h1 := h (N + 1)
  have h2 := h (-(N + 1))
  push_cast at h1 h2
  generalize (N + 1 : ℝ) = M at *
  have hM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith
  have h3 : |A| * M ^ 3 ≤ B * M ^ 2 + K := by
    rcases abs_cases A with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  have h4 := mul_lt_mul_of_pos_right hM (show 0 < M ^ 2 by linarith)
  have h5 : B * M ^ 2 ≤ |B| * M ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith)
  have h6 : K ≤ |K| * M ^ 2 := by nlinarith [le_abs_self K, abs_nonneg K]
  nlinarith

theorem quad {B K : ℝ} (h : ∀ n : ℤ, 0 ≤ B * (n : ℝ) ^ 2 + K) : 0 ≤ B := by
  by_contra hB
  obtain ⟨N, hN⟩ := exists_nat_gt (K / (-B))
  rw [div_lt_iff₀ (by linarith)] at hN
  have h1 := h (N + 1)
  push_cast at h1
  have hN0 := N.cast_nonneg (α := ℝ)
  have h2 : (N : ℝ) * -B ≤ (N + 1) ^ 2 * -B := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  linarith

/-- The test class. -/
def tx (n : ℤ) : H2 := (n, n, -2 * n)

theorem tx_deg (n : ℤ) : degree (tx n) = 0 := by simp [degree, pair, cup, tx, H]; ring

theorem split3 {r : ℕ} (hr : 3 ≤ r) (x y z : H2) (hx : degree x = 0) (hy : degree y = 0) (hz : degree z = 0) :
    Split r (x :: y :: z :: List.replicate (r - 3) 0) := by
  refine ⟨by simp; omega, fun w hw => ?_⟩
  simp only [List.mem_cons, List.mem_replicate] at hw
  rcases hw with rfl | rfl | rfl | ⟨_, rfl⟩
  · exact hx
  · exact hy
  · exact hz
  · simp [degree, pair]


theorem aux :
    ∀ r : ℕ, 3 ≤ r →
      (∀ l, Split r l →
        pair H (cup (c1 l) (c1 l)) ≤ 0 ∧
        0 ≤ 2 * r * pair H (c2 l) - (r - 1) * pair H (cup (c1 l) (c1 l))) ∧
      ∀ a b c d e k : ℝ,
        (∀ l, Split r l →
          0 ≤ a * c3 l + b * pair (c1 l) (c2 l) + c * pair (c1 l) (cup (c1 l) (c1 l)) +
            d * pair H (c2 l) + e * pair H (cup (c1 l) (c1 l)) + k) ↔
        a = 0 ∧ b = 0 ∧ c = 0 ∧ 0 ≤ k ∧
          ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ d = s * (2 * r) ∧ e = - s * (r - 1) - t := by
  intro r hr
  refine ⟨fun l hl => ineq hr hl, fun a b c d e k => ⟨fun h => ?_, ?_⟩⟩
  · have z0 : degree 0 = 0 := by simp [degree, pair]
    obtain ⟨z1, z2, z3⟩ := rep0 (r - 3)
    have hc : c = 0 := by
      have : -12 * c = 0 := cubic (A := -12 * c) (B := -6 * e) (K := k) fun n => by
        have := h _ (split3 hr (tx n) 0 0 (tx_deg n) z0 z0)
        simp only [c1, c2, c3, z1, z2, z3] at this
        simp [pair, cup, tx, H] at this
        linarith
      linarith
    have hb : b = 0 := by
      have : -24 * b = 0 := cubic (A := -24 * b) (B := -6 * d - 24 * e) (K := k) fun n => by
        have := h _ (split3 hr (tx n) (tx n) 0 (tx_deg n) (tx_deg n) z0)
        simp only [c1, c2, c3, z1, z2, z3] at this
        simp [pair, cup, tx, H, hc] at this
        linarith
      linarith
    have ha : a = 0 := by
      have : -12 * a = 0 := cubic (A := -12 * a) (B := -18 * d - 54 * e) (K := k) fun n => by
        have := h _ (split3 hr (tx n) (tx n) (tx n) (tx_deg n) (tx_deg n) (tx_deg n))
        simp only [c1, c2, c3, z1, z2, z3] at this
        simp [pair, cup, tx, H, hc, hb] at this
        linarith
      linarith
    subst ha hb hc
    have hk : 0 ≤ k := by
      have := h _ (split3 hr 0 0 0 z0 z0 z0)
      simp only [c1, c2, c3, z1, z2, z3] at this
      simpa [pair, cup] using this
    have hd : 0 ≤ 6 * d := quad (K := k) fun n => by
      have := h _ (split3 hr (tx n) (tx (-n)) 0 (tx_deg _) (tx_deg _) z0)
      simp only [c1, c2, c3, z1, z2, z3] at this
      simp [pair, cup, tx, H] at this
      linarith
    have he : 0 ≤ -3 * r * (r - 1) * d - 6 * r ^ 2 * e := quad (K := k) fun n => by
      have := h (List.replicate r (tx n)) ⟨by simp, fun x hx => by rw [List.eq_of_mem_replicate hx]; exact tx_deg n⟩
      obtain ⟨e1, e2⟩ := repx (tx n) r
      have e3 : (2 : ℝ) * pair H (c2 (List.replicate r (tx n))) = r * (r - 1) * (-6 * n ^ 2) := by
        have : pair H (cup (tx n) (tx n)) = -6 * n ^ 2 := by simp [pair, cup, tx, H]; ring
        rw [this] at e2
        exact_mod_cast e2
      have e4 : (pair H (cup (c1 (List.replicate r (tx n))) (c1 (List.replicate r (tx n)))) : ℝ) = r ^ 2 * (-6 * n ^ 2) := by
        rw [e1]; simp [pair, cup, tx, H]; ring
      rw [e4] at this
      have e5 : (pair H (c2 (List.replicate r (tx n))) : ℝ) = r * (r - 1) * (-3 * n ^ 2) := by linarith
      rw [e5] at this
      linarith
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hd' : 0 ≤ d := by linarith
    refine ⟨rfl, rfl, rfl, hk, d / (2 * r), -e - d / (2 * r) * (r - 1), by positivity, ?_, by field_simp, by ring⟩
    have : -e - d / (2 * r) * (r - 1) = (-3 * r * (r - 1) * d - 6 * r ^ 2 * e) / (6 * r ^ 2) := by field_simp; ring
    rw [this]; positivity
  · rintro ⟨rfl, rfl, rfl, hk, s, t, hs, ht, rfl, rfl⟩ l hl
    obtain ⟨h1, h2⟩ := ineq hr hl
    have h1' : (pair H (cup (c1 l) (c1 l)) : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ 2 * r * pair H (c2 l) - (r - 1) * pair H (cup (c1 l) (c1 l)) := by exact_mod_cast h2
    have h3 := mul_nonneg hs h2'
    have h4 := mul_nonneg ht (neg_nonneg.2 h1')
    linarith

end OMA.S_mo_287257_c2

theorem OMA.solution : type_of% @OMA.S_mo_287257_c2.main := @OMA.S_mo_287257_c2.aux
