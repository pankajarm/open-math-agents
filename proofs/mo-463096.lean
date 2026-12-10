import OMAStatements.S_mo_463096
import Mathlib

namespace OMA.W208

def E (a b c d : ℝ) : Prop := a * (2 + b ^ 2 + c ^ 2 + d ^ 2 + b ^ 2 * c ^ 2 * d ^ 2) = 2 * (b + c + d)

lemma E_swap {a b c d : ℝ} (h : E a b c d) : E a c b d := by
  unfold E at *; linear_combination h

lemma E_swap2 {a b c d : ℝ} (h : E a b c d) : E a b d c := by
  unfold E at *; linear_combination h

lemma pairrel {a b c d : ℝ} (_ha : 0 < a) (_hb : 0 < b) (h1 : E a b c d) (h2 : E b a c d)
    (hab : a ≠ b) : (a + b) * (2 + c ^ 2 + d ^ 2) = 2 * (c + d) := by
  unfold E at *
  have h : (a - b) * ((a + b) * (2 + c ^ 2 + d ^ 2) - 2 * (c + d)) = 0 := by
    linear_combination a * h1 - b * h2
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (sub_eq_zero.1 h) hab
  · linarith

lemma match2 {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : E a b c d) (h2 : E b a c d) (h3 : E c d a b) (h4 : E d c a b) : a = b ∨ c = d := by
  by_contra hne
  push Not at hne
  have p1 := pairrel ha hb h1 h2 hne.1
  have p2 := pairrel hc hd h3 h4 hne.2
  have hab : 0 < a + b := by positivity
  have hcd : 0 < c + d := by positivity
  have : (a + b) * (c + d) * ((2 + c ^ 2 + d ^ 2) * (2 + a ^ 2 + b ^ 2)) =
      (a + b) * (c + d) * 4 := by
    linear_combination ((c + d) * (2 + a ^ 2 + b ^ 2)) * p1 + (2 * (c + d)) * p2
  have h5 := mul_left_cancel₀ (by positivity) this
  nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d, mul_pos ha hc]

lemma three {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : E a a a b) (h4 : E b a a a) :
    a = 1 ∧ b = 1 := by
  by_cases hab : a = b
  · subst hab
    unfold E at h4
    have h : (a ^ 2 - 1) * (a ^ 4 + a ^ 2 + 4) = 0 := by
      have : a * ((a ^ 2 - 1) * (a ^ 4 + a ^ 2 + 4)) = 0 := by linear_combination h4
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    rcases mul_eq_zero.1 h with h | h
    · have : (a - 1) * (a + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
  · exfalso
    have hE : E a b a a := by unfold E at *; linear_combination h1
    have p := pairrel ha hb hE (by unfold E at *; linear_combination h4) hab
    unfold E at h4
    have hb' : b * (1 + a ^ 2) = a * (1 - a ^ 2) := by linear_combination p / 2
    have : a * ((1 - a ^ 2) * (2 + 3 * a ^ 2 + a ^ 6) - 6 * (1 + a ^ 2)) = 0 := by
      linear_combination (1 + a ^ 2) * h4 - (2 + 3 * a ^ 2 + a ^ 6) * hb'
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith [sq_nonneg a, sq_nonneg (a ^ 2), sq_nonneg (a ^ 3), sq_nonneg (a ^ 2 - a),
        pow_pos ha 2, pow_pos ha 4, pow_pos ha 6, sq_nonneg (a ^ 4 - a ^ 2)]

lemma core {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : E a b c d) (h2 : E b a c d) (h3 : E c a b d) (h4 : E d a b c) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  have m1 : a = b ∨ c = d := match2 ha hb hc hd h1 h2
    (by unfold E at *; linear_combination h3) (by unfold E at *; linear_combination h4)
  have m2 : a = c ∨ b = d := match2 ha hc hb hd (E_swap h1)
    (by unfold E at *; linear_combination h3) (by unfold E at *; linear_combination h2)
    (by unfold E at *; linear_combination h4)
  have m3 : a = d ∨ b = c := match2 ha hd hb hc (by unfold E at *; linear_combination h1)
    (by unfold E at *; linear_combination h4) (by unfold E at *; linear_combination h2)
    (by unfold E at *; linear_combination h3)
  -- triple cases
  have tabc : a = b → b = c → a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
    intro e1 e2; subst e1; subst e2
    obtain ⟨x, y⟩ := three ha hd (by unfold E at *; linear_combination h1) h4
    exact ⟨x, x, x, y⟩
  have tabd : a = b → b = d → a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
    intro e1 e2; subst e1; subst e2
    obtain ⟨x, y⟩ := three ha hc (by unfold E at *; linear_combination h1)
      (by unfold E at *; linear_combination h3)
    exact ⟨x, x, y, x⟩
  have tacd : a = c → c = d → a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
    intro e1 e2; subst e1; subst e2
    obtain ⟨x, y⟩ := three ha hb (by unfold E at *; linear_combination h1)
      (by unfold E at *; linear_combination h2)
    exact ⟨x, y, x, x⟩
  have tbcd : b = c → c = d → a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
    intro e1 e2; subst e1; subst e2
    obtain ⟨x, y⟩ := three hb ha (by unfold E at *; linear_combination h2)
      (by unfold E at *; linear_combination h1)
    exact ⟨y, x, x, x⟩
  rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2 <;> rcases m3 with e3 | e3
  · exact tabc e1 (e1 ▸ e2 ▸ rfl)
  · exact tabc e1 (e1 ▸ e2 ▸ rfl)
  · exact tabd e1 e2
  · exact tabd e1 e2
  · exact tacd e2 e1
  · exact tacd e2 e1
  · exact tacd (e3 ▸ e1 ▸ rfl) e1
  · exact tbcd e3 e1

lemma sq_sqrt_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.sqrt (a ^ 2 * b ^ 2) = a * b := by
  rw [← mul_pow, Real.sqrt_sq (by positivity)]

end OMA.W208

open OMA.W208 in
theorem OMA.solution : type_of% @OMA.S_mo_463096.main := by
  intro x₁ x₂ x₃ x₄ h1 h2 h3 h4
  obtain ⟨a, ha, rfl⟩ : ∃ y, 0 < y ∧ x₁ = y ^ 2 :=
    ⟨Real.sqrt x₁, Real.sqrt_pos.2 h1, (Real.sq_sqrt h1.le).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ y, 0 < y ∧ x₂ = y ^ 2 :=
    ⟨Real.sqrt x₂, Real.sqrt_pos.2 h2, (Real.sq_sqrt h2.le).symm⟩
  obtain ⟨c, hc, rfl⟩ : ∃ y, 0 < y ∧ x₃ = y ^ 2 :=
    ⟨Real.sqrt x₃, Real.sqrt_pos.2 h3, (Real.sq_sqrt h3.le).symm⟩
  obtain ⟨d, hd, rfl⟩ : ∃ y, 0 < y ∧ x₄ = y ^ 2 :=
    ⟨Real.sqrt x₄, Real.sqrt_pos.2 h4, (Real.sq_sqrt h4.le).symm⟩
  simp only [sq_sqrt_mul ha hb, sq_sqrt_mul ha hc, sq_sqrt_mul ha hd, sq_sqrt_mul hb hc,
    sq_sqrt_mul hb hd, sq_sqrt_mul hc hd]
  have ha' := ha.ne'; have hb' := hb.ne'; have hc' := hc.ne'; have hd' := hd.ne'
  constructor
  · rintro ⟨e1, e2, e3, e4⟩
    have k1 : E a b c d := by
      unfold E; field_simp at e1; linear_combination e1
    have k2 : E b a c d := by
      unfold E; field_simp at e2; linear_combination e2
    have k3 : E c a b d := by
      unfold E; field_simp at e3; linear_combination e3
    have k4 : E d a b c := by
      unfold E; field_simp at e4; linear_combination e4
    obtain ⟨r1, r2, r3, r4⟩ := core ha hb hc hd k1 k2 k3 k4
    subst r1 r2 r3 r4
    norm_num
  · rintro ⟨e1, e2, e3, e4⟩
    have : a = 1 := by nlinarith
    have : b = 1 := by nlinarith
    have : c = 1 := by nlinarith
    have : d = 1 := by nlinarith
    subst a b c d
    norm_num

