import OMAStatements.S_mo_477903
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212w8C

open OMA.S_mo_477903

def D0 (p : ℂ × ℂ × ℂ) : ℂ := p.1 + p.2.1 + p.2.2
def D1 (ω : ℂ) (p : ℂ × ℂ × ℂ) : ℂ := p.1 + ω * p.2.1 + ω ^ 2 * p.2.2
def D2 (ω : ℂ) (p : ℂ × ℂ × ℂ) : ℂ := p.1 + ω ^ 2 * p.2.1 + ω * p.2.2

lemma qm_eq (ω : ℂ) (p : ℂ × ℂ × ℂ) :
    quotientMap ω p = (D1 ω p ^ 3, D2 ω p ^ 3, D1 ω p * D2 ω p, D0 p) := rfl

lemma inj (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (p q : ℂ × ℂ × ℂ) (h0 : D0 p = D0 q)
    (h1 : D1 ω p = D1 ω q) (h2 : D2 ω p = D2 ω q) : p = q := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  simp only [D0, D1, D2] at h0 h1 h2
  have e1 : ∀ a b c : ℂ, 3 * a = (a + b + c) + (a + ω * b + ω ^ 2 * c) + (a + ω ^ 2 * b + ω * c) :=
    fun a b c => by linear_combination (-b - c) * hω
  have e2 : ∀ a b c : ℂ, 3 * b = (a + b + c) + ω ^ 2 * (a + ω * b + ω ^ 2 * c) +
      ω * (a + ω ^ 2 * b + ω * c) :=
    fun a b c => by linear_combination (-a - 2*b*ω + 2*b - c*ω^2 + c*ω - c) * hω
  have e3 : ∀ a b c : ℂ, 3 * c = (a + b + c) + ω * (a + ω * b + ω ^ 2 * c) +
      ω ^ 2 * (a + ω ^ 2 * b + ω * c) :=
    fun a b c => by linear_combination (-a - b*ω^2 + b*ω - b - 2*c*ω + 2*c) * hω
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  have ha : a = a' := mul_left_cancel₀ h3 (by rw [e1 a b c, e1 a' b' c', h0, h1, h2])
  have hb : b = b' := mul_left_cancel₀ h3 (by rw [e2 a b c, e2 a' b' c', h0, h1, h2])
  have hc : c = c' := mul_left_cancel₀ h3 (by rw [e3 a b c, e3 a' b' c', h0, h1, h2])
  rw [ha, hb, hc]

lemma sh0 (p : ℂ × ℂ × ℂ) : D0 (cycShift p) = D0 p := by
  simp only [D0, cycShift]; ring

lemma sh1 (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (p : ℂ × ℂ × ℂ) :
    D1 ω (cycShift p) = ω ^ 2 * D1 ω p := by
  simp only [D1, cycShift]
  linear_combination (-(p.2.1 + p.2.2 * ω) * (ω - 1)) * hω

lemma sh2 (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (p : ℂ × ℂ × ℂ) :
    D2 ω (cycShift p) = ω * D2 ω p := by
  simp only [D2, cycShift]
  linear_combination (-p.2.1 * (ω - 1)) * hω

lemma w3 (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

lemma cube (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (x y : ℂ) (h : x ^ 3 = y ^ 3) :
    x = y ∨ x = ω * y ∨ x = ω ^ 2 * y := by
  have : (x - y) * ((x - ω * y) * (x - ω ^ 2 * y)) = 0 := by
    linear_combination h - (y * (x - y) * (x - y * ω + y)) * hω
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linear_combination h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · right; left; linear_combination h2
  · right; right; linear_combination h2

lemma wne1 (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) : ω ≠ 1 := by
  rintro rfl; norm_num at hω

lemma w2ne1 (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 2 ≠ 1 := by
  intro h
  have : ω = -2 := by linear_combination hω - h
  subst this; norm_num at hω

lemma pairs (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) (a b a' b' : ℂ) (ha : a' ^ 3 = a ^ 3)
    (hb : b' ^ 3 = b ^ 3) (hab : a' * b' = a * b) :
    (a' = a ∧ b' = b) ∨ (a' = ω ^ 2 * a ∧ b' = ω * b) ∨ (a' = ω * a ∧ b' = ω ^ 2 * b) := by
  have h3 := w3 ω hω
  by_cases ha0 : a = 0
  · subst ha0
    have : a' = 0 := by
      have : a' ^ 3 = 0 := by rw [ha]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst this
    rcases cube ω hω b' b hb with h | h | h
    · left; simp [h]
    · right; left; simp [h]
    · right; right; simp [h]
  by_cases hb0 : b = 0
  · subst hb0
    have : b' = 0 := by
      have : b' ^ 3 = 0 := by rw [hb]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst this
    rcases cube ω hω a' a ha with h | h | h
    · left; simp [h]
    · right; right; simp [h]
    · right; left; simp [h]
  have hne : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have n1 := wne1 ω hω
  have n2 := w2ne1 ω hω
  have k1 : ω * (a * b) ≠ a * b := fun h => n1 (mul_right_cancel₀ hne (by rw [h, one_mul]))
  have k2 : ω ^ 2 * (a * b) ≠ a * b := fun h => n2 (mul_right_cancel₀ hne (by rw [h, one_mul]))
  rcases cube ω hω a' a ha with h | h | h <;> rcases cube ω hω b' b hb with g | g | g <;>
    rw [h, g] at hab
  · left; exact ⟨h, g⟩
  · exact absurd (by linear_combination hab) k1
  · exact absurd (by linear_combination hab) k2
  · exact absurd (by linear_combination hab) k1
  · exact absurd (by linear_combination hab) k2
  · right; right; exact ⟨h, g⟩
  · exact absurd (by linear_combination hab) k2
  · right; left; exact ⟨h, g⟩
  · exact absurd (by linear_combination hab - (a * b * ω) * h3) k1

end OMA.X212w8C

open OMA.S_mo_477903 OMA.X212w8C in
theorem OMA.solution : type_of% @OMA.S_mo_477903.main := by
  intro ω hω
  have h3 := w3 ω hω
  have inv : ∀ p, quotientMap ω (cycShift p) = quotientMap ω p := by
    intro p
    rw [qm_eq, qm_eq, sh0, sh1 ω hω, sh2 ω hω]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, trivial⟩
    · linear_combination (ω ^ 3 + 1) * (D1 ω p) ^ 3 * h3
    · linear_combination (D2 ω p) ^ 3 * h3
    · linear_combination (D1 ω p * D2 ω p) * h3
  refine ⟨inv, ?_, ?_⟩
  · intro x y z w
    constructor
    · rintro ⟨p, hp⟩
      rw [qm_eq] at hp
      simp only [Prod.mk.injEq] at hp
      obtain ⟨h1, h2, h3', -⟩ := hp
      rw [← h1, ← h2, ← h3']; ring
    · intro hxyz
      have key : ∃ u1 u2 : ℂ, u1 ^ 3 = x ∧ u2 ^ 3 = y ∧ u1 * u2 = z := by
        by_cases hx : x = 0
        · subst hx
          have hz : z = 0 := by
            have : z ^ 3 = 0 := by rw [← hxyz]; ring
            exact pow_eq_zero_iff (by norm_num) |>.mp this
          obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq y (by norm_num : 0 < 3)
          exact ⟨0, v, by ring, hv, by rw [hz]; ring⟩
        · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 3)
          have hu0 : u ≠ 0 := by rintro rfl; apply hx; rw [← hu]; ring
          refine ⟨u, z / u, hu, ?_, ?_⟩
          · rw [div_pow, ← hxyz, hu]; field_simp
          · field_simp
      obtain ⟨u1, u2, e1, e2, e3⟩ := key
      refine ⟨((w + u1 + u2) / 3, (w + ω ^ 2 * u1 + ω * u2) / 3, (w + ω * u1 + ω ^ 2 * u2) / 3), ?_⟩
      have f0 : D0 ((w + u1 + u2) / 3, (w + ω ^ 2 * u1 + ω * u2) / 3,
          (w + ω * u1 + ω ^ 2 * u2) / 3) = w := by
        simp only [D0]; linear_combination ((u1 + u2) / 3) * hω
      have f1 : D1 ω ((w + u1 + u2) / 3, (w + ω ^ 2 * u1 + ω * u2) / 3,
          (w + ω * u1 + ω ^ 2 * u2) / 3) = u1 := by
        simp only [D1]
        linear_combination ((w + 2*u1*ω - 2*u1 + u2*ω^2 - u2*ω + u2)/3) * hω
      have f2 : D2 ω ((w + u1 + u2) / 3, (w + ω ^ 2 * u1 + ω * u2) / 3,
          (w + ω * u1 + ω ^ 2 * u2) / 3) = u2 := by
        simp only [D2]
        linear_combination ((w + u1*ω^2 - u1*ω + u1 + 2*u2*ω - 2*u2)/3) * hω
      rw [qm_eq, f0, f1, f2, e1, e2, e3]
  · intro p q
    constructor
    · intro h
      rw [qm_eq, qm_eq] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨ha, hb, hab, h0⟩ := h
      rcases pairs ω hω (D1 ω p) (D2 ω p) (D1 ω q) (D2 ω q) ha.symm hb.symm hab.symm with
        ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩
      · left; exact (inj ω hω p q h0 g1.symm g2.symm).symm
      · right; left
        refine (inj ω hω _ _ ?_ ?_ ?_).symm
        · rw [sh0, h0]
        · rw [sh1 ω hω, g1]
        · rw [sh2 ω hω, g2]
      · right; right
        refine (inj ω hω _ _ ?_ ?_ ?_).symm
        · rw [sh0, sh0, h0]
        · rw [sh1 ω hω, sh1 ω hω, g1]; linear_combination (D1 ω p * ω) * h3
        · rw [sh2 ω hω, sh2 ω hω, g2]; ring
    · rintro (rfl | rfl | rfl)
      · rfl
      · exact (inv p).symm
      · rw [inv, inv]
