import OMAStatements.S_mo_176189_c2
import Mathlib

open OMA.S_mo_176189_c2

namespace W176189

/-- An integral Weierstrass curve from its five coefficients. -/
def wc (a b c e f : ℤ) : WeierstrassCurve ℤ := ⟨a, b, c, e, f⟩

lemma delta_wc (a b c e f : ℤ) : (wc a b c e f).Δ =
    -(a ^ 2 + 4 * b) ^ 2 * (a ^ 2 * f + 4 * b * f - a * c * e + b * c ^ 2 - e ^ 2)
      - 8 * (2 * e + a * c) ^ 3 - 27 * (c ^ 2 + 4 * f) ^ 2
      + 9 * (a ^ 2 + 4 * b) * (2 * e + a * c) * (c ^ 2 + 4 * f) := by
  simp only [wc, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma c4_wc (a b c e f : ℤ) : (wc a b c e f).c₄ =
    (a ^ 2 + 4 * b) ^ 2 - 24 * (2 * e + a * c) := by
  simp only [wc, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

/-- From `Δ = ± (-d) ^ 3`, every prime dividing `Δ` divides `d`. -/
lemma prime_dvd (D d : ℤ) (h : D = (-d) ^ 3 ∨ D = -(-d) ^ 3) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ D) : (p : ℤ) ∣ d := by
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h3 : (p : ℤ) ∣ (-d) ^ 3 := by
    rcases h with h | h
    · rwa [h] at hd
    · rw [h, dvd_neg] at hd; exact hd
  exact dvd_neg.mp (hp'.dvd_of_dvd_pow h3)

lemma build (d a b c e f : ℤ)
    (h1 : (wc a b c e f).Δ = (-d) ^ 3 ∨ (wc a b c e f).Δ = -(-d) ^ 3)
    (h2 : (wc a b c e f).c₄ ^ 3 = jCM d * (wc a b c e f).Δ) :
    ∃ W : WeierstrassCurve ℤ, (W.Δ = (-d) ^ 3 ∨ W.Δ = -(-d) ^ 3) ∧ W.c₄ ^ 3 = jCM d * W.Δ ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → (p : ℤ) ∣ d :=
  ⟨wc a b c e f, h1, h2, prime_dvd _ d h1⟩

end W176189

open W176189 in
theorem OMA.solution : type_of% @OMA.S_mo_176189_c2.main := by
  intro d hd
  simp only [heegner, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact build _ 0 0 1 0 0 (by right; rw [delta_wc]; norm_num)
      (by rw [delta_wc, c4_wc]; norm_num [jCM])
  · exact build _ 0 0 0 (-1) 0 (by left; rw [delta_wc]; norm_num)
      (by rw [delta_wc, c4_wc]; norm_num [jCM])
  · exact build _ 1 (-1) 0 (-2) (-1) (by right; rw [delta_wc]; norm_num)
      (by rw [delta_wc, c4_wc]; norm_num [jCM])
  · exact build _ 0 1 0 (-3) 1 (by left; rw [delta_wc]; norm_num)
      (by rw [delta_wc, c4_wc]; norm_num [jCM])
  · exact build _ 0 (-1) 1 (-7) 10 (by right; rw [delta_wc]; norm_num)
      (by rw [delta_wc, c4_wc]; norm_num [jCM])
  · exact build _ 0 0 1 (-38) 90 (by right; rw [delta_wc]; norm_num)
      (by rw [delta_wc, c4_wc]; norm_num [jCM])
  · exact build _ 0 0 1 (-860) 9707 (by right; rw [delta_wc]; norm_num)
      (by rw [delta_wc, c4_wc]; norm_num [jCM])
  · exact build _ 0 0 1 (-7370) 243528 (by right; rw [delta_wc]; norm_num)
      (by rw [delta_wc, c4_wc]; norm_num [jCM])
  · exact build _ 0 0 1 (-2174420) 1234136692 (by right; rw [delta_wc]; norm_num)
      (by rw [delta_wc, c4_wc]; norm_num [jCM])
