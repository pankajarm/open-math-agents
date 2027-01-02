import OMAStatements.S_oeis_a001653_c2

/-!
Proof of OMA.S_oeis_a001653_c2.main.
Credit: @pankajarm (corrected edition oeis-a001653-c2).
Markoff m = 2 Vieta-jumping proof in `markoff_char` adapted from parent proof of
oeis-a001653 on upstream main by @romechenko (PR 17116), @erenbati (PR 170187),
@adamwoodland-personal (PR 179909), and @green87945 (PR 212718) (parent statement
PR 11634 by @Dugongue).
-/

namespace OMA.P_oeis_a001653_c2

open OMA.S_oeis_a001653_c2

private def b : ℕ → ℤ
  | 0 => 1
  | 1 => 7
  | n + 2 => 6 * b (n + 1) - b n

private lemma ab_props (n : ℕ) :
    a (n + 1) = 3 * a n + 2 * b n ∧
    b (n + 1) = 4 * a n + 3 * b n ∧
    2 * (a n) ^ 2 - 1 = (b n) ^ 2 ∧
    0 < a n ∧ 0 < b n := by
  induction n with
  | zero =>
    simp [a, b]
  | succ n ih =>
    rcases ih with ⟨ha1, hb1, hpell, hapos, hbpos⟩
    have ha2 : a (n + 2) = 3 * a (n + 1) + 2 * b (n + 1) := by
      rw [a, ha1, hb1]; ring
    have hb2 : b (n + 2) = 4 * a (n + 1) + 3 * b (n + 1) := by
      rw [b, ha1, hb1]; ring
    have hpell2 : 2 * (a (n + 1)) ^ 2 - 1 = (b (n + 1)) ^ 2 := by
      rw [ha1, hb1]; linear_combination hpell
    exact ⟨ha2, hb2, hpell2, by linarith, by linarith⟩

private lemma a_strictMono : StrictMono a := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  rcases ab_props n with ⟨ha1, _, _, hapos, hbpos⟩
  linarith

private lemma pell_surj : ∀ k r : ℤ, 0 ≤ k → 0 ≤ r → 2 * k ^ 2 - 1 = r ^ 2 →
    ∃ n : ℕ, k = a n := by
  intro k r hk hr heq
  induction h : k.toNat using Nat.strongRecOn generalizing k r with
  | ind m ih =>
    have hk_ne0 : k ≠ 0 := by
      intro h0; rw [h0] at heq; nlinarith
    by_cases hk1 : k = 1
    · exact ⟨0, by simp [a, hk1]⟩
    · have hk2 : 2 ≤ k := by omega
      have hk_ne2 : k ≠ 2 := by
        intro h2
        rw [h2] at heq
        have hr2 : r ≤ 2 ∨ 3 ≤ r := by omega
        rcases hr2 with hle | hge <;> nlinarith
      have hk3 : 3 ≤ k := by omega
      have hkr : k < r := by nlinarith
      have h2r3k : 2 * r < 3 * k := by nlinarith
      have h4k3r : 4 * k < 3 * r := by nlinarith
      let k' : ℤ := 3 * k - 2 * r
      let r' : ℤ := 3 * r - 4 * k
      have hk'pos : 0 < k' := by dsimp [k']; linarith
      have hk'lt : k' < k := by dsimp [k']; linarith
      have hr'pos : 0 < r' := by dsimp [r']; linarith
      have heq' : 2 * k' ^ 2 - 1 = r' ^ 2 := by
        dsimp [k', r']; linear_combination heq
      have hlt : k'.toNat < m := by omega
      obtain ⟨n, hn⟩ := ih k'.toNat hlt k' r' (by linarith) (by linarith) heq' rfl
      rcases ab_props n with ⟨ha1, _, hpelln, _, hbnpos⟩
      have hr'eq : r' = b n := by
        have hsq : r' ^ 2 = (b n) ^ 2 := by rw [← heq', hn, hpelln]
        nlinarith
      refine ⟨n + 1, ?_⟩
      rw [ha1, ← hn, ← hr'eq]
      dsimp [k', r']
      ring

private lemma a_iff_isSquare (k : ℤ) :
    (0 ≤ k ∧ IsSquare (2 * k ^ 2 - 1)) ↔ ∃ n : ℕ, k = a n := by
  constructor
  · rintro ⟨hk, r, hr⟩
    have hsq : 2 * k ^ 2 - 1 = |r| ^ 2 := by rw [sq_abs, hr, sq]
    exact pell_surj k |r| hk (abs_nonneg r) hsq
  · rintro ⟨n, rfl⟩
    rcases ab_props n with ⟨_, _, hpell, hapos, _⟩
    exact ⟨by linarith, ⟨b n, by rw [← sq, hpell]⟩⟩

private lemma markoff_char :
    ∀ m₁ m₂ : ℤ, 0 < m₁ → m₁ < m₂ →
      (m₁ ^ 2 - 6 * m₁ * m₂ + m₂ ^ 2 = -4 ↔ ∃ n : ℕ, m₁ = a n ∧ m₂ = a (n + 1)) := by
  intro x y p q
  constructor
  · intro e
    induction' h : (y - 5 * x).toNat using Nat.strongRecOn with k f generalizing x y
    by_cases t : 6 * x - y < x
    · have hpos : 0 < 6 * x - y := by nlinarith
      obtain ⟨i, _, rfl⟩ := f _ (by omega) (6 * x - y) x hpos t (by linarith) rfl
      exact ⟨i + 1, rfl, by rw [a]; linarith⟩
    · use 0
      simp only [a]
      constructor <;> nlinarith
  · rintro ⟨n, rfl, rfl⟩
    clear p q
    induction n with
    | zero => simp [a]
    | succ n ih =>
      simp only [a] at ih ⊢
      nlinarith

private lemma sq_mod_four_ne_three (z : ℤ) : z ^ 2 % 4 ≠ 3 := by
  have h : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  have hmod : z ^ 2 % 4 = ((z % 4) * (z % 4)) % 4 := by
    rw [sq, Int.mul_emod]
  rw [hmod]
  rcases h with h | h | h | h <;> rw [h] <;> decide

private lemma markoff_gcd_one (m₁ m₂ : ℤ) (heq : m₁ ^ 2 - 6 * m₁ * m₂ + m₂ ^ 2 = -4) :
    Int.gcd m₁ m₂ = 1 := by
  set d : ℕ := Int.gcd m₁ m₂
  have hd1 : (d : ℤ) ∣ m₁ := Int.gcd_dvd_left m₁ m₂
  have hd2 : (d : ℤ) ∣ m₂ := Int.gcd_dvd_right m₁ m₂
  obtain ⟨u, hu⟩ := hd1
  obtain ⟨v, hv⟩ := hd2
  have hmul : ((d : ℤ) ^ 2) * (u ^ 2 - 6 * u * v + v ^ 2) = -4 := by
    rw [hu, hv] at heq
    linear_combination heq
  have hd_ne0 : d ≠ 0 := by
    intro h0
    simp [h0] at hmul
  have hd_le2 : d ≤ 2 := by
    by_contra hgt
    have h3 : (3 : ℤ) ≤ (d : ℤ) := by omega
    have h9 : (9 : ℤ) ≤ (d : ℤ) ^ 2 := by nlinarith
    have hq_ne0 : u ^ 2 - 6 * u * v + v ^ 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; omega
    have hq_abs : 1 ≤ |u ^ 2 - 6 * u * v + v ^ 2| := Int.one_le_abs hq_ne0
    have habs : ((d : ℤ) ^ 2) * |u ^ 2 - 6 * u * v + v ^ 2| = 4 := by
      have := congrArg abs hmul
      rw [abs_mul, abs_of_nonneg (sq_nonneg (d : ℤ))] at this
      simpa using this
    nlinarith
  have hd_ne2 : d ≠ 2 := by
    intro h2
    rw [h2] at hmul
    push_cast at hmul
    have h1 : u ^ 2 - 6 * u * v + v ^ 2 = -1 := by linarith
    have hsq : (u - 3 * v) ^ 2 = 8 * v ^ 2 - 1 := by linarith
    have hmod : (u - 3 * v) ^ 2 % 4 = 3 := by
      rw [hsq]
      omega
    exact sq_mod_four_ne_three (u - 3 * v) hmod
  omega

private lemma markoff_unique_two (m₁ m₂ : ℤ) (h1 : 0 < m₁) (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ 2) :
    m₁ ^ 2 + m₂ ^ 2 + 2 ^ 2 = 3 * m₁ * m₂ * 2 ↔ m₁ = 1 ∧ m₂ = 1 := by
  constructor
  · intro heq
    have hcases : (m₁ = 1 ∧ m₂ = 1) ∨ (m₁ = 1 ∧ m₂ = 2) ∨ (m₁ = 2 ∧ m₂ = 2) := by omega
    rcases hcases with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · norm_num at heq
    · norm_num at heq
  · rintro ⟨rfl, rfl⟩
    norm_num

private lemma gcd_sub_right (X Y : ℤ) : Int.gcd X Y = Int.gcd (Y - X) Y := by
  apply Nat.dvd_antisymm
  · exact Int.dvd_gcd (dvd_sub (Int.gcd_dvd_right X Y) (Int.gcd_dvd_left X Y))
      (Int.gcd_dvd_right X Y)
  · have hX : ((Int.gcd (Y - X) Y : ℕ) : ℤ) ∣ X := by
      have h1 := dvd_sub (Int.gcd_dvd_right (Y - X) Y) (Int.gcd_dvd_left (Y - X) Y)
      have h2 : Y - (Y - X) = X := by ring
      rwa [h2] at h1
    exact Int.dvd_gcd hX (Int.gcd_dvd_right (Y - X) Y)

private lemma lang_form_gcd_one (X Y : ℤ) (heq : X ^ 2 + 4 * X * Y - 4 * Y ^ 2 = -4) :
    Int.gcd X Y = 1 := by
  rw [gcd_sub_right]
  apply markoff_gcd_one (Y - X) Y
  linear_combination heq

private lemma lang_form_char (X Y : ℤ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (X ^ 2 + 4 * X * Y - 4 * Y ^ 2 = -4 ∧ Int.gcd X Y = 1) ↔
      (X = 0 ∧ Y = 1) ∨ ∃ n : ℕ, X = a (n + 1) - a n ∧ Y = a (n + 1) := by
  constructor
  · rintro ⟨heq, _⟩
    by_cases hX0 : X = 0
    · left
      rw [hX0] at heq
      exact ⟨hX0, by nlinarith⟩
    · right
      have hXpos : 0 < X := by omega
      have hXY : X < Y := by
        by_contra hle
        push Not at hle
        nlinarith
      have hmk : (Y - X) ^ 2 - 6 * (Y - X) * Y + Y ^ 2 = -4 := by
        linear_combination heq
      obtain ⟨n, hn1, hn2⟩ := (markoff_char (Y - X) Y (by linarith) (by linarith)).mp hmk
      exact ⟨n, by linarith, hn2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨n, rfl, rfl⟩)
    · exact ⟨by norm_num, by decide⟩
    · have ha_lt : a n < a (n + 1) := a_strictMono (Nat.lt_succ_self n)
      have ha_pos : 0 < a n := (ab_props n).2.2.2.1
      have hmk : (a n) ^ 2 - 6 * a n * a (n + 1) + (a (n + 1)) ^ 2 = -4 :=
        (markoff_char (a n) (a (n + 1)) ha_pos ha_lt).mpr ⟨n, rfl, rfl⟩
      have heq : (a (n + 1) - a n) ^ 2 + 4 * (a (n + 1) - a n) * a (n + 1) -
          4 * (a (n + 1)) ^ 2 = -4 := by
        linear_combination hmk
      exact ⟨heq, lang_form_gcd_one _ _ heq⟩

end OMA.P_oeis_a001653_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a001653_c2.main :=
  ⟨OMA.P_oeis_a001653_c2.markoff_char,
    ⟨OMA.P_oeis_a001653_c2.a_strictMono, OMA.P_oeis_a001653_c2.a_iff_isSquare⟩,
    ⟨OMA.P_oeis_a001653_c2.markoff_gcd_one, OMA.P_oeis_a001653_c2.markoff_unique_two⟩,
    ⟨OMA.P_oeis_a001653_c2.lang_form_gcd_one, OMA.P_oeis_a001653_c2.lang_form_char⟩⟩
