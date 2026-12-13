import OMAStatements.S_mo_376072
import Mathlib
-- Credit: @pankajarm

theorem geo_part_one (p q : ℤ) (hg : Int.gcd p q = 1) (t₁ t₂ : ℝ) (h1 : 0 ≤ t₁) (h1' : t₁ < 1)
    (h2 : 0 ≤ t₂) (h2' : t₂ < 1)
    (ht : OMA.S_mo_376072.torusEq (t₁ * (p : ℝ), t₁ * (q : ℝ)) (t₂ * (p : ℝ), t₂ * (q : ℝ))) :
    t₁ = t₂ := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := ht
  simp only at hm hn
  have hb := Int.gcd_eq_gcd_ab p q
  rw [hg] at hb
  have hbR : (1 : ℝ) = (p : ℝ) * (Int.gcdA p q : ℝ) + (q : ℝ) * (Int.gcdB p q : ℝ) := by
    exact_mod_cast hb
  have hk : t₁ - t₂ = ((m * Int.gcdA p q + n * Int.gcdB p q : ℤ) : ℝ) := by
    push_cast
    rw [← hm, ← hn]
    linear_combination (t₁ - t₂) * hbR
  set k : ℤ := m * Int.gcdA p q + n * Int.gcdB p q
  have hlt : (k : ℝ) < 1 := by rw [← hk]; linarith
  have hgt : (-1 : ℝ) < k := by rw [← hk]; linarith
  have hlt' : k < 1 := by exact_mod_cast hlt
  have hgt' : -1 < k := by exact_mod_cast hgt
  have : k = 0 := by omega
  rw [this] at hk
  simp at hk
  linarith

theorem geo_quad_pos (a b c : ℝ) (ha : 0 < a) (hd : 0 < a * c - b ^ 2) (q : ℝ) :
    0 < a * 1 ^ 2 + 2 * b * 1 * q + c * q ^ 2 := by
  have key : a * (a * 1 ^ 2 + 2 * b * 1 * q + c * q ^ 2) = (a + b * q) ^ 2 + (a * c - b ^ 2) * q ^ 2 := by
    ring
  rcases eq_or_ne q 0 with h | h
  · subst h; simpa using ha
  · have : 0 < (a * c - b ^ 2) * q ^ 2 := mul_pos hd (by positivity)
    have h3 : 0 < a * (a * 1 ^ 2 + 2 * b * 1 * q + c * q ^ 2) := by
      rw [key]; nlinarith [sq_nonneg (a + b * q)]
    exact pos_of_mul_pos_right h3 ha.le

theorem OMA.solution : type_of% @OMA.S_mo_376072.main := by
  refine ⟨geo_part_one, ?_⟩
  intro a b c ha hd
  have hc : 0 < c := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg b, mul_nonpos_of_nonneg_of_nonpos ha.le h]
  set K : ℕ := ⌈|b| / c⌉₊
  have hK : |b| ≤ c * (K : ℝ) := by
    have : |b| / c ≤ (K : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hc] at this
    linarith
  refine ⟨fun k => (1, (k : ℤ) + K), ?_, ?_, ?_⟩
  · intro k; simp
  · intro k
    unfold OMA.S_mo_376072.geoLen
    apply Real.sqrt_pos.mpr
    have := geo_quad_pos a b c ha hd (((k : ℤ) + K : ℤ) : ℝ)
    simpa using this
  · intro k
    unfold OMA.S_mo_376072.geoLen
    apply Real.sqrt_lt_sqrt
    · have := geo_quad_pos a b c ha hd (((k : ℤ) + K : ℤ) : ℝ)
      simpa using this.le
    · push_cast
      have hb : -|b| ≤ b := neg_abs_le b
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [mul_nonneg hc.le hk0]
