import OMAStatements.S_mo_293254
import Mathlib
-- Credit: @pankajarm
namespace OMA.X210w5C
open OMA.S_mo_293254 Real

theorem p1a (τ θ φ : ℝ) :
    let p := eulerMap τ θ φ
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1 := by
  simp only [eulerMap]
  have h1 := sin_sq_add_cos_sq (θ / 2)
  have h2 := sin_sq_add_cos_sq ((τ + φ) / 2)
  have h3 := sin_sq_add_cos_sq ((τ - φ) / 2)
  linear_combination (cos (θ / 2) ^ 2) * h2 + (sin (θ / 2) ^ 2) * h3 + h1

theorem p1b (τ θ φ : ℝ → ℝ) (t dτ dθ dφ : ℝ)
    (hτ : HasDerivAt τ dτ t) (hθ : HasDerivAt θ dθ t) (hφ : HasDerivAt φ dφ t) :
    ∃ dx₁ dx₂ dx₃ dx₄ : ℝ,
          HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).1) dx₁ t ∧
          HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).2.1) dx₂ t ∧
          HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).2.2.1) dx₃ t ∧
          HasDerivAt (fun s => (eulerMap (τ s) (θ s) (φ s)).2.2.2) dx₄ t ∧
          dx₁ ^ 2 + dx₂ ^ 2 + dx₃ ^ 2 + dx₄ ^ 2 = bergerQuad 1 (θ t) dτ dθ dφ := by
  have hA := hθ.div_const 2
  have hB := (hτ.add hφ).div_const 2
  have hC := (hτ.sub hφ).div_const 2
  refine ⟨_, _, _, _, hA.cos.mul hB.cos, hA.cos.mul hB.sin, hA.sin.mul hC.cos,
    hA.sin.mul hC.sin, ?_⟩
  simp only [bergerQuad, Pi.add_apply, Pi.sub_apply]
  have e : θ t = 2 * (θ t / 2) := by ring
  have ec : cos (θ t) = 2 * cos (θ t / 2) ^ 2 - 1 := by rw [← cos_two_mul, ← e]
  have es : sin (θ t) = 2 * sin (θ t / 2) * cos (θ t / 2) := by rw [← sin_two_mul, ← e]
  rw [ec, es]
  have h1 := sin_sq_add_cos_sq (θ t / 2)
  have h2 := sin_sq_add_cos_sq ((τ t + φ t) / 2)
  have h3 := sin_sq_add_cos_sq ((τ t - φ t) / 2)
  set sA := sin (θ t / 2)
  set cA := cos (θ t / 2)
  linear_combination (sA ^ 2 * (dθ / 2) ^ 2 + cA ^ 2 * ((dτ + dφ) / 2) ^ 2) * h2 +
    (cA ^ 2 * (dθ / 2) ^ 2 + sA ^ 2 * ((dτ - dφ) / 2) ^ 2) * h3 +
    (-cA ^ 2 * dφ ^ 2 + dφ ^ 2 / 4 - dφ * dτ / 2 + dτ ^ 2 / 4 + dθ ^ 2 / 4) * h1

theorem p1c (τ₁ θ₁ φ₁ τ₂ θ₂ φ₂ : ℝ) :
        let p := eulerMap τ₁ θ₁ φ₁
        let q := eulerMap τ₂ θ₂ φ₂
        let ip := p.1 * q.1 + p.2.1 * q.2.1 + p.2.2.1 * q.2.2.1 + p.2.2.2 * q.2.2.2
        ip = cos (θ₁ / 2) * cos (θ₂ / 2) * cos (((τ₂ - τ₁) + (φ₂ - φ₁)) / 2) +
             sin (θ₁ / 2) * sin (θ₂ / 2) * cos (((τ₂ - τ₁) - (φ₂ - φ₁)) / 2) ∧
        -1 ≤ ip ∧ ip ≤ 1 ∧ cos (arccos ip) = ip := by
  intro p q ip
  have np := p1a τ₁ θ₁ φ₁
  have nq := p1a τ₂ θ₂ φ₂
  simp only at np nq
  have hlo : -1 ≤ ip := by
    simp only [ip]
    nlinarith [sq_nonneg (p.1 + q.1), sq_nonneg (p.2.1 + q.2.1), sq_nonneg (p.2.2.1 + q.2.2.1),
      sq_nonneg (p.2.2.2 + q.2.2.2)]
  have hhi : ip ≤ 1 := by
    simp only [ip]
    nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2.1 - q.2.1), sq_nonneg (p.2.2.1 - q.2.2.1),
      sq_nonneg (p.2.2.2 - q.2.2.2)]
  refine ⟨?_, hlo, hhi, cos_arccos hlo hhi⟩
  simp only [ip, p, q, eulerMap]
  rw [show ((τ₂ - τ₁) + (φ₂ - φ₁)) / 2 = (τ₂ + φ₂) / 2 - (τ₁ + φ₁) / 2 by ring,
    show ((τ₂ - τ₁) - (φ₂ - φ₁)) / 2 = (τ₂ - φ₂) / 2 - (τ₁ - φ₁) / 2 by ring, cos_sub, cos_sub]
  ring

theorem p2 (lam θ dτ dθ dφ : ℝ) (hl : 0 < lam) :
      min 1 lam ^ 2 * bergerQuad 1 θ dτ dθ dφ ≤ bergerQuad lam θ dτ dθ dφ ∧
      bergerQuad lam θ dτ dθ dφ ≤ max 1 lam ^ 2 * bergerQuad 1 θ dτ dθ dφ ∧
      (dθ ^ 2 + sin θ ^ 2 * dφ ^ 2) / 4 ≤ bergerQuad lam θ dτ dθ dφ ∧
      ((dθ ^ 2 + sin θ ^ 2 * dφ ^ 2) / 4 = bergerQuad lam θ dτ dθ dφ ↔
        dτ + cos θ * dφ = 0) := by
  simp only [bergerQuad]
  have hV := sq_nonneg (dτ + cos θ * dφ)
  have hR : 0 ≤ dθ ^ 2 + sin θ ^ 2 * dφ ^ 2 := by positivity
  set V := (dτ + cos θ * dφ) ^ 2
  set R := dθ ^ 2 + sin θ ^ 2 * dφ ^ 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases le_total lam 1 with h | h
    · rw [min_eq_right h]
      have : lam ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr this) hR]
    · rw [min_eq_left h]
      have : 1 ≤ lam ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr this) hV]
  · rcases le_total lam 1 with h | h
    · rw [max_eq_left h]
      have : lam ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr this) hV]
    · rw [max_eq_right h]
      have : 1 ≤ lam ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr this) hR]
  · have : 0 ≤ lam ^ 2 * V := by positivity
    linarith
  · constructor
    · intro h
      have h0 : lam ^ 2 * V = 0 := by linarith
      have : V = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h (by positivity)
        · exact h
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · intro h
      have : V = 0 := by simp only [V, h]; ring
      rw [this]; ring

theorem key (lam c L h : ℝ) (h1 : h ^ 2 + lam ^ 2 * c ^ 2 = 4)
    (h2 : (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2) :
    4 * L ^ 2 = 4 * π ^ 2 + lam ^ 2 * (1 - lam ^ 2) * (c * L) ^ 2 := by
  have : h ^ 2 = 4 - lam ^ 2 * c ^ 2 := by linarith
  rw [this] at h2
  linear_combination h2

theorem p3a (lam τ h c L : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 2 * π)
    (hL : 0 < L) (h1 : h ^ 2 + lam ^ 2 * c ^ 2 = 4)
    (h2 : (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2)
    (h3 : 2 * π + (1 - lam ^ 2) * c * L = τ) :
    L = √(π ^ 2 + lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2) ∧
        lam * τ / 2 < L := by
  have K := key lam c L h h1 h2
  have hd : 0 < 1 - lam ^ 2 := by nlinarith
  have e1 : 2 * π - τ = -((1 - lam ^ 2) * (c * L)) := by linarith
  have hL2 : L ^ 2 = π ^ 2 + lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2 := by
    rw [e1]
    field_simp
    linear_combination K
  refine ⟨?_, ?_⟩
  · rw [← hL2, Real.sqrt_sq hL.le]
  · have : π ^ 2 ≤ L ^ 2 := by
      rw [hL2]
      have : 0 ≤ lam ^ 2 / (4 * (1 - lam ^ 2)) * (2 * π - τ) ^ 2 := by positivity
      linarith
    have hpL : π ≤ L := by nlinarith [pi_pos]
    have : lam * τ ≤ lam * (2 * π) := mul_le_mul_of_nonneg_left hτ1 hl0.le
    nlinarith [pi_pos]

theorem p3c (lam τ h c L : ℝ) (hl : 1 < lam) (hτ : 2 * π / lam ^ 2 ≤ τ)
    (hL : 0 < L) (h1 : h ^ 2 + lam ^ 2 * c ^ 2 = 4)
    (h2 : (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2)
    (h3 : 2 * π + (1 - lam ^ 2) * c * L = τ) :
        L = √(π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2) ∧
        (lam * τ / 2) ^ 2 - L ^ 2 = (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) ∧
        L ≤ lam * τ / 2 ∧
        (2 * π / lam ^ 2 < τ → L < lam * τ / 2) := by
  have K := key lam c L h h1 h2
  have hd : 0 < lam ^ 2 - 1 := by nlinarith
  have e1 : 2 * π - τ = (lam ^ 2 - 1) * (c * L) := by linarith
  have hL2 : L ^ 2 = π ^ 2 - lam ^ 2 / (4 * (lam ^ 2 - 1)) * (2 * π - τ) ^ 2 := by
    rw [e1]
    field_simp
    linear_combination K
  have hid : (lam * τ / 2) ^ 2 - L ^ 2 = (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) := by
    rw [hL2]; field_simp; ring
  have hl2 : 0 < lam ^ 2 := by positivity
  have hτpos : 0 < lam * τ / 2 := by
    have : 0 < 2 * π / lam ^ 2 := by positivity
    have : 0 < τ := by linarith
    positivity
  refine ⟨?_, hid, ?_, ?_⟩
  · rw [← hL2, Real.sqrt_sq hL.le]
  · have : 0 ≤ (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) := by positivity
    nlinarith
  · intro hlt
    have hp : 0 < lam ^ 2 * τ - 2 * π := by
      rw [div_lt_iff₀ hl2] at hlt; linarith
    have : 0 < (lam ^ 2 * τ - 2 * π) ^ 2 / (4 * (lam ^ 2 - 1)) := by positivity
    nlinarith

theorem p3b (lam τ : ℝ) (hl : 1 < lam) (hτ1 : τ ≤ 2 * π) :
        ((∃ h c L : ℝ, 0 < L ∧ h ^ 2 + lam ^ 2 * c ^ 2 = 4 ∧
          (h ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 = 4 * π ^ 2 ∧
          2 * π + (1 - lam ^ 2) * c * L = τ) ↔
        2 * π / lam ^ 2 ≤ τ) := by
  have hd : 0 < lam ^ 2 - 1 := by nlinarith
  have hl2 : 0 < lam ^ 2 := by positivity
  constructor
  · rintro ⟨h, c, L, hL, h1, h2, h3⟩
    have K := key lam c L h h1 h2
    have hc : lam ^ 2 * c ^ 2 ≤ 4 := by nlinarith [sq_nonneg h]
    -- lam^2 X^2 ≤ 4 L^2
    have hX2 : lam ^ 2 * (c * L) ^ 2 ≤ 4 * L ^ 2 := by
      have : 0 ≤ L ^ 2 := sq_nonneg L
      nlinarith
    have h4 : lam ^ 4 * (c * L) ^ 2 ≤ 4 * π ^ 2 := by nlinarith
    have h5 : lam ^ 2 * (c * L) ≤ 2 * π := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos (by linarith : 0 < lam ^ 2 * (c * L) - 2 * π)
        (by linarith [pi_pos] : 0 < lam ^ 2 * (c * L) + 2 * π)]
    rw [div_le_iff₀ hl2]
    nlinarith
  · intro hτ
    have hp : 2 * π ≤ lam ^ 2 * τ := by rw [div_le_iff₀ hl2] at hτ; linarith
    set X := (2 * π - τ) / (lam ^ 2 - 1) with hXdef
    have hX0 : 0 ≤ X := div_nonneg (by linarith) hd.le
    have hXe : (lam ^ 2 - 1) * X = 2 * π - τ := by rw [hXdef]; field_simp
    have hXl : lam ^ 2 * X ≤ 2 * π := by nlinarith
    set L2 := π ^ 2 - lam ^ 2 * (lam ^ 2 - 1) * X ^ 2 / 4 with hL2def
    have hL2pos : 0 < L2 := by
      have a1 : lam ^ 2 * X * (lam ^ 2 * X) ≤ 2 * π * (2 * π) :=
        mul_le_mul hXl hXl (by positivity) (by positivity)
      have a3 : lam ^ 2 * (lam ^ 2 - 1) * X ^ 2 < 4 * π ^ 2 := by
        rcases eq_or_lt_of_le hX0 with h0 | h0
        · rw [← h0]; nlinarith [pi_pos]
        · nlinarith [mul_pos hl2 (pow_pos h0 2)]
      rw [hL2def]; linarith
    set L := √L2
    have hL : 0 < L := Real.sqrt_pos.mpr hL2pos
    have hLsq : L ^ 2 = L2 := Real.sq_sqrt hL2pos.le
    set c := X / L
    have hcL : c * L = X := by simp only [c]; field_simp
    have hcond : 0 ≤ 4 - lam ^ 2 * c ^ 2 := by
      have : lam ^ 2 * (c * L) ^ 2 ≤ 4 * L ^ 2 := by
        rw [hcL, hLsq, hL2def]
        have a1 : lam ^ 2 * X * (lam ^ 2 * X) ≤ 2 * π * (2 * π) :=
          mul_le_mul hXl hXl (by positivity) (by positivity)
        nlinarith
      have hL2' : 0 < L ^ 2 := by positivity
      have : lam ^ 2 * c ^ 2 * L ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      have := le_of_mul_le_mul_right this hL2'
      linarith
    refine ⟨√(4 - lam ^ 2 * c ^ 2), c, L, hL, ?_, ?_, ?_⟩
    · rw [Real.sq_sqrt hcond]; ring
    · rw [Real.sq_sqrt hcond]
      have : (4 - lam ^ 2 * c ^ 2 + lam ^ 4 * c ^ 2) * L ^ 2 =
          4 * L ^ 2 + lam ^ 2 * (lam ^ 2 - 1) * (c * L) ^ 2 := by ring
      rw [this, hcL, hLsq, hL2def]; ring
    · have : (1 - lam ^ 2) * c * L = -((lam ^ 2 - 1) * (c * L)) := by ring
      rw [this, hcL, hXe]; ring

theorem sol : type_of% @OMA.S_mo_293254.main :=
  ⟨⟨p1a, p1b, p1c⟩, p2, ⟨p3a, p3b, p3c⟩⟩

end OMA.X210w5C

theorem OMA.solution : type_of% @OMA.S_mo_293254.main := OMA.X210w5C.sol
