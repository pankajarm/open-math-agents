import OMAStatements.S_mo_453037_c2
import Mathlib

namespace P453037
open MvPolynomial OMA.S_mo_453037_c2

lemma evC (v : Fin 3 → ℂ) : eval v cubic = v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 := by simp [cubic]
lemma evQ (v : Fin 3 → ℂ) : eval v quarticForm = v 0 ^ 4 + v 1 ^ 4 + v 2 ^ 4 := by simp [quarticForm]

lemma surf (t : ℂ) : surface t = X 3 * (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3) + (X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4) + C t * X 3 ^ 4 := by
  simp [surface, cubic, quarticForm]

lemma evS (t : ℂ) (p : Fin 4 → ℂ) : eval p (surface t) =
    p 3 * (p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3) + (p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4) + t * p 3 ^ 4 := by
  simp [surf]

lemma d0 (t : ℂ) (p : Fin 4 → ℂ) : eval p (pderiv 0 (surface t)) = p 0 ^ 2 * (4 * p 0 + 3 * p 3) := by
  simp [surf, pderiv_X, Pi.single_apply, Derivation.leibniz_pow]; ring
lemma d1 (t : ℂ) (p : Fin 4 → ℂ) : eval p (pderiv 1 (surface t)) = p 1 ^ 2 * (4 * p 1 + 3 * p 3) := by
  simp [surf, pderiv_X, Pi.single_apply, Derivation.leibniz_pow]; ring
lemma d2 (t : ℂ) (p : Fin 4 → ℂ) : eval p (pderiv 2 (surface t)) = p 2 ^ 2 * (4 * p 2 + 3 * p 3) := by
  simp [surf, pderiv_X, Pi.single_apply, Derivation.leibniz_pow]; ring
lemma d3 (t : ℂ) (p : Fin 4 → ℂ) : eval p (pderiv 3 (surface t)) = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 + 4 * t * p 3 ^ 3 := by
  simp [surf, pderiv_X, Pi.single_apply, Derivation.leibniz_pow]; ring

lemma cube {x w : ℂ} (h : x ^ 2 * (4 * x + 3 * w) = 0) :
    ∃ k : ℕ, 64 * x ^ 3 = -27 * k * w ^ 3 ∧ (k = 0 → x = 0) := by
  rcases mul_eq_zero.1 h with h | h
  · have : x = 0 := by simpa using h
    exact ⟨0, by simp [this], fun _ => this⟩
  · refine ⟨1, ?_, by simp⟩
    have e : x = -3 / 4 * w := by linear_combination h / 4
    rw [e]; push_cast; ring

lemma sing {t : ℂ} {p : Fin 4 → ℂ} (h : IsSing (surface t) p) :
    p 3 ≠ 0 ∧ ∃ k : ℕ, 256 * t = 27 * k ∧ (k = 0 → p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0) := by
  obtain ⟨h0, -, hd⟩ := h
  have e0 := hd 0
  have e1 := hd 1
  have e2 := hd 2
  have e3 := hd 3
  rw [d0] at e0
  rw [d1] at e1
  rw [d2] at e2
  rw [d3] at e3
  have hw : p 3 ≠ 0 := by
    intro hw
    rw [hw] at e0 e1 e2
    apply h0
    funext i
    have z : ∀ x : ℂ, x ^ 2 * (4 * x + 3 * 0) = 0 → x = 0 := by
      intro x hx
      have : x ^ 3 = 0 := by linear_combination hx / 4
      simpa using this
    fin_cases i
    · exact z _ e0
    · exact z _ e1
    · exact z _ e2
    · exact hw
  refine ⟨hw, ?_⟩
  obtain ⟨a, ha, ha'⟩ := cube e0
  obtain ⟨b, hb, hb'⟩ := cube e1
  obtain ⟨c, hc, hc'⟩ := cube e2
  refine ⟨a + b + c, ?_, fun hk => ⟨ha' (by omega), hb' (by omega), hc' (by omega)⟩⟩
  have : (256 * t - 27 * ((a + b + c : ℕ) : ℂ)) * p 3 ^ 3 = 0 := by
    push_cast
    linear_combination 64 * e3 - ha - hb - hc
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hw))

lemma sol : type_of% @OMA.S_mo_453037_c2.main := by
  refine ⟨fun t h0 h1 p hp => ?_, fun p => ⟨fun hp => ?_, fun ⟨hp, hw⟩ => ⟨fun h => hw (by rw [h]; rfl), ?_, fun i => ?_⟩⟩,
    fun v => ?_, fun v hv => ?_, fun v hv => ⟨?_, ?_, ?_⟩, fun p hp hc => ?_⟩
  · obtain ⟨-, k, hk, -⟩ := sing hp
    have h2 : 256 * ‖t‖ = 27 * k := by
      have := congrArg norm hk
      simpa using this
    have h3 : (k : ℝ) < 1 := by linarith
    have h4 : k = 0 := by
      have : k < 1 := by exact_mod_cast h3
      omega
    rw [h4] at h2
    simp at h2
    simp [h2] at h0
  · obtain ⟨hw, k, hk, hk'⟩ := sing hp
    have : k = 0 := by simpa using hk
    obtain ⟨a, b, c⟩ := hk' this
    refine ⟨?_, hw⟩
    funext i
    fin_cases i
    · exact a
    · exact b
    · exact c
  · have a : p 0 = 0 := congrFun hp 0
    have b : p 1 = 0 := congrFun hp 1
    have c : p 2 = 0 := congrFun hp 2
    rw [evS, a, b, c]; ring
  · have a : p 0 = 0 := congrFun hp 0
    have b : p 1 = 0 := congrFun hp 1
    have c : p 2 = 0 := congrFun hp 2
    fin_cases i
    · exact (d0 0 p).trans (by rw [a]; ring)
    · exact (d1 0 p).trans (by rw [b]; ring)
    · exact (d2 0 p).trans (by rw [c]; ring)
    · exact (d3 0 p).trans (by rw [a, b, c]; ring)
  · rw [evS, evC, evQ]
    have a : (Fin.snoc v 1 : Fin 4 → ℂ) 0 = v 0 := rfl
    have b : (Fin.snoc v 1 : Fin 4 → ℂ) 1 = v 1 := rfl
    have c : (Fin.snoc v 1 : Fin 4 → ℂ) 2 = v 2 := rfl
    have e : (Fin.snoc v 1 : Fin 4 → ℂ) 3 = 1 := rfl
    rw [a, b, c, e]; ring
  · obtain ⟨h0, -, hd⟩ := hv
    apply h0
    funext i
    have := hd i
    fin_cases i <;> simpa [cubic, pderiv_X, Pi.single_apply, Derivation.leibniz_pow] using this
  · rw [evS]
    have a : param v 0 = eval v cubic * v 0 := rfl
    have b : param v 1 = eval v cubic * v 1 := rfl
    have c : param v 2 = eval v cubic * v 2 := rfl
    have e : param v 3 = -eval v quarticForm := rfl
    rw [a, b, c, e, evQ, evC]; ring
  · rw [evC]
    have a : proj (param v) 0 = eval v cubic * v 0 := rfl
    have b : proj (param v) 1 = eval v cubic * v 1 := rfl
    have c : proj (param v) 2 = eval v cubic * v 2 := rfl
    have : (eval v cubic * v 0) ^ 3 + (eval v cubic * v 1) ^ 3 + (eval v cubic * v 2) ^ 3 = eval v cubic ^ 4 := by
      rw [evC]; ring
    rw [a, b, c, this]
    exact pow_ne_zero _ hv
  · funext i
    fin_cases i <;> rfl
  · funext i
    have h : -eval (proj p) quarticForm = eval (proj p) cubic * p 3 := by
      have h1 : proj p 0 = p 0 := rfl
      have h2 : proj p 1 = p 1 := rfl
      have h3 : proj p 2 = p 2 := rfl
      rw [evS] at hp
      rw [evQ, evC, h1, h2, h3]
      linear_combination -hp
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact h

end P453037

theorem OMA.solution : type_of% @OMA.S_mo_453037_c2.main := P453037.sol
