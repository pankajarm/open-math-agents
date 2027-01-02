import OMAStatements.S_mo_321002_c2
import Mathlib

namespace OMAW6.mo321002

open Polynomial

theorem near_one {p : ℕ} [Fact p.Prime] (L : Type) [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] (k : ℚ_[p])
    (hk : ‖k - 1‖ < ‖((Module.finrank ℚ_[p] L : ℕ) : ℚ_[p])‖ ^ 2) :
    k ∈ OMA.S_mo_321002_c2.normGroup p L := by
  set n := Module.finrank ℚ_[p] L with hn
  have hnle : ‖((n : ℕ) : ℚ_[p])‖ ≤ 1 := by
    have := Padic.norm_int_le_one (p := p) (n : ℤ)
    simpa using this
  have hlt1 : ‖k - 1‖ < 1 := lt_of_lt_of_le hk (by nlinarith [norm_nonneg ((n : ℕ) : ℚ_[p])])
  have hk1 : ‖k‖ = 1 := by
    have h1 : ‖(1 : ℚ_[p])‖ = 1 := norm_one
    have : k = (k - 1) + 1 := by ring
    rw [this]
    rw [Padic.add_eq_max_of_ne (by rw [h1]; exact ne_of_lt hlt1), h1]
    exact max_eq_right (le_of_lt hlt1)
  let a : ℤ_[p] := ⟨k, le_of_eq hk1⟩
  let F : ℤ_[p][X] := X ^ n - C a
  have hF : ‖F.aeval (1 : ℤ_[p])‖ < ‖F.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    have e1 : F.aeval (1 : ℤ_[p]) = 1 - a := by simp [F]
    have e2 : F.derivative.aeval (1 : ℤ_[p]) = (n : ℤ_[p]) := by
      simp [F, derivative_X_pow]
    rw [e1, e2, PadicInt.norm_def, PadicInt.norm_def]
    have : ((1 - a : ℤ_[p]) : ℚ_[p]) = -(k - 1) := by
      rw [PadicInt.coe_sub, PadicInt.coe_one]; show 1 - k = -(k - 1); ring
    rw [this, norm_neg]
    simpa using hk
  obtain ⟨z, hz, -⟩ := hensels_lemma hF
  have hzn : (z : ℚ_[p]) ^ n = k := by
    have : z ^ n = a := by
      have : F.aeval z = z ^ n - a := by simp [F]
      rw [this] at hz
      exact sub_eq_zero.mp hz
    have := congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) this
    simpa [a] using this
  refine ⟨algebraMap ℚ_[p] L (z : ℚ_[p]), ?_, ?_⟩
  · intro h0
    have : (z : ℚ_[p]) = 0 := by
      have := (algebraMap ℚ_[p] L).injective (h0.trans (map_zero _).symm)
      exact this
    rw [this, zero_pow] at hzn
    · rw [← hzn] at hk1; simp at hk1
    · have : 0 < n := Module.finrank_pos
      omega
  · rw [Algebra.norm_algebraMap]
    exact hzn

end OMAW6.mo321002

open OMAW6.mo321002 in
theorem OMA.solution : type_of% @OMA.S_mo_321002_c2.main := by
  intro p _ L _ _ _
  refine ⟨fun k hk => near_one L k hk, ?_⟩
  set n := Module.finrank ℚ_[p] L
  have hn0 : 0 < n := Module.finrank_pos
  have hnpos : 0 < ‖((n : ℕ) : ℚ_[p])‖ := by
    rw [norm_pos_iff]; exact_mod_cast hn0.ne'
  rw [Metric.isOpen_iff]
  rintro k ⟨x0, hx0, rfl⟩
  have hk0 : Algebra.norm ℚ_[p] x0 ≠ 0 := by
    rw [Ne, Algebra.norm_eq_zero_iff]; exact hx0
  have hkpos : 0 < ‖Algebra.norm ℚ_[p] x0‖ := norm_pos_iff.mpr hk0
  refine ⟨‖Algebra.norm ℚ_[p] x0‖ * ‖((n : ℕ) : ℚ_[p])‖ ^ 2, by positivity, ?_⟩
  intro k' hk'
  rw [Metric.mem_ball, dist_eq_norm] at hk'
  set k := Algebra.norm ℚ_[p] x0
  have hq : ‖k' / k - 1‖ < ‖((n : ℕ) : ℚ_[p])‖ ^ 2 := by
    have : k' / k - 1 = (k' - k) / k := by field_simp
    rw [this, norm_div, div_lt_iff₀ hkpos]
    linarith [mul_comm ‖k‖ (‖((n : ℕ) : ℚ_[p])‖ ^ 2)]
  obtain ⟨y, hy, hyn⟩ := near_one L (k' / k) hq
  refine ⟨x0 * y, mul_ne_zero hx0 hy, ?_⟩
  rw [map_mul, hyn]
  field_simp
  exact mul_comm _ _
