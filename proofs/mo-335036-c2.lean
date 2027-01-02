import OMAStatements.S_mo_335036_c2
import Mathlib

namespace PsfZMod335036

open Finset

lemma charSum (m x : ℕ) (hm : 0 < m) :
    ∑ k ∈ range m, Complex.exp (-2 * Real.pi * Complex.I * x * k / m) =
      if m ∣ x then (m : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * x / m) with hζ
  have hpow : ∀ k : ℕ, Complex.exp (-2 * Real.pi * Complex.I * x * k / m) = ζ ^ k := by
    intro k
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have : ζ = 1 := by
      rw [hζ, Complex.exp_eq_one_iff]
      refine ⟨-(c : ℤ), ?_⟩
      push_cast
      field_simp
    simp [this]
  · have hζm : ζ ^ m = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨-(x : ℤ), ?_⟩
      push_cast
      field_simp
    have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨c, hc⟩ := h1
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hx : (x : ℂ) = -(c : ℂ) * m := by
        field_simp at hc
        linear_combination -hc
      have hx' : (x : ℤ) = -c * m := by exact_mod_cast hx
      apply h
      have : (m : ℤ) ∣ (x : ℤ) := ⟨-c, by rw [hx']; ring⟩
      exact_mod_cast this
    rw [geom_sum_eq hζ1, hζm]
    simp

lemma blockSum (m : ℕ) (hm : 0 < m) (f : ℕ → ℂ) (d : ℕ) :
    ∑ x ∈ range (m * d), (if m ∣ x then f x * m else 0) = m * ∑ j ∈ range d, f (m * j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show m * (d + 1) = m * d + m by ring, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [sum_range_succ']
    have hrest : ∀ r ∈ range m', ¬ (m' + 1) ∣ (m' + 1) * d + (r + 1) := by
      intro r hr hdiv
      rw [mem_range] at hr
      have := (Nat.dvd_add_right (dvd_mul_right (m' + 1) d)).1 hdiv
      have := Nat.le_of_dvd (by omega) this
      omega
    rw [sum_eq_zero (fun r hr => if_neg (hrest r hr))]
    simp [mul_comm]

end PsfZMod335036

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_335036_c2.main := by
  intro m d f hm
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold OMA.S_mo_335036_c2.dft
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hexp : ∀ k x : ℕ, Complex.exp (-2 * Real.pi * Complex.I * x * ((d * k : ℕ) : ℂ) / ((m * d : ℕ) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * x * k / m) := by
    intro k x
    congr 1
    push_cast
    field_simp
  simp_rw [hexp]
  rw [sum_comm]
  simp_rw [← mul_sum, PsfZMod335036.charSum m _ hm, mul_ite, mul_zero]
  rw [PsfZMod335036.blockSum m hm f d]
  field_simp
