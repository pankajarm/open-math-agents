import OMAStatements.S_mo_427280
import Mathlib
-- Credit: @pankajarm

namespace OMA.X216w2_427280

theorem ceil_char (n z : ℤ) (d : ℕ) (hd : 1 ≤ d) (h1 : (d : ℤ) * (z - 1) < n)
    (h2 : n ≤ (d : ℤ) * z) : ⌈(n : ℚ) / (d : ℚ)⌉ = z := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  rw [Int.ceil_eq_iff]
  constructor
  · rw [lt_div_iff₀ hdq]
    have : ((d : ℤ) * (z - 1) : ℚ) < n := by exact_mod_cast h1
    push_cast at this
    linarith
  · rw [div_le_iff₀ hdq]
    have : (n : ℚ) ≤ ((d : ℤ) * z : ℤ) := by exact_mod_cast h2
    push_cast at this
    linarith

theorem ceil_spec (n : ℤ) (d : ℕ) (hd : 1 ≤ d) :
    (d : ℤ) * (⌈(n : ℚ) / (d : ℚ)⌉ - 1) < n ∧ n ≤ (d : ℤ) * ⌈(n : ℚ) / (d : ℚ)⌉ := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  set c := ⌈(n : ℚ) / (d : ℚ)⌉
  have a1 : (c : ℚ) < n / d + 1 := Int.ceil_lt_add_one _
  have a2 : (n : ℚ) / d ≤ c := Int.le_ceil _
  constructor
  · have : ((c : ℚ) - 1) < n / d := by linarith
    rw [lt_div_iff₀ hdq] at this
    have : (((d : ℤ) * (c - 1) : ℤ) : ℚ) < n := by push_cast; linarith
    exact_mod_cast this
  · rw [div_le_iff₀ hdq] at a2
    have : (n : ℚ) ≤ (((d : ℤ) * c : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

theorem step (d : ℕ) (n : ℤ) (hd : 1 ≤ d) :
    ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ = ⌈(n : ℚ) / (d : ℚ)⌉ + (if (d : ℤ) ∣ n then 1 else 0) := by
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  set q := n / (d : ℤ)
  set r := n % (d : ℤ)
  have hqr : (d : ℤ) * q + r = n := by
    have := Int.mul_ediv_add_emod n d
    linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrd : r < d := Int.emod_lt_of_pos _ (by omega)
  split_ifs with hdiv
  · have hr : r = 0 := Int.emod_eq_zero_of_dvd hdiv
    rw [ceil_char n q d hd (by nlinarith) (by nlinarith),
      ceil_char (n + 1) (q + 1) d hd (by nlinarith) (by nlinarith)]
  · have hr : r ≠ 0 := fun h => hdiv (Int.dvd_of_emod_eq_zero h)
    have hr1 : 1 ≤ r := by omega
    rw [ceil_char n (q + 1) d hd (by nlinarith) (by nlinarith),
      ceil_char (n + 1) (q + 1) d hd (by nlinarith) (by nlinarith)]
    simp

theorem res :
    let dimFix : ℕ → ℤ → ℤ := fun d n => if (d : ℤ) ∣ n then 2 else 0
    (∀ (d : ℕ) (n : ℤ), 1 ≤ d →
      2 * ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ - dimFix d n = 2 * ⌈(n : ℚ) / (d : ℚ)⌉) ∧
    (∀ (d n : ℕ), 1 ≤ d →
      (∑ k ∈ Finset.range n, dimFix d (k : ℤ)) = 2 * ⌈(n : ℚ) / (d : ℚ)⌉) ∧
    (∀ (d : ℕ) (n : ℤ), 2 ≤ d → ¬ ((d : ℤ) ∣ n) →
      ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ - 1 ≠ ⌈(n : ℚ) / (d : ℚ)⌉) ∧
    (∀ (d m : ℕ) (k n : ℤ), 1 ≤ d → d ∣ m →
      ⌈((n + k * (m : ℤ) : ℤ) : ℚ) / (d : ℚ)⌉ - k * ((m / d : ℕ) : ℤ) =
        ⌈(n : ℚ) / (d : ℚ)⌉) := by
  intro dimFix
  have p1 : ∀ (d : ℕ) (n : ℤ), 1 ≤ d →
      2 * ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ - dimFix d n = 2 * ⌈(n : ℚ) / (d : ℚ)⌉ := by
    intro d n hd
    rw [step d n hd]
    simp only [dimFix]
    split_ifs <;> ring
  refine ⟨p1, ?_, ?_, ?_⟩
  · intro d n hd
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have := p1 d (n : ℤ) hd
      have e : ((((n : ℤ) + 1 : ℤ)) : ℚ) = ((n + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [e, Int.cast_natCast] at this
      linarith
  · intro d n hd hdiv
    rw [step d n (by omega), if_neg hdiv]
    omega
  · intro d m k n hd hdm
    obtain ⟨q, rfl⟩ := hdm
    have hq : d * q / d = q := Nat.mul_div_cancel_left q (by omega)
    rw [hq]
    obtain ⟨h1, h2⟩ := ceil_spec n d hd
    set c := ⌈(n : ℚ) / (d : ℚ)⌉
    have := ceil_char (n + k * ((d * q : ℕ) : ℤ)) (c + k * q) d hd (by push_cast; nlinarith)
      (by push_cast; nlinarith)
    rw [this]
    ring

end OMA.X216w2_427280

theorem OMA.solution : type_of% @OMA.S_mo_427280.main := OMA.X216w2_427280.res
