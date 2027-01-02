import OMAStatements.S_mo_357052_c2
import Mathlib.Tactic.Push

open OMA.S_mo_357052_c2 Finset

theorem OMA.solution : type_of% @OMA.S_mo_357052_c2.main := by
  intro n m c r hc hr k
  have calcEuler (base : ℤ) (b) (data : bundleData n m base b) :
      (k.factorial : ℤ) * euler n k b = ∏ i ∈ range k, (base - m - i) ∧
      (euler n k b = 0 ↔ (m : ℤ) ≤ base ∧ base < (m : ℤ) + k) := by
    obtain ⟨a, a0, step, cover⟩ := data
    have pro (t : ℕ) : a t = ∏ i ∈ range t, (base - m - i) := by
      induction t with
      | zero => simp [a0]
      | succ t ih => rw [step, ih, prod_range_succ]
    have e := (cover k).symm.trans (pro k)
    refine ⟨e, ?_⟩
    have nz : (k.factorial : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.factorial_ne_zero k)
    have equiv : euler n k b = 0 ↔ (k.factorial : ℤ) * euler n k b = 0 := by
      rw [mul_eq_zero, or_iff_right nz]
    rw [equiv, e, prod_eq_zero_iff]
    simp only [mem_range]
    constructor
    · rintro ⟨i, hi, h⟩
      omega
    · rintro ⟨lo, hi⟩
      exact ⟨(base - m).toNat, by omega, by omega⟩
  obtain ⟨cp, cz⟩ := calcEuler _ _ hc
  obtain ⟨rp, rz⟩ := calcEuler _ _ hr
  refine ⟨cp, rp, by rw [cz]; omega, by rw [rz]; omega, ?_⟩
  intro hm hk hn
  by_contra! same
  have equal : euler n k c = euler n k r := by
    apply sum_congr rfl
    intro j hj
    rw [same j (Nat.le_of_lt_succ (mem_range.mp hj))]
  have zero := rz.mpr (by omega)
  have impossible := cz.mp (equal.trans zero)
  omega
