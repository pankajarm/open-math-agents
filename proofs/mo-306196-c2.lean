import OMAStatements.S_mo_306196_c2
import Mathlib

namespace MO306196C2

lemma q_cast {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (n : ℕ) (hn : 0 < n) :
    ((p ^ n : ℕ) : K) = 0 := by
  rw [CharP.cast_eq_zero_iff K p]
  exact dvd_pow_self p hn.ne'

lemma two_le_q (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : 0 < n) : 2 ≤ p ^ n := by
  calc 2 ≤ p := hp.out.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn

/-- Kummer type step: `x = a x^q` has a nonzero solution. -/
lemma gm {K : Type} [Field K] [IsSepClosed K] (q : ℕ) (hq : (q : K) = 0) (hq2 : 2 ≤ q)
    (a : K) (ha : a ≠ 0) : ∃ x : K, x ≠ 0 ∧ x = a * x ^ q := by
  have hne : ((q - 1 : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_sub (by omega), hq]
    simp
  have : NeZero ((q - 1 : ℕ) : K) := ⟨hne⟩
  obtain ⟨x, hx⟩ := IsSepClosed.exists_pow_nat_eq a⁻¹ (q - 1)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hx
    exact (inv_ne_zero ha) hx.symm
  refine ⟨x, hx0, ?_⟩
  have : x ^ q = x * x ^ (q - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [this, hx]
  field_simp

/-- Artin–Schreier type step: `y = a y^q + c` has a solution when `a ≠ 0`. -/
lemma ga {K : Type} [Field K] [IsSepClosed K] (q : ℕ) (hq : (q : K) = 0) (hq2 : 2 ≤ q)
    (a c : K) : ∃ y : K, y = a * y ^ q + c := by
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C a (-1) c hq hq2
    (by norm_num)
  exact ⟨y, by linear_combination -hy⟩

end MO306196C2

theorem OMA.solution : type_of% @OMA.S_mo_306196_c2.main := by
  intro K _ _ p _ _ n hn
  have hq := MO306196C2.q_cast (K := K) p n hn
  have hq2 := MO306196C2.two_le_q p n hn
  refine ⟨fun A hA => MO306196C2.gm _ hq hq2 A hA, fun A => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := MO306196C2.ga (K := K) _ hq hq2 1 A
    exact ⟨y, by linear_combination hy⟩
  · intro A h10 hdet
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
    have ha : A 0 0 ≠ 0 := left_ne_zero_of_mul hdet
    have hd : A 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    obtain ⟨x, hx0, hx⟩ := MO306196C2.gm _ hq hq2 _ ha
    obtain ⟨w, hw0, hw⟩ := MO306196C2.gm _ hq hq2 _ hd
    obtain ⟨y, hy⟩ := MO306196C2.ga _ hq hq2 (A 0 0) (A 0 1 * w ^ (p ^ n))
    refine ⟨!![x, y; 0, w], by simp, ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]
      simpa using mul_ne_zero hx0 hw0
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h10, zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]
      · exact hx
      · exact hy
      · exact hw
