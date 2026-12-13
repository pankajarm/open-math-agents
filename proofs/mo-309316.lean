import OMAStatements.S_mo_309316
import Mathlib
-- Credit: @pankajarm

namespace OMA.X214W6B

open OMA.S_mo_309316

theorem esep {k m : ℕ} (p : Fin k → ℝ) (q : Fin m → ℝ) (g : Fin k → ℝ) (u v : Fin m → ℝ) :
    E p q (fun i a b => g i * u a * v b) =
      ∑ i, p i * g i * ((∑ a, q a * u a) * (∑ b, q b * v b)) := by
  unfold E
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end OMA.X214W6B

open OMA.X214W6B in
theorem OMA.solution : type_of% @OMA.S_mo_309316.main := by
  intro k m p s q Z hp0 hp hq hqZ hqZ2 μV
  have hμ : μV = ∑ i : Fin k, p i * (s i) ^ 2 := rfl
  have h1 : ∑ b : Fin m, q b * 1 = 1 := by simp [hq]
  have e1 : OMA.S_mo_309316.E p q (fun i a _ => s i * Z a) = 0 := by
    have := esep p q s Z (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hqZ]; simp
  have e2 : OMA.S_mo_309316.E p q (fun i a b => (s i * Z a) * (s i * Z b)) = 0 := by
    have := esep p q (fun i => s i ^ 2) Z Z
    have hf : (fun i a b => (s i * Z a) * (s i * Z b)) = fun i a b => s i ^ 2 * Z a * Z b := by
      funext i a b; ring
    rw [hf, this, hqZ]; simp
  have e3 : OMA.S_mo_309316.E p q (fun i a _ => (s i * Z a) ^ 2) = μV := by
    have := esep p q (fun i => s i ^ 2) (fun a => Z a ^ 2) (fun _ => 1)
    have hf : (fun i a (_ : Fin m) => (s i * Z a) ^ 2) =
        fun i a b => s i ^ 2 * (fun a => Z a ^ 2) a * (fun _ => (1 : ℝ)) b := by
      funext i a b; simp; ring
    rw [hf, this, hqZ2, h1, hμ]; simp
  have e4 : OMA.S_mo_309316.E p q (fun i _ b => (s i * Z b) ^ 2) = μV := by
    have := esep p q (fun i => s i ^ 2) (fun _ => 1) (fun b => Z b ^ 2)
    have hf : (fun i (_ : Fin m) b => (s i * Z b) ^ 2) =
        fun i a b => s i ^ 2 * (fun _ => (1 : ℝ)) a * (fun b => Z b ^ 2) b := by
      funext i a b; simp; ring
    rw [hf, this, hqZ2, h1, hμ]; simp
  have e5 : OMA.S_mo_309316.E p q (fun i a b => (s i * Z a) ^ 2 * (s i * Z b) ^ 2) =
      ∑ i, p i * s i ^ 4 := by
    have := esep p q (fun i => s i ^ 4) (fun a => Z a ^ 2) (fun b => Z b ^ 2)
    have hf : (fun i a b => (s i * Z a) ^ 2 * (s i * Z b) ^ 2) =
        fun i a b => s i ^ 4 * (fun a => Z a ^ 2) a * (fun b => Z b ^ 2) b := by
      funext i a b; ring
    rw [hf, this, hqZ2]; simp
  have hvar : ∑ i, p i * (s i ^ 2 - μV) ^ 2 = ∑ i, p i * s i ^ 4 - μV * μV := by
    have : ∀ i, p i * (s i ^ 2 - μV) ^ 2 =
        p i * s i ^ 4 - 2 * μV * (p i * s i ^ 2) + μV ^ 2 * p i := by intro i; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hp, ← hμ]
    ring
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ p i * (s i ^ 2 - μV) ^ 2 :=
    fun i _ => mul_nonneg (hp0 i) (sq_nonneg _)
  refine ⟨e1, e2, e3, e4, by rw [e5, hvar], Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h i hi
    have := h i (Finset.mem_univ i)
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hi.ne'
    · exact sub_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0)
  · intro h i _
    rcases (hp0 i).lt_or_eq with hi | hi
    · rw [h i hi]; simp
    · rw [← hi]; simp
