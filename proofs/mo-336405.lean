import OMAStatements.S_mo_336405
import Mathlib

namespace OMA.W204_336405

lemma key (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ Real.sqrt |a ^ 2 - b ^ 2| * (1 + 1) := by
  have h1 : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a + b)]
  have h2 : |a - b| ≤ a + b := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h3 : |a - b| ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
    apply Real.le_sqrt_of_sq_le
    rw [h1, sq]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have h4 := Real.sqrt_nonneg |a ^ 2 - b ^ 2|
  linarith

lemma radius_nonneg (n : ℕ) : 0 ≤ OMA.S_mo_336405.radius n := by
  cases n with
  | zero => simp [OMA.S_mo_336405.radius]
  | succ n => simp [OMA.S_mo_336405.radius]

lemma mass_succ (n : ℕ) : OMA.S_mo_336405.mass (n + 1) = ((1 / 4 : ℝ)) ^ n := by
  simp only [OMA.S_mo_336405.mass, OMA.S_mo_336405.height, OMA.S_mo_336405.radius]
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma mass_nonneg (n : ℕ) : 0 ≤ OMA.S_mo_336405.mass n := by
  cases n with
  | zero => simp [OMA.S_mo_336405.mass]
  | succ n => rw [mass_succ]; positivity

lemma mass_summable : Summable OMA.S_mo_336405.mass := by
  rw [← summable_nat_add_iff 1]
  simp only [mass_succ]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

end OMA.W204_336405

open OMA.W204_336405 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_336405.main := by
  refine ⟨⟨?_, fun _ => 1, fun _ => zero_le_one, ?_, ?_⟩, ?_⟩
  · apply mass_summable.of_nonneg_of_le
    · intro n; exact mul_nonneg (mass_nonneg n) (sq_nonneg _)
    · intro n
      cases n with
      | zero => simp [OMA.S_mo_336405.mass, OMA.S_mo_336405.radius]
      | succ n =>
        have h1 : OMA.S_mo_336405.radius (n + 1) ^ 2 ≤ 1 := by
          simp only [OMA.S_mo_336405.radius]
          exact pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        have := mass_nonneg (n + 1)
        nlinarith
  · simpa using mass_summable
  · intro n m
    simp only [OMA.S_mo_336405.height]
    exact key _ _ (radius_nonneg n) (radius_nonneg m)
  · rintro γ hγ ⟨_, g, hg0, hgs, hg⟩
    obtain ⟨C, hC⟩ := hγ.hasFDerivAt.isBigO_sub.bound
    have ht : Tendsto (fun n : ℕ => OMA.S_mo_336405.height (n + 1)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2) atTop (𝓝 (0 ^ 2)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).pow 2
      simpa [OMA.S_mo_336405.height, OMA.S_mo_336405.radius] using this
    have hev := ht.eventually hC
    -- summability of the shifted sequence
    have hs : Summable (fun n : ℕ =>
        OMA.S_mo_336405.mass (n + 1) * (g (n + 1) + g 0) ^ 2) := by
      have A := (summable_nat_add_iff 1).2 hgs
      have B := ((summable_nat_add_iff 1).2 mass_summable).mul_right (g 0 ^ 2)
      refine ((A.add B).mul_left 2).of_nonneg_of_le ?_ ?_
      · intro n; exact mul_nonneg (mass_nonneg _) (sq_nonneg _)
      · intro n
        have hm := mass_nonneg (n + 1)
        have : (g (n + 1) + g 0) ^ 2 ≤ 2 * (g (n + 1) ^ 2 + g 0 ^ 2) := by
          nlinarith [sq_nonneg (g (n + 1) - g 0)]
        have := mul_le_mul_of_nonneg_left this hm
        nlinarith
    have hz := (hs.tendsto_atTop_zero).const_mul (C ^ 2)
    rw [mul_zero] at hz
    have hlt := hz.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (hev.and hlt).exists
    have hb := hg (n + 1) 0
    simp only at hb
    have hr : OMA.S_mo_336405.radius (n + 1) = (1 / 2 : ℝ) ^ n := rfl
    have hrpos : 0 < (1 / 2 : ℝ) ^ n := by positivity
    have hh0 : OMA.S_mo_336405.height 0 = 0 := by simp [OMA.S_mo_336405.height, OMA.S_mo_336405.radius]
    have hhs : OMA.S_mo_336405.height (n + 1) = ((1 / 2 : ℝ) ^ n) ^ 2 := rfl
    have hms : OMA.S_mo_336405.mass (n + 1) = ((1 / 2 : ℝ) ^ n) ^ 2 := rfl
    have hr0 : OMA.S_mo_336405.radius 0 = 0 := rfl
    rw [hr, hr0, hh0, hhs, dist_eq_norm, sub_zero, abs_of_pos hrpos] at hb
    simp only [hhs, sub_zero, Real.norm_eq_abs] at hn1
    rw [abs_of_nonneg (by positivity)] at hn1
    simp only [hms] at hn2
    have hgsum : 0 ≤ g (n + 1) + g 0 := add_nonneg (hg0 _) (hg0 _)
    set r := (1 / 2 : ℝ) ^ n
    set G := g (n + 1) + g 0
    have h1 : r ≤ C * r ^ 2 * G := le_trans hb (mul_le_mul_of_nonneg_right hn1 hgsum)
    have h2 : 1 ≤ C * r * G := by
      have : r * 1 ≤ r * (C * r * G) := by nlinarith
      exact le_of_mul_le_mul_left this hrpos
    have h3 : 1 ≤ (C * r * G) ^ 2 := one_le_pow₀ h2
    nlinarith

