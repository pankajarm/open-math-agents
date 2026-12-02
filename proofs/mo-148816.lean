import OMAStatements.S_mo_148816
import Mathlib

namespace OMA.W214b
open OMA.S_mo_148816

lemma sum_shift {p : ℕ} [NeZero p] (g : ZMod p → ℝ) (y : ZMod p) :
    ∑ x, g (x - y) = ∑ x, g x :=
  (Equiv.subRight y).sum_comp g

lemma sum_conv {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    ∑ x, conv f g x = (∑ x, f x) * ∑ x, g x := by
  simp only [conv]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, sum_shift g y]

lemma abs_conv {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) :
    ∑ x, |conv f g x| ≤ (∑ x, |f x|) * ∑ x, |g x| := by
  calc ∑ x, |conv f g x| ≤ ∑ x, ∑ y, |f y| * |g (x - y)| := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [conv]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ = (∑ x, |f x|) * ∑ x, |g x| := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum, sum_shift (fun x => |g x|) y]

lemma conv_single {p : ℕ} [NeZero p] (g : ZMod p → ℝ) :
    conv (Pi.single 0 1) g = g := by
  funext x
  simp only [conv, Pi.single_apply]
  simp

lemma sum_lawSum {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) :
    ∑ x, lawSum μ n x = 1 := by
  induction n with
  | zero => simp [lawSum]
  | succ n ih => simp only [lawSum]; rw [sum_conv, ih, hμ, one_mul]

lemma conv_const_right {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (c : ℝ) (x : ZMod p) :
    conv f (fun _ => c) x = (∑ y, f y) * c := by
  simp [conv, Finset.sum_mul]

lemma conv_const_left {p : ℕ} [NeZero p] (g : ZMod p → ℝ) (c : ℝ) (x : ZMod p) :
    conv (fun _ => c) g x = c * ∑ y, g y := by
  simp only [conv]
  rw [← Finset.mul_sum]
  congr 1
  exact (Equiv.subLeft x).sum_comp g

lemma err_succ {p : ℕ} [NeZero p] (μ : ZMod p → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ) (x : ZMod p) :
    lawSum μ (n + 1) x - unif p x =
      conv (fun z => lawSum μ n z - unif p z) (fun z => μ z - unif p z) x := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e1 : conv (fun z => lawSum μ n z - unif p z) (fun z => μ z - unif p z) x =
      conv (lawSum μ n) μ x - conv (lawSum μ n) (fun _ => 1 / (p : ℝ)) x
      - conv (fun _ => 1 / (p : ℝ)) μ x
      + conv (fun _ => 1 / (p : ℝ)) (fun _ => 1 / (p : ℝ)) x := by
    simp only [conv, unif, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [e1, conv_const_right, conv_const_left, conv_const_left, sum_lawSum μ hμ, hμ]
  simp only [lawSum, unif, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

end OMA.W214b

namespace OMA.W214b
open OMA.S_mo_148816

lemma part1 : ∀ (p : ℕ) [NeZero p] (μ : ZMod p → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 → ∀ n, 1 ≤ n →
      tv (lawSum μ n) (unif p) ≤ (2 * tv μ (unif p)) ^ n / 2 := by
  intro p _ μ _ h1 n hn
  have key : ∀ n, 1 ≤ n → ∑ x, |lawSum μ n x - unif p x| ≤ (∑ x, |μ x - unif p x|) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have : lawSum μ 1 = μ := by
        show conv (Pi.single 0 1) μ = μ
        exact conv_single μ
      rw [this, pow_one]
    | succ n hn ih =>
      calc ∑ x, |lawSum μ (n + 1) x - unif p x|
          = ∑ x, |conv (fun z => lawSum μ n z - unif p z) (fun z => μ z - unif p z) x| := by
            simp only [err_succ μ h1]
        _ ≤ (∑ x, |lawSum μ n x - unif p x|) * ∑ x, |μ x - unif p x| := abs_conv _ _
        _ ≤ (∑ x, |μ x - unif p x|) ^ n * ∑ x, |μ x - unif p x| := by
            gcongr
        _ = (∑ x, |μ x - unif p x|) ^ (n + 1) := by ring
  simp only [tv]
  have := key n hn
  rw [show 2 * ((∑ x, |μ x - unif p x|) / 2) = ∑ x, |μ x - unif p x| by ring]
  linarith

lemma sum2 (f : ZMod 2 → ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

lemma two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide


noncomputable def mu2 (δ : ℝ) : ZMod 2 → ℝ := fun x => if x = 0 then 1 / 2 + δ else 1 / 2 - δ

lemma law2 (δ : ℝ) (n : ℕ) : lawSum (mu2 δ) n =
    fun x => if x = 0 then 1 / 2 + (2 * δ) ^ n / 2 else 1 / 2 - (2 * δ) ^ n / 2 := by
  induction n with
  | zero =>
    funext x
    rcases two_cases x with rfl | rfl
    · simp [lawSum]; norm_num
    · simp [lawSum]
  | succ n ih =>
    funext x
    show conv (lawSum (mu2 δ) n) (mu2 δ) x = _
    rw [ih]
    rcases two_cases x with rfl | rfl <;> simp [conv, mu2, sum2] <;> ring

lemma part2 : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 → ∃ μ : ZMod 2 → ℝ, (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1 ∧
      tv μ (unif 2) = δ ∧ ∀ n, tv (lawSum μ n) (unif 2) = (2 * δ) ^ n / 2 := by
  intro δ h0 h1
  refine ⟨mu2 δ, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [mu2]
    split_ifs <;> linarith
  · simp [mu2, sum2]
    ring
  · simp [tv, mu2, unif, sum2, abs_of_nonneg h0]
  · intro n
    rw [law2]
    have : 0 ≤ (2 * δ) ^ n := by positivity
    have h2 : 0 ≤ (2 * δ) ^ n / 2 := by positivity
    simp [tv, unif, sum2, abs_of_nonneg h2]

end OMA.W214b

open OMA.S_mo_148816 in
theorem OMA.solution : type_of% @OMA.S_mo_148816.main :=
  ⟨OMA.W214b.part1, OMA.W214b.part2⟩

