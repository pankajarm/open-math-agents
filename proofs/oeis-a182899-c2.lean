import OMAStatements.S_oeis_a182899_c2
import Mathlib

/-!
Part (i): the proof on upstream main (proofs/oeis-a182899.lean, by @ivillar, shortened by
@grivera82, index bookkeeping shortened by @johnkidenda), copied with its lemma moved to the
namespace `P182899i`.
Part (ii): the number of paths of weight n from height y to the axis and their total returns
satisfy the recursions given by the first step of the path. These recursions determine both
numbers, and the series B (X T)^y, B (X^2 T)^(-y) (first passage to the axis, then a path from
the axis, with B = 1/(1 - X - X^2 - 2 X^3 T)) and the matching return series satisfy the same
recursions by the equation of T. At y = 0 the return series is 2 X^3 T B^2, and
B^2 (1 + X + X^2)(1 - 3X + X^2) = 1. By @pankajarm.
-/

open PowerSeries

namespace P182899i

set_option maxHeartbeats 4000000 in
/-- The differential equation behind the recurrence. -/
theorem ode (T G : ℚ⟦X⟧)
    (r_T_0 : -1 + T - X * T - X ^ 2 * T - X ^ 3 * T ^ 2 = 0)
    (r_G_0 : G - 2 * X * G - X ^ 2 * G - 2 * X ^ 3 * G - 2 * X ^ 3 * T + X ^ 4 * G = 0)
    (hM : (-X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 6 * T - 9 * X ^ 7 - 8 * X ^ 7 * T + 11 * X ^ 8 + 4 * X ^ 8 * T + 9 * X ^ 9 + 6 * X ^ 10 + 22 * X ^ 10 * T - 3 * X ^ 11 - 3 * X ^ 12 + 4 * X ^ 12 * T + X ^ 13 - 8 * X ^ 13 * T + 2 * X ^ 14 * T : ℚ⟦X⟧) ≠ 0) :
    X * ((d⁄dX ℚ) G) - X * G - 4 * X ^ 2 * ((d⁄dX ℚ) G) + X ^ 2 * G - 6 * X ^ 3 + 2 * X ^ 3 * ((d⁄dX ℚ) G) + 2 * X ^ 4 + 11 * X ^ 4 * G - 2 * X ^ 5 + 11 * X ^ 5 * ((d⁄dX ℚ) G) + 3 * X ^ 6 * G + 2 * X ^ 7 * ((d⁄dX ℚ) G) - 7 * X ^ 7 * G - 4 * X ^ 8 * ((d⁄dX ℚ) G) + 2 * X ^ 8 * G + X ^ 9 * ((d⁄dX ℚ) G) = 0 := by
  have d2 : (d⁄dX ℚ) (2 : ℚ⟦X⟧) = 0 := by
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm]; exact derivative_C
  have d3 : (d⁄dX ℚ) (3 : ℚ⟦X⟧) = 0 := by
    rw [show (3 : ℚ⟦X⟧) = C (3 : ℚ) from (map_ofNat C 3).symm]; exact derivative_C
  have d4 : (d⁄dX ℚ) (4 : ℚ⟦X⟧) = 0 := by
    rw [show (4 : ℚ⟦X⟧) = C (4 : ℚ) from (map_ofNat C 4).symm]; exact derivative_C
  have d6 : (d⁄dX ℚ) (6 : ℚ⟦X⟧) = 0 := by
    rw [show (6 : ℚ⟦X⟧) = C (6 : ℚ) from (map_ofNat C 6).symm]; exact derivative_C
  have r_T_1 : ((d⁄dX ℚ) T) - T - X * ((d⁄dX ℚ) T) - 2 * X * T - X ^ 2 * ((d⁄dX ℚ) T) - 3 * X ^ 2 * T ^ 2 - 2 * X ^ 3 * T * ((d⁄dX ℚ) T) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_T_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d6] at h'
    push_cast at h'
    linear_combination h'
  have r_G_1 : ((d⁄dX ℚ) G) - 2 * G - 2 * X * ((d⁄dX ℚ) G) - 2 * X * G - X ^ 2 * ((d⁄dX ℚ) G) - 6 * X ^ 2 * G - 6 * X ^ 2 * T - 2 * X ^ 3 * ((d⁄dX ℚ) G) + 4 * X ^ 3 * G - 2 * X ^ 3 * ((d⁄dX ℚ) T) + X ^ 4 * ((d⁄dX ℚ) G) = 0 := by
    have h' := congrArg (d⁄dX ℚ) r_G_0
    simp only [map_sub, map_add, map_neg, map_zero, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, Derivation.map_one_eq_zero, d2, d3, d4, d6] at h'
    push_cast at h'
    linear_combination h'
  have key : (-X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 6 * T - 9 * X ^ 7 - 8 * X ^ 7 * T + 11 * X ^ 8 + 4 * X ^ 8 * T + 9 * X ^ 9 + 6 * X ^ 10 + 22 * X ^ 10 * T - 3 * X ^ 11 - 3 * X ^ 12 + 4 * X ^ 12 * T + X ^ 13 - 8 * X ^ 13 * T + 2 * X ^ 14 * T) * (X * ((d⁄dX ℚ) G) - X * G - 4 * X ^ 2 * ((d⁄dX ℚ) G) + X ^ 2 * G - 6 * X ^ 3 + 2 * X ^ 3 * ((d⁄dX ℚ) G) + 2 * X ^ 4 + 11 * X ^ 4 * G - 2 * X ^ 5 + 11 * X ^ 5 * ((d⁄dX ℚ) G) + 3 * X ^ 6 * G + 2 * X ^ 7 * ((d⁄dX ℚ) G) - 7 * X ^ 7 * G - 4 * X ^ 8 * ((d⁄dX ℚ) G) + 2 * X ^ 8 * G + X ^ 9 * ((d⁄dX ℚ) G)) = 0 := by
    linear_combination (-X ^ 4 + 7 * X ^ 5 - 14 * X ^ 6 + 5 * X ^ 7 + 2 * X ^ 7 * T - 11 * X ^ 8 - 12 * X ^ 8 * T + 46 * X ^ 9 + 18 * X ^ 9 * T - 5 * X ^ 10 - 4 * X ^ 10 * T - 7 * X ^ 11 + 36 * X ^ 11 * T - 55 * X ^ 12 - 60 * X ^ 12 * T - 10 * X ^ 13 - 14 * X ^ 13 * T + 7 * X ^ 14 - 60 * X ^ 14 * T + 13 * X ^ 15 + 36 * X ^ 15 * T + 2 * X ^ 16 - 4 * X ^ 16 * T - 5 * X ^ 17 + 18 * X ^ 17 * T + X ^ 18 - 12 * X ^ 18 * T + 2 * X ^ 19 * T) * r_G_1 + (-2 * X ^ 7 + 12 * X ^ 8 - 18 * X ^ 9 + 4 * X ^ 10 - 36 * X ^ 11 + 60 * X ^ 12 + 14 * X ^ 13 + 60 * X ^ 14 - 36 * X ^ 15 + 4 * X ^ 16 - 18 * X ^ 17 + 12 * X ^ 18 - 2 * X ^ 19) * r_T_1 + (-X ^ 4 + 4 * X ^ 5 - 3 * X ^ 6 + 10 * X ^ 7 + 2 * X ^ 7 * T - 36 * X ^ 8 - 6 * X ^ 8 * T + 6 * X ^ 9 + 2 * X ^ 9 * T - 3 * X ^ 10 - 24 * X ^ 10 * T + 66 * X ^ 11 + 50 * X ^ 11 * T + 8 * X ^ 12 + 14 * X ^ 12 * T - 6 * X ^ 13 + 70 * X ^ 13 * T - 23 * X ^ 14 - 48 * X ^ 14 * T - 2 * X ^ 15 + 6 * X ^ 15 * T + 9 * X ^ 16 - 30 * X ^ 16 * T - 2 * X ^ 17 + 22 * X ^ 17 * T - 4 * X ^ 18 * T) * r_G_0 + (-6 * X ^ 6 + 32 * X ^ 7 - 42 * X ^ 8 + 8 * X ^ 9 - 60 * X ^ 10 + 80 * X ^ 11 + 14 * X ^ 12 + 40 * X ^ 13 - 12 * X ^ 14 + 6 * X ^ 16 - 8 * X ^ 17 + 2 * X ^ 18) * r_T_0
  exact (mul_eq_zero.mp key).resolve_left hM

set_option maxHeartbeats 4000000 in
theorem partI : type_of% @OMA.S_oeis_a182899_c2.main.1 := by
  intro T G h1 h2 n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  have hM : (-X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 6 * T - 9 * X ^ 7 - 8 * X ^ 7 * T + 11 * X ^ 8 + 4 * X ^ 8 * T + 9 * X ^ 9 + 6 * X ^ 10 + 22 * X ^ 10 * T - 3 * X ^ 11 - 3 * X ^ 12 + 4 * X ^ 12 * T + X ^ 13 - 8 * X ^ 13 * T + 2 * X ^ 14 * T : ℚ⟦X⟧) ≠ 0 := by
    have e : (-X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 6 * T - 9 * X ^ 7 - 8 * X ^ 7 * T + 11 * X ^ 8 + 4 * X ^ 8 * T + 9 * X ^ 9 + 6 * X ^ 10 + 22 * X ^ 10 * T - 3 * X ^ 11 - 3 * X ^ 12 + 4 * X ^ 12 * T + X ^ 13 - 8 * X ^ 13 * T + 2 * X ^ 14 * T : ℚ⟦X⟧) = X ^ 3 * (-1 + 5 * X - 5 * X ^ 2 - 2 * X ^ 3 + 2 * X ^ 3 * T - 9 * X ^ 4 - 8 * X ^ 4 * T + 11 * X ^ 5 + 4 * X ^ 5 * T + 9 * X ^ 6 + 6 * X ^ 7 + 22 * X ^ 7 * T - 3 * X ^ 8 - 3 * X ^ 9 + 4 * X ^ 9 * T + X ^ 10 - 8 * X ^ 10 * T + 2 * X ^ 11 * T) := by ring
    rw [e]
    apply mul_ne_zero (pow_ne_zero _ X_ne_zero)
    intro h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, map_add, map_sub, map_neg, map_pow, constantCoeff_X, map_ofNat, map_one,
      map_zero] at h2
    norm_num at h2
  have ode := ode T G (by linear_combination h1) (by linear_combination h2) hM
  have h := congrArg (coeff (k+8)) ode
  simp only [map_add,map_sub,map_zero,mul_assoc,←map_ofNat C,coeff_C_mul,
    coeff_succ_X_mul,coeff_X_pow,coeff_X_pow_mul'] at h
  cases k <;> simp [coeff_derivative] at h <;>
    simp <;> linear_combination h

end P182899i

namespace P182899ii

open OMA.S_oeis_a182899_c2

/-- All step lists of weight `n`. -/
def W : ℕ → Finset (List Step)
  | 0 => {[]}
  | 1 => ({[]} : Finset (List Step)).image (List.cons Step.h) ∪
      ({[]} : Finset (List Step)).image (List.cons Step.d)
  | n + 2 => ((W (n + 1)).image (List.cons Step.h) ∪ (W (n + 1)).image (List.cons Step.d)) ∪
      ((W n).image (List.cons Step.H) ∪ (W n).image (List.cons Step.u))

lemma weight_cons (s : Step) (l : List Step) : weight (s :: l) = s.wt + weight l := by
  simp [weight]

lemma height_cons (s : Step) (l : List Step) : height (s :: l) = s.dy + height l := by
  simp [height]

lemma weight_nil : weight [] = 0 := rfl
lemma height_nil : height [] = 0 := rfl

lemma weight_eq_zero (l : List Step) : weight l = 0 ↔ l = [] := by
  cases l with
  | nil => simp [weight_nil]
  | cons s l => rw [weight_cons]; cases s <;> simp [Step.wt]

lemma length_le_weight (l : List Step) : l.length ≤ weight l := by
  induction l with
  | nil => simp [weight_nil]
  | cons s l ih => rw [weight_cons]; cases s <;> simp [Step.wt] <;> omega

lemma mem_W (l : List Step) : ∀ n, l ∈ W n ↔ weight l = n := by
  induction l with
  | nil =>
    intro n
    rcases n with _ | _ | n <;> simp [W, weight_nil]
  | cons s l ih =>
    intro n
    rw [weight_cons]
    rcases n with _ | _ | n <;> cases s <;> simp [W, ih, Step.wt, weight_eq_zero] <;> omega

lemma sum_W1 {M : Type*} [AddCommMonoid M] (F : List Step → M) :
    ∑ l ∈ W 1, F l = F [Step.h] + F [Step.d] := by
  simp [W]

lemma sum_W2 {M : Type*} [AddCommMonoid M] (F : List Step → M) (n : ℕ) :
    ∑ l ∈ W (n + 2), F l = (∑ l ∈ W (n + 1), F (Step.h :: l) + ∑ l ∈ W (n + 1), F (Step.d :: l)) +
      (∑ l ∈ W n, F (Step.H :: l) + ∑ l ∈ W n, F (Step.u :: l)) := by
  have inj : ∀ s : Step, Set.InjOn (List.cons s) (↑(W n) : Set (List Step)) ∧
      Set.InjOn (List.cons s) (↑(W (n+1)) : Set (List Step)) :=
    fun s => ⟨fun a _ b _ h => List.cons_injective h, fun a _ b _ h => List.cons_injective h⟩
  rw [W, Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_image (inj _).2,
    Finset.sum_image (inj _).2, Finset.sum_image (inj _).1, Finset.sum_image (inj _).1]
  all_goals
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_union, Finset.mem_image] at ha hb
    aesop

/-- Paths of weight `n` from height `y` to the axis. -/
noncomputable def pC (n : ℕ) (y : ℤ) : ℚ := ∑ l ∈ W n, if y + height l = 0 then 1 else 0

/-- Their total number of returns. -/
noncomputable def rC (n : ℕ) (y : ℤ) : ℚ :=
  ∑ l ∈ W n, if y + height l = 0 then (returnsFrom y l : ℚ) else 0

lemma pC_step (m : ℕ) (y : ℤ) (s : Step) :
    (∑ l ∈ W m, if y + height (s :: l) = 0 then (1 : ℚ) else 0) = pC m (y + s.dy) := by
  unfold pC
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [height_cons, ← add_assoc]

lemma rC_step (m : ℕ) (y : ℤ) (s : Step) :
    (∑ l ∈ W m, if y + height (s :: l) = 0 then (returnsFrom y (s :: l) : ℚ) else 0) =
      rC m (y + s.dy) + (if y ≠ 0 ∧ y + s.dy = 0 then pC m (y + s.dy) else 0) := by
  unfold rC pC
  by_cases hc : y ≠ 0 ∧ y + s.dy = 0
  · rw [if_pos hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [height_cons, ← add_assoc, returnsFrom, if_pos hc]
    split_ifs <;> push_cast <;> ring
  · rw [if_neg hc, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [height_cons, ← add_assoc, returnsFrom, if_neg hc]
    simp

lemma sum_W0 {M : Type*} [AddCommMonoid M] (F : List Step → M) :
    ∑ l ∈ W 0, F l = F [] := by
  simp [W]

lemma pC_zero (y : ℤ) : pC 0 y = if y = 0 then 1 else 0 := by
  rw [pC, sum_W0]; simp [height_nil]

lemma rC_zero (y : ℤ) : rC 0 y = 0 := by
  simp [rC, sum_W0, height_nil, returnsFrom]

def RecP (f : ℕ → ℤ → ℚ) : Prop :=
  ∀ n y, f n y = (if n = 0 ∧ y = 0 then 1 else 0) +
    (if 1 ≤ n then f (n - 1) y + f (n - 1) (y - 1) else 0) +
    (if 2 ≤ n then f (n - 2) y + f (n - 2) (y + 1) else 0)

def RecR (p f : ℕ → ℤ → ℚ) : Prop :=
  ∀ n y, f n y =
    (if 1 ≤ n then f (n - 1) y + f (n - 1) (y - 1) + (if y = 1 then p (n - 1) 0 else 0) else 0) +
    (if 2 ≤ n then f (n - 2) y + f (n - 2) (y + 1) + (if y = -1 then p (n - 2) 0 else 0) else 0)

lemma recP_unique (f g : ℕ → ℤ → ℚ) (hf : RecP f) (hg : RecP g) : ∀ n y, f n y = g n y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y
    rw [hf, hg]
    rcases n with _ | _ | n
    · simp
    · simp [ih 0 (by omega)]
    · simp [ih n (by omega), ih (n + 1) (by omega)]

lemma recR_unique (p f g : ℕ → ℤ → ℚ) (hf : RecR p f) (hg : RecR p g) :
    ∀ n y, f n y = g n y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y
    rw [hf, hg]
    rcases n with _ | _ | n
    · simp
    · simp [ih 0 (by omega)]
    · simp [ih n (by omega), ih (n + 1) (by omega)]

lemma iff_h (y : ℤ) : (y ≠ 0 ∧ y + Step.h.dy = 0) ↔ False := by simp [Step.dy] <;> omega
lemma iff_H (y : ℤ) : (y ≠ 0 ∧ y + Step.H.dy = 0) ↔ False := by simp [Step.dy] <;> omega
lemma iff_u (y : ℤ) : (y ≠ 0 ∧ y + Step.u.dy = 0) ↔ y = -1 := by simp [Step.dy] <;> omega
lemma iff_d (y : ℤ) : (y ≠ 0 ∧ y + Step.d.dy = 0) ↔ y = 1 := by simp [Step.dy] <;> omega

lemma recP_pC : RecP pC := by
  intro n y
  rcases n with _ | _ | n
  · simp [pC_zero]
  · rw [pC, sum_W1, show (1 : ℕ) = 0 + 1 from rfl]
    have e := pC_step 0 y Step.h
    have e2 := pC_step 0 y Step.d
    rw [sum_W0] at e e2
    rw [e, e2]
    simp [Step.dy, sub_eq_add_neg]
  · rw [pC, sum_W2, pC_step, pC_step, pC_step, pC_step]
    simp [Step.dy, sub_eq_add_neg]
    try ring

lemma recR_rC : RecR pC rC := by
  intro n y
  rcases n with _ | _ | n
  · simp [rC_zero]
  · rw [rC, sum_W1]
    have e := rC_step 0 y Step.h
    have e2 := rC_step 0 y Step.d
    rw [sum_W0] at e e2
    rw [e, e2]; simp only [iff_h, iff_d, if_false]
    rcases eq_or_ne y 1 with rfl | h1
    · simp [Step.dy, rC_zero]
    · simp [Step.dy, rC_zero, h1]
  · rw [rC, sum_W2, rC_step, rC_step, rC_step, rC_step]
    simp only [iff_h, iff_d, iff_H, iff_u, if_false]
    rcases eq_or_ne y 1 with rfl | h1
    · simp [Step.dy, sub_eq_add_neg]; try ring
    rcases eq_or_ne y (-1) with rfl | h2
    · simp [Step.dy, sub_eq_add_neg]; try ring
    simp [Step.dy, sub_eq_add_neg, h1, h2]
    try ring


section cand

variable (T B : ℚ⟦X⟧)

/-- First passage from height `y` to the axis. -/
noncomputable def Fp (y : ℤ) : ℚ⟦X⟧ :=
  if 0 ≤ y then (X * T) ^ y.toNat else (X ^ 2 * T) ^ (-y).toNat

noncomputable def R0 : ℚ⟦X⟧ := 2 * X ^ 3 * T * B ^ 2

noncomputable def Pc (y : ℤ) : ℚ⟦X⟧ := Fp T y * B

noncomputable def Rc (y : ℤ) : ℚ⟦X⟧ := Fp T y * (R0 T B + if y = 0 then 0 else B)

lemma Pc_nat (k : ℕ) : Pc T B (k : ℤ) = (X * T) ^ k * B := by
  rw [Pc, Fp, if_pos (by omega)] <;> simp

lemma Pc_negnat (k : ℕ) : Pc T B (-(k : ℤ)) = (X ^ 2 * T) ^ k * B := by
  rcases k with _ | k
  · simp [Pc, Fp]
  · rw [Pc, Fp, if_neg (by omega)]; congr 2 <;> omega

lemma Rc_pos (k : ℕ) : Rc T B ((k : ℤ) + 1) = (X * T) ^ (k + 1) * (R0 T B + B) := by
  rw [Rc, Fp, if_pos (by omega), if_neg (by omega)]; congr 2 <;> omega

lemma Rc_neg (k : ℕ) : Rc T B (-((k : ℤ) + 1)) = (X ^ 2 * T) ^ (k + 1) * (R0 T B + B) := by
  rw [Rc, Fp, if_neg (by omega), if_neg (by omega)]; congr 2 <;> omega

lemma Rc_zero : Rc T B 0 = R0 T B := by simp [Rc, Fp]

variable {T B}

lemma Pid (hT : T = 1 + X * T + X ^ 2 * T + X ^ 3 * T ^ 2)
    (hB : B * (1 - X - X ^ 2 - 2 * X ^ 3 * T) = 1) (y : ℤ) :
    Pc T B y = (if y = 0 then 1 else 0) + X ^ 1 * (Pc T B y + Pc T B (y - 1)) +
      X ^ 2 * (Pc T B y + Pc T B (y + 1)) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = -((j : ℤ) + 1) := ⟨(-y - 1).toNat, by omega⟩
    rw [if_neg (by omega), show -((j : ℤ) + 1) - 1 = -((j + 2 : ℕ) : ℤ) by push_cast; ring,
      show -((j : ℤ) + 1) + 1 = -((j : ℕ) : ℤ) by push_cast; ring,
      show -((j : ℤ) + 1) = -((j + 1 : ℕ) : ℤ) by push_cast; ring,
      Pc_negnat, Pc_negnat, Pc_negnat]
    linear_combination (X ^ 2 * T) ^ j * B * X ^ 2 * hT
  · have a1 := Pc_nat T B 0
    have a2 := Pc_nat T B 1
    have a3 := Pc_negnat T B 1
    push_cast at a1 a2 a3
    rw [if_pos rfl, show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num, a1, a2, a3]
    linear_combination hB
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = (j : ℤ) + 1 := ⟨(y - 1).toNat, by omega⟩
    rw [if_neg (by omega), show (j : ℤ) + 1 - 1 = ((j : ℕ) : ℤ) by ring,
      show (j : ℤ) + 1 + 1 = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
      show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      Pc_nat, Pc_nat, Pc_nat]
    linear_combination (X * T) ^ j * B * X * hT

lemma Rid (hT : T = 1 + X * T + X ^ 2 * T + X ^ 3 * T ^ 2)
    (hB : B * (1 - X - X ^ 2 - 2 * X ^ 3 * T) = 1) (y : ℤ) :
    Rc T B y = X ^ 1 * (Rc T B y + Rc T B (y - 1) + if y = 1 then Pc T B 0 else 0) +
      X ^ 2 * (Rc T B y + Rc T B (y + 1) + if y = -1 then Pc T B 0 else 0) := by
  have p0 : Pc T B 0 = B := by simpa using Pc_nat T B 0
  rcases lt_trichotomy y (-1) with hy | rfl | hy
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = -((j : ℤ) + 2) := ⟨(-y - 2).toNat, by omega⟩
    rw [if_neg (show ¬ (-((j : ℤ) + 2) = 1) by omega), if_neg (show ¬ (-((j : ℤ) + 2) = -1) by omega),
      show -((j : ℤ) + 2) - 1 = -(((j + 2 : ℕ) : ℤ) + 1) by push_cast; ring,
      show -((j : ℤ) + 2) + 1 = -(((j : ℕ) : ℤ) + 1) by push_cast; ring,
      show -((j : ℤ) + 2) = -(((j + 1 : ℕ) : ℤ) + 1) by push_cast; ring,
      Rc_neg, Rc_neg, Rc_neg]
    linear_combination (X ^ 2 * T) ^ (j + 1) * (R0 T B + B) * X ^ 2 * hT
  · have a1 := Rc_neg T B 0
    have a2 := Rc_neg T B 1
    push_cast at a1 a2
    rw [if_neg (by norm_num), if_pos rfl, show (-1 : ℤ) - 1 = -2 by norm_num,
      show (-1 : ℤ) + 1 = 0 by norm_num, a1, a2, Rc_zero, p0]
    linear_combination (R0 T B + B) * X ^ 2 * hT
  rcases lt_trichotomy y 1 with hy' | rfl | hy'
  · obtain rfl : y = 0 := by omega
    have a1 := Rc_neg T B 0
    have a2 := Rc_pos T B 0
    push_cast at a1 a2
    rw [if_neg (by norm_num), if_neg (by norm_num), show (0 : ℤ) - 1 = -1 by norm_num,
      show (0 : ℤ) + 1 = 1 by norm_num, a1, a2, Rc_zero]
    simp only [R0]
    linear_combination 2 * X ^ 3 * T * B * hB
  · have a1 := Rc_pos T B 0
    have a2 := Rc_pos T B 1
    push_cast at a1 a2
    rw [if_pos rfl, if_neg (by norm_num), show (1 : ℤ) - 1 = 0 by norm_num,
      show (1 : ℤ) + 1 = 2 by norm_num, a1, a2, Rc_zero, p0]
    linear_combination (R0 T B + B) * X * hT
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = (j : ℤ) + 2 := ⟨(y - 2).toNat, by omega⟩
    rw [if_neg (show ¬ ((j : ℤ) + 2 = 1) by omega), if_neg (show ¬ ((j : ℤ) + 2 = -1) by omega),
      show (j : ℤ) + 2 - 1 = ((j : ℕ) : ℤ) + 1 by ring,
      show (j : ℤ) + 2 + 1 = ((j + 2 : ℕ) : ℤ) + 1 by push_cast; ring,
      show (j : ℤ) + 2 = ((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      Rc_pos, Rc_pos, Rc_pos]
    linear_combination (X * T) ^ (j + 1) * (R0 T B + B) * X * hT

lemma recP_cP (hT : T = 1 + X * T + X ^ 2 * T + X ^ 3 * T ^ 2)
    (hB : B * (1 - X - X ^ 2 - 2 * X ^ 3 * T) = 1) :
    RecP (fun n y => coeff n (Pc T B y)) := by
  intro n y
  have h := congrArg (coeff n) (Pid hT hB y)
  beta_reduce
  rw [h]
  simp only [map_add, coeff_X_pow_mul']
  rcases eq_or_ne y 0 with rfl | hy
  · rcases n with _ | n <;> simp
  · simp [hy]

lemma recR_cR (hT : T = 1 + X * T + X ^ 2 * T + X ^ 3 * T ^ 2)
    (hB : B * (1 - X - X ^ 2 - 2 * X ^ 3 * T) = 1) :
    RecR (fun n y => coeff n (Pc T B y)) (fun n y => coeff n (Rc T B y)) := by
  intro n y
  have h := congrArg (coeff n) (Rid hT hB y)
  beta_reduce
  rw [h]
  simp only [map_add, coeff_X_pow_mul', apply_ite (coeff _), map_zero]

end cand

lemma L_eq (n : ℕ) : L n = (W n).filter (fun l => height l = 0) := by
  ext l
  simp only [L, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and, mem_W]
  constructor
  · rintro ⟨_, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨l.length, by have := length_le_weight l; omega, l.get, List.ofFn_get l⟩, h1, h2⟩

theorem partII : type_of% @OMA.S_oeis_a182899_c2.main.2 := by
  intro T G hT hG n
  obtain ⟨B, hB⟩ : ∃ B : ℚ⟦X⟧, B * (1 - X - X ^ 2 - 2 * X ^ 3 * T) = 1 :=
    ⟨_, PowerSeries.inv_mul_cancel _ (by simp)⟩
  have hGR : G = R0 T B := by
    have hQ : ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have := congrArg constantCoeff h
      simp at this
    apply mul_right_cancel₀ hQ
    rw [hG, R0]
    linear_combination (-2 * X ^ 3 * T * (B * (1 - X - X ^ 2 - 2 * X ^ 3 * T) + 1)) * hB +
      (-8 * X ^ 6 * T * B ^ 2) * hT
  have e1 := recP_unique _ _ recP_pC (recP_cP hT hB)
  have hp : (fun n y => coeff n (Pc T B y)) = pC :=
    funext fun n => funext fun y => (e1 n y).symm
  have hR := recR_cR hT hB
  rw [hp] at hR
  have e2 := recR_unique pC rC _ recR_rC hR n 0
  rw [hGR, ← Rc_zero, ← e2, rC, L_eq, Finset.sum_filter]
  push_cast
  simp

end P182899ii

theorem OMA.solution : type_of% @OMA.S_oeis_a182899_c2.main :=
  ⟨P182899i.partI, P182899ii.partII⟩
