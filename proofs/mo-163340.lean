import OMAStatements.S_mo_163340
import Mathlib
-- Credit: @pankajarm

namespace OMA.X169W2U

open OMA.S_mo_163340

theorem sumRange_eq (m : Nat) (h : Nat → Int) :
    sumRange m h = ∑ i ∈ Finset.range m, h i := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem step_sum (M : UrnMatrix) (s d : ℕ) (P : BivarPoly) (hb : isBalanced M s)
    (w : ℕ → ℕ → ℤ) :
    ∑ a ∈ Finset.range (d + s + 1), w a (d + s - a) * urnStep M P a (d + s - a) =
      ∑ a ∈ Finset.range (d + 1), ((a : ℤ) * w (a + M.αp1 - 1) (d - a + M.β) * P a (d - a)) +
      ∑ a ∈ Finset.range (d + 1),
        (((d - a : ℕ) : ℤ) * w (a + M.γ) (d - a + M.δp1 - 1) * P a (d - a)) := by
  obtain ⟨h1, h2⟩ := hb
  simp only [urnStep, mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_bij_ne_zero (fun a _ _ => a + 1 - M.αp1)
    · intro a ha hne
      have hc : M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a := by
        by_contra hc; exact hne (by rw [if_neg hc, mul_zero])
      simp only [Finset.mem_range] at ha ⊢; omega
    · intro a1 ha1 hne1 a2 ha2 hne2 heq
      have hc1 : M.αp1 ≤ a1 + 1 ∧ M.β ≤ d + s - a1 := by
        by_contra hc; exact hne1 (by rw [if_neg hc, mul_zero])
      have hc2 : M.αp1 ≤ a2 + 1 ∧ M.β ≤ d + s - a2 := by
        by_contra hc; exact hne2 (by rw [if_neg hc, mul_zero])
      omega
    · intro b hb hne
      have hb' : b ≠ 0 ∨ 1 ≤ M.αp1 := by
        by_contra hc
        push Not at hc
        apply hne; rw [hc.1]; simp
      simp only [Finset.mem_range] at hb
      refine ⟨b + M.αp1 - 1, ?_, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · have hc : M.αp1 ≤ b + M.αp1 - 1 + 1 ∧ M.β ≤ d + s - (b + M.αp1 - 1) := by omega
        rw [if_pos hc]
        have e1 : b + M.αp1 - 1 + 1 - M.αp1 = b := by omega
        have e2 : d + s - (b + M.αp1 - 1) - M.β = d - b := by omega
        rw [e1, e2]
        intro h0
        apply hne
        have e3 : b + M.αp1 - 1 = b + M.αp1 - 1 := rfl
        have e4 : d + s - (b + M.αp1 - 1) = d - b + M.β := by omega
        rw [e4] at h0
        rw [← h0]; ring
      · omega
    · intro a ha hne
      have hc : M.αp1 ≤ a + 1 ∧ M.β ≤ d + s - a := by
        by_contra hc; exact hne (by rw [if_neg hc, mul_zero])
      simp only [Finset.mem_range] at ha
      rw [if_pos hc]
      have e1 : a + 1 - M.αp1 + M.αp1 - 1 = a := by omega
      have e2 : d - (a + 1 - M.αp1) + M.β = d + s - a := by omega
      have e3 : d + s - a - M.β = d - (a + 1 - M.αp1) := by omega
      rw [e1, e2, e3]; ring
  · apply Finset.sum_bij_ne_zero (fun a _ _ => a - M.γ)
    · intro a ha hne
      have hc : M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 := by
        by_contra hc; exact hne (by rw [if_neg hc, mul_zero])
      simp only [Finset.mem_range] at ha ⊢; omega
    · intro a1 ha1 hne1 a2 ha2 hne2 heq
      have hc1 : M.γ ≤ a1 ∧ M.δp1 ≤ d + s - a1 + 1 := by
        by_contra hc; exact hne1 (by rw [if_neg hc, mul_zero])
      have hc2 : M.γ ≤ a2 ∧ M.δp1 ≤ d + s - a2 + 1 := by
        by_contra hc; exact hne2 (by rw [if_neg hc, mul_zero])
      omega
    · intro b hb hne
      have hb' : b < d ∨ 1 ≤ M.δp1 := by
        by_contra hc
        push Not at hc
        apply hne
        have : d - b = 0 := by omega
        rw [this]; simp
      simp only [Finset.mem_range] at hb
      refine ⟨b + M.γ, ?_, ?_, ?_⟩
      · simp only [Finset.mem_range]; omega
      · have hc : M.γ ≤ b + M.γ ∧ M.δp1 ≤ d + s - (b + M.γ) + 1 := by omega
        rw [if_pos hc]
        have e1 : b + M.γ - M.γ = b := by omega
        have e2 : d + s - (b + M.γ) + 1 - M.δp1 = d - b := by omega
        rw [e1, e2]
        intro h0
        apply hne
        have e4 : d + s - (b + M.γ) = d - b + M.δp1 - 1 := by omega
        rw [e4] at h0
        rw [← h0]; ring
      · omega
    · intro a ha hne
      have hc : M.γ ≤ a ∧ M.δp1 ≤ d + s - a + 1 := by
        by_contra hc; exact hne (by rw [if_neg hc, mul_zero])
      simp only [Finset.mem_range] at ha
      rw [if_pos hc]
      have e1 : a - M.γ + M.γ = a := by omega
      have e2 : d - (a - M.γ) + M.δp1 - 1 = d + s - a := by omega
      have e3 : d + s - a + 1 - M.δp1 = d - (a - M.γ) := by omega
      rw [e1, e2, e3]; ring

theorem mass_step (M : UrnMatrix) (s d : ℕ) (P : BivarPoly) (hb : isBalanced M s) :
    totalMass (d + s) (urnStep M P) = (d : ℤ) * totalMass d P := by
  unfold totalMass
  rw [sumRange_eq, sumRange_eq]
  have := step_sum M s d P hb (fun _ _ => 1)
  simp only [one_mul] at this
  rw [this, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Finset.mem_range] at ha
  rw [← add_mul]
  congr 1
  push_cast [Nat.le_of_lt_succ ha]
  ring

theorem red_step (M : UrnMatrix) (s d : ℕ) (P : BivarPoly) (hb : isBalanced M s) :
    redMoment (d + s) (urnStep M P) =
      ((d : Int) + ((M.αp1 : Int) - 1) - (M.γ : Int)) * redMoment d P +
        (M.γ : Int) * (d : Int) * totalMass d P := by
  unfold redMoment totalMass
  rw [sumRange_eq, sumRange_eq, sumRange_eq]
  have := step_sum M s d P hb (fun a _ => (a : ℤ))
  rw [this, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Finset.mem_range] at ha
  rcases Nat.eq_zero_or_pos (a + M.αp1) with h0 | h0
  · have ha0 : a = 0 := by omega
    have hp : M.αp1 = 0 := by omega
    subst ha0
    rw [hp, Nat.sub_zero]
    push_cast
    ring
  · have e : ((a + M.αp1 - 1 : ℕ) : ℤ) = (a : ℤ) + M.αp1 - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [Nat.le_of_lt_succ ha]
    rw [e]
    ring

theorem homog_step (M : UrnMatrix) (s d : ℕ) (P : BivarPoly) (hb : isBalanced M s)
    (hP : isHomog d P) : isHomog (d + s) (urnStep M P) := by
  obtain ⟨h1, h2⟩ := hb
  intro a b hab
  unfold urnStep
  split_ifs with c1 c2 c2
  · rw [hP, hP, mul_zero, mul_zero, add_zero] <;> omega
  · rw [hP, mul_zero, add_zero]; omega
  · rw [hP, mul_zero, zero_add]; omega
  · simp

theorem part1 (M : UrnMatrix) (s a0 b0 n : Nat) (hb : isBalanced M s) :
    isHomog (a0 + b0 + n * s) (urnHist M a0 b0 n) ∧
      totalMass (a0 + b0 + n * s) (urnHist M a0 b0 n) = risingStep (a0 + b0) s n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro a b hab
      simp only [urnHist, initUrn]
      rw [if_neg]; omega
    · simp only [urnHist, Nat.zero_mul, Nat.add_zero, risingStep, totalMass]
      rw [sumRange_eq]
      rw [Finset.sum_eq_single a0]
      · simp [initUrn]
      · intro b _ hb0
        simp [initUrn, hb0]
      · intro h; simp at h
  | succ n ih =>
    have e : a0 + b0 + (n + 1) * s = (a0 + b0 + n * s) + s := by ring
    rw [e]
    refine ⟨homog_step M s _ _ hb ih.1, ?_⟩
    show totalMass (a0 + b0 + n * s + s) (urnStep M (urnHist M a0 b0 n)) = _
    rw [mass_step M s _ _ hb, ih.2]
    simp only [risingStep]

theorem binom_eq (n k : ℕ) : binom n k = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k => simp only [binom, ih, Nat.choose_succ_succ]; push_cast; ring

theorem rising_one (a0 k : ℕ) : risingStep a0 1 (k + 1) = ((a0 + k : ℕ) : ℤ) * risingStep a0 1 k := by
  simp [risingStep]

theorem polya_step (P : BivarPoly) (a b : ℕ) : urnStep polyaUrn P a b =
    (if 1 ≤ a then ((a - 1 : ℕ) : ℤ) * P (a - 1) b else 0) +
      (if 1 ≤ b then ((b - 1 : ℕ) : ℤ) * P a (b - 1) else 0) := by
  unfold urnStep polyaUrn
  dsimp only
  have e1 : a + 1 - 2 = a - 1 := by omega
  have e2 : b + 1 - 2 = b - 1 := by omega
  simp only [show (2 ≤ a + 1 ∧ 0 ≤ b) ↔ 1 ≤ a from by omega,
    show (0 ≤ a ∧ 2 ≤ b + 1) ↔ 1 ≤ b from by omega, e1, e2, Nat.sub_zero]

theorem polya_zero (a0 b0 n a b : ℕ) (h : a < a0 ∨ b < b0) :
    urnHist polyaUrn a0 b0 n a b = 0 := by
  induction n generalizing a b with
  | zero => simp only [urnHist, initUrn]; rw [if_neg]; omega
  | succ n ih =>
    show urnStep polyaUrn (urnHist polyaUrn a0 b0 n) a b = 0
    rw [polya_step, ih, ih]
    · simp
    · omega
    · omega

theorem polya_formula (a0 b0 n : ℕ) : ∀ k m : ℕ,
    urnHist polyaUrn a0 b0 n (a0 + k) (b0 + m) =
      if k + m = n then binom n k * risingStep a0 1 k * risingStep b0 1 m else 0 := by
  induction n with
  | zero =>
    intro k m
    simp only [urnHist, initUrn]
    by_cases hk : k + m = 0
    · have hk0 : k = 0 := by omega
      have hm0 : m = 0 := by omega
      subst hk0 hm0; simp [binom, risingStep]
    · rw [if_neg (by omega), if_neg hk]
  | succ n ih =>
    intro k m
    show urnStep polyaUrn (urnHist polyaUrn a0 b0 n) (a0 + k) (b0 + m) = _
    rw [polya_step]
    have T1 : (if 1 ≤ a0 + k then ((a0 + k - 1 : ℕ) : ℤ) *
        urnHist polyaUrn a0 b0 n (a0 + k - 1) (b0 + m) else 0) =
        if k = 0 then 0 else
          (if k - 1 + m = n then binom n (k - 1) * risingStep a0 1 k * risingStep b0 1 m else 0) := by
      rcases k with _ | k
      · rw [if_pos rfl]
        split_ifs with h
        · rw [polya_zero]
          · simp
          · omega
        · rfl
      · rw [if_pos (by omega)]
        have e : a0 + (k + 1) - 1 = a0 + k := by omega
        rw [e, ih, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
        split_ifs
        · rw [rising_one]; ring
        · simp
    have T2 : (if 1 ≤ b0 + m then ((b0 + m - 1 : ℕ) : ℤ) *
        urnHist polyaUrn a0 b0 n (a0 + k) (b0 + m - 1) else 0) =
        if m = 0 then 0 else
          (if k + (m - 1) = n then binom n k * risingStep a0 1 k * risingStep b0 1 m else 0) := by
      rcases m with _ | m
      · rw [if_pos rfl]
        split_ifs with h
        · rw [polya_zero]
          · simp
          · omega
        · rfl
      · rw [if_pos (by omega)]
        have e : b0 + (m + 1) - 1 = b0 + m := by omega
        rw [e, ih, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
        split_ifs
        · rw [rising_one]; ring
        · simp
    rw [T1, T2]
    have bz : ∀ j, binom n (n + 1 + j) = 0 := by
      intro j; rw [binom_eq, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have bz' : binom n (n + 1) = 0 := bz 0
    clear ih T1 T2 bz
    rcases k with _ | k <;> rcases m with _ | m <;>
      simp only [Nat.add_sub_cancel, zero_add, add_zero, Nat.succ_ne_zero, if_true, if_false,
        Nat.zero_sub] <;>
      split_ifs <;> (try simp_all [binom]) <;> (try omega) <;> ring

theorem rising_fact (k : ℕ) : risingStep 1 1 k = (k.factorial : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rising_one, ih, Nat.factorial_succ]; push_cast; ring

theorem rising_zero_step (d n : ℕ) : risingStep d 0 n = (d : ℤ) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [risingStep, ih, pow_succ]; ring

theorem ehr_bal : isBalanced ehrenfestUrn 0 := ⟨rfl, rfl⟩

theorem part5 (a0 b0 n : ℕ) :
    totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) = ((a0 + b0 : ℕ) : Int) ^ n ∧
    2 * redMoment (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) -
        ((a0 + b0 : ℕ) : Int) * totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) =
      (((a0 + b0 : ℕ) : Int) - 2) ^ n * (2 * (a0 : Int) - ((a0 + b0 : ℕ) : Int)) := by
  have hm : ∀ n, totalMass (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) =
      ((a0 + b0 : ℕ) : Int) ^ n := by
    intro n
    have := (part1 ehrenfestUrn 0 a0 b0 n ehr_bal).2
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, rising_zero_step]
  refine ⟨hm n, ?_⟩
  induction n with
  | zero =>
    rw [hm 0]
    simp only [urnHist, redMoment, pow_zero, one_mul, mul_one]
    rw [sumRange_eq, Finset.sum_eq_single a0]
    · simp [initUrn]
    · intro b _ hb0
      simp [initUrn, hb0]
    · intro h; simp at h
  | succ n ih =>
    have hr := red_step ehrenfestUrn 0 (a0 + b0) (urnHist ehrenfestUrn a0 b0 n) ehr_bal
    simp only [Nat.add_zero] at hr
    show 2 * redMoment (a0 + b0) (urnStep ehrenfestUrn (urnHist ehrenfestUrn a0 b0 n)) -
      _ * totalMass (a0 + b0) (urnStep ehrenfestUrn (urnHist ehrenfestUrn a0 b0 n)) = _
    have hm1 := hm (n + 1)
    simp only [urnHist] at hm1
    rw [hr, hm1, hm n]
    rw [hm n] at ih
    have q1 : (ehrenfestUrn.αp1 : ℤ) = 0 := rfl
    have q2 : (ehrenfestUrn.γ : ℤ) = 1 := rfl
    rw [q1, q2]
    linear_combination (((a0 + b0 : ℕ) : ℤ) - 2) * ih

end OMA.X169W2U

open OMA.S_mo_163340 OMA.X169W2U in
theorem OMA.solution : type_of% @OMA.S_mo_163340.main := by
  refine ⟨fun M s a0 b0 n hb => part1 M s a0 b0 n hb,
    fun M s d P hb _ => red_step M s d P hb, ?_, ?_, ?_, ?_⟩
  · intro a0 b0 n k hk
    rw [polya_formula, if_pos (by omega)]
  · intro n k hk
    rw [polya_formula, if_pos (by omega), binom_eq, rising_fact, rising_fact, rising_fact]
    have := Nat.choose_mul_factorial_mul_factorial hk
    rw [← this]; push_cast; ring
  · intro a0 b0 n
    exact part5 a0 b0 n
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
