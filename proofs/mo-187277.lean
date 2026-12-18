import OMAStatements.S_mo_187277
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_187277_Proof

open OMA.S_mo_187277

/-! ### Part 1: Laurent polynomial evaluations and Fox–Milnor obstructions -/

private lemma signPow_sq (e : Int) : signPow e * signPow e = 1 := by
  unfold signPow; split <;> decide

private lemma signPow_neg (e : Int) : signPow (-e) = signPow e := by
  unfold signPow
  have h : (-e) % 2 = 0 ↔ e % 2 = 0 := by omega
  by_cases h0 : e % 2 = 0
  · simp [h0, h.mpr h0]
  · simp [h0, mt h.mp h0]

private lemma signPow_add (a b : Int) : signPow (a + b) = signPow a * signPow b := by
  unfold signPow
  have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases h1 with ha | ha <;> rcases h2 with hb | hb <;>
    simp [ha, hb, show (a + b) % 2 = (a % 2 + b % 2) % 2 by omega]

private lemma coeff_append (p q : LPoly) (k : Int) :
    coeff (p ++ q) k = coeff p k + coeff q k := by
  induction p with
  | nil => simp [coeff]
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [List.cons_append, coeff, ih]
    ring

private lemma eval1_append (p q : LPoly) : eval1 (p ++ q) = eval1 p + eval1 q := by
  induction p with
  | nil => simp [eval1]
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [List.cons_append, eval1, ih]
    ring

private lemma evalNeg1_append (p q : LPoly) : evalNeg1 (p ++ q) = evalNeg1 p + evalNeg1 q := by
  induction p with
  | nil => simp [evalNeg1]
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [List.cons_append, evalNeg1, ih]
    ring

private lemma eval1_eq_sum_coeff (p : LPoly) (S : Finset Int)
    (hS : ∀ x ∈ p, x.2 ∈ S) :
    eval1 p = ∑ k ∈ S, coeff p k := by
  induction p with
  | nil => simp [eval1, coeff]
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [eval1, coeff, Finset.sum_add_distrib]
    rw [ih (fun y hy => hS y (List.mem_cons_of_mem _ hy))]
    congr 1
    rw [Finset.sum_eq_single e]
    · simp
    · intro k _ hke; simp [hke.symm]
    · intro hne; exact absurd (hS (c, e) (List.mem_cons_self ..)) hne

private lemma evalNeg1_eq_sum_coeff (p : LPoly) (S : Finset Int)
    (hS : ∀ x ∈ p, x.2 ∈ S) :
    evalNeg1 p = ∑ k ∈ S, coeff p k * signPow k := by
  induction p with
  | nil => simp [evalNeg1, coeff]
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [evalNeg1, coeff, add_mul, Finset.sum_add_distrib]
    rw [ih (fun y hy => hS y (List.mem_cons_of_mem _ hy))]
    congr 1
    rw [Finset.sum_eq_single e]
    · simp
    · intro k _ hke; simp [hke.symm]
    · intro hne; exact absurd (hS (c, e) (List.mem_cons_self ..)) hne

private lemma eval1_congr {p q : LPoly} (h : lEq p q) : eval1 p = eval1 q := by
  let S : Finset Int := (p.map Prod.snd).toFinset ∪ (q.map Prod.snd).toFinset
  have hp : ∀ x ∈ p, x.2 ∈ S := fun x hx =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  have hq : ∀ x ∈ q, x.2 ∈ S := fun x hx =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  rw [eval1_eq_sum_coeff p S hp, eval1_eq_sum_coeff q S hq]
  exact Finset.sum_congr rfl (fun k _ => h k)

private lemma evalNeg1_congr {p q : LPoly} (h : lEq p q) : evalNeg1 p = evalNeg1 q := by
  let S : Finset Int := (p.map Prod.snd).toFinset ∪ (q.map Prod.snd).toFinset
  have hp : ∀ x ∈ p, x.2 ∈ S := fun x hx =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  have hq : ∀ x ∈ q, x.2 ∈ S := fun x hx =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))
  rw [evalNeg1_eq_sum_coeff p S hp, evalNeg1_eq_sum_coeff q S hq]
  exact Finset.sum_congr rfl (fun k _ => by rw [h k])

private lemma evalNeg1_lNeg (p : LPoly) : evalNeg1 (lNeg p) = -(evalNeg1 p) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [lNeg, List.map_cons, evalNeg1] at ih ⊢
    rw [ih]; ring

private lemma evalNeg1_lShift (d : Int) (p : LPoly) :
    evalNeg1 (lShift d p) = signPow d * evalNeg1 p := by
  induction p with
  | nil => simp [lShift, evalNeg1]
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [lShift, List.map_cons, evalNeg1, signPow_add] at ih ⊢
    rw [ih]; ring

private lemma evalNeg1_lInv (p : LPoly) : evalNeg1 (lInv p) = evalNeg1 p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [lInv, List.map_cons, evalNeg1, signPow_neg] at ih ⊢
    rw [ih]

private lemma evalNeg1_lMul (p q : LPoly) : evalNeg1 (lMul p q) = evalNeg1 p * evalNeg1 q := by
  induction p with
  | nil => simp [lMul, evalNeg1]
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    have hmap : evalNeg1 (q.map fun y => (c * y.1, e + y.2)) = c * signPow e * evalNeg1 q := by
      clear ih
      induction q with
      | nil => simp [evalNeg1]
      | cons y ys ihy =>
        rcases y with ⟨c', e'⟩
        simp only [List.map_cons, evalNeg1, signPow_add] at ihy ⊢
        rw [ihy]; ring
    simp only [lMul, evalNeg1_append, hmap, ih, evalNeg1]
    ring

private lemma eval1_mod2_eq_evalNeg1_mod2 (p : LPoly) :
    eval1 p % 2 = evalNeg1 p % 2 := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨c, e⟩
    simp only [eval1, evalNeg1]
    unfold signPow
    split <;> omega

private lemma part1a (Δ : LPoly) (h : isFoxMilnor Δ) :
    ∃ s : Int, evalNeg1 Δ = s * s ∨ evalNeg1 Δ = -(s * s) := by
  rcases h with ⟨f, k, hpos | hneg⟩
  · refine ⟨evalNeg1 f, ?_⟩
    have hev := evalNeg1_congr hpos
    rw [evalNeg1_lShift, evalNeg1_lMul, evalNeg1_lInv] at hev
    rw [hev]
    unfold signPow
    split
    · left; ring
    · right; ring
  · refine ⟨evalNeg1 f, ?_⟩
    have hev := evalNeg1_congr hneg
    rw [evalNeg1_lNeg, evalNeg1_lShift, evalNeg1_lMul, evalNeg1_lInv] at hev
    rw [hev]
    unfold signPow
    split
    · right; ring
    · left; ring

private lemma part1b (Δ : LPoly) (h1 : eval1 Δ = 1 ∨ eval1 Δ = -1) (hfm : isFoxMilnor Δ) :
    ∃ s : Int, (evalNeg1 Δ = s * s ∨ evalNeg1 Δ = -(s * s)) ∧ (s * s) % 8 = 1 := by
  rcases part1a Δ hfm with ⟨s, hs⟩
  refine ⟨s, hs, ?_⟩
  have hodd_ev : evalNeg1 Δ % 2 = 1 := by
    have hmod := eval1_mod2_eq_evalNeg1_mod2 Δ
    rcases h1 with h | h <;> rw [h] at hmod <;> omega
  have hodd_s : s % 2 = 1 := by
    by_contra hne
    have h0 : s % 2 = 0 := by omega
    have hsq0 : (s * s) % 2 = 0 := by rw [Int.mul_emod, h0]; decide
    rcases hs with h | h <;> rw [h] at hodd_ev <;> omega
  have hmod8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
  have hmul : (s * s) % 8 = ((s % 8) * (s % 8)) % 8 := Int.mul_emod s s 8
  rw [hmul]
  rcases hmod8 with h | h | h | h <;> rw [h] <;> decide

/-! ### Part 2: Exact classification of twist-knot Alexander polynomials -/

private lemma hasPronic_iff (k r : Nat) :
    hasPronic k r = true ↔ ∃ m : Nat, m ≤ r ∧ m * (m + 1) = k := by
  induction r with
  | zero =>
    simp only [hasPronic, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨0, Nat.le_refl 0, h⟩
    · rintro ⟨m, hm, hmk⟩
      have : m = 0 := by omega
      subst this; exact hmk
  | succ r ih =>
    simp only [hasPronic, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨m, hm, hmk⟩)
      · exact ⟨r + 1, Nat.le_refl _, h⟩
      · exact ⟨m, by omega, hmk⟩
    · rintro ⟨m, hm, hmk⟩
      by_cases heq : m = r + 1
      · left; subst heq; exact hmk
      · right; exact ⟨m, by omega, hmk⟩

private lemma isNegPronic_iff (a : Int) :
    isNegPronic a = true ↔ ∃ m : Nat, a = -((m : Int) * ((m : Int) + 1)) := by
  unfold isNegPronic
  by_cases ha : a ≤ 0
  · rw [if_pos ha, hasPronic_iff]
    constructor
    · rintro ⟨m, _, hm⟩
      refine ⟨m, ?_⟩
      have h1 : ((m * (m + 1) : Nat) : Int) = -a := by omega
      push_cast at h1
      omega
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_, ?_⟩
      · have h1 : m ≤ m * (m + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos m)
        have h2 : (-(-((m : Int) * ((m : Int) + 1)))).toNat = m * (m + 1) := by
          have : -(-((m : Int) * ((m : Int) + 1))) = ((m * (m + 1) : Nat) : Int) := by
            push_cast; ring
          rw [this, Int.toNat_natCast]
        omega
      · have : -(-((m : Int) * ((m : Int) + 1))) = ((m * (m + 1) : Nat) : Int) := by
          push_cast; ring
        rw [this, Int.toNat_natCast]
  · rw [if_neg ha]
    constructor
    · intro h; cases h
    · rintro ⟨m, rfl⟩
      have hpos : (0 : Int) ≤ (m : Int) * ((m : Int) + 1) :=
        Int.mul_nonneg (by omega) (by omega)
      omega

private lemma part2_iff (a : Int) :
    isFoxMilnor (twistAlex a) ↔ ∃ m : Nat, a = -((m : Int) * ((m : Int) + 1)) := by
  constructor
  · intro hfm
    have hev1 : eval1 (twistAlex a) = 1 := by simp [twistAlex, eval1]; ring
    have hevn1 : evalNeg1 (twistAlex a) = 1 - 4 * a := by
      simp [twistAlex, evalNeg1, signPow]; ring
    rcases part1b (twistAlex a) (Or.inl hev1) hfm with ⟨s, hs, hs8⟩
    rw [hevn1] at hs
    rcases hs with hpos | hneg
    · have hs_odd : s.natAbs % 2 = 1 := by
        have hsq : ((s.natAbs ^ 2 : Nat) : Int) = s * s := by
          rw [Nat.cast_pow, Int.natAbs_sq]; ring
        have hmod : s.natAbs % 2 = 0 ∨ s.natAbs % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · obtain ⟨t, ht⟩ : ∃ t, s.natAbs = 2 * t := ⟨s.natAbs / 2, by omega⟩
          rw [ht] at hsq
          have h4 : (s * s) % 4 = 0 := by
            have hmul : s * s = 4 * ((t : Int) * (t : Int)) := by
              rw [← hsq]; push_cast; ring
            rw [hmul, Int.mul_emod_right]
          omega
        · exact h1
      let m := s.natAbs / 2
      have hsm : s.natAbs = 2 * m + 1 := by omega
      have hsq : s * s = (2 * (m : Int) + 1) * (2 * (m : Int) + 1) := by
        have h1 : ((s.natAbs ^ 2 : Nat) : Int) = s * s := by
          rw [Nat.cast_pow, Int.natAbs_sq]; ring
        rw [← h1, hsm]; push_cast; ring
      refine ⟨m, ?_⟩
      have hcalc : 1 - 4 * a = 1 + 4 * ((m : Int) * ((m : Int) + 1)) := by
        rw [hpos, hsq]; ring
      omega
    · exfalso
      have hmod4 : (1 - 4 * a) % 4 = 1 := by omega
      have hmod4' : (-(s * s)) % 4 = 3 := by omega
      rw [hneg] at hmod4
      omega
  · rintro ⟨m, rfl⟩
    let f : LPoly := [((m : Int) + 1, 1), (-(m : Int), 0)]
    refine ⟨f, 0, Or.inl ?_⟩
    intro k
    simp only [twistAlex, lShift, lMul, lInv, f, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, coeff]
    by_cases h1 : k = 1
    · subst h1; simp; ring
    · by_cases h0 : k = 0
      · subst h0; simp; ring
      · by_cases hm1 : k = -1
        · subst hm1; simp
        · simp [show (1 : Int) ≠ k by omega, show (0 : Int) ≠ k by omega,
            show (-1 : Int) ≠ k by omega]

/-! ### Part 3: Prime knot obstructions for `3 ≤ n ≤ 6` -/

private lemma not_sq_of_val {Δ : LPoly} {v : Int} (hv : evalNeg1 Δ = v)
    (hno : ∀ s : Int, v ≠ s * s ∧ v ≠ -(s * s)) : ¬ isFoxMilnor Δ := by
  intro hfm
  rcases part1a Δ hfm with ⟨s, h | h⟩
  · exact (hno s).1 (hv.symm.trans h)
  · exact (hno s).2 (hv.symm.trans h)

private lemma part3 :
    ¬ isFoxMilnor (twistAlex 1) ∧
    ¬ isFoxMilnor (twistAlex (-1)) ∧
    ¬ isFoxMilnor alex5_1 ∧
    ¬ isFoxMilnor (twistAlex 2) ∧
    isFoxMilnor (twistAlex (-2)) ∧
    ¬ isFoxMilnor alex6_2 ∧
    ¬ isFoxMilnor alex6_3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [part2_iff]; rintro ⟨m, hm⟩
    have : (0 : Int) ≤ (m : Int) * ((m : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  · rw [part2_iff]; rintro ⟨m, hm⟩
    have h1 : m * (m + 1) = 1 := by
      have : ((m * (m + 1) : Nat) : Int) = 1 := by push_cast; omega
      exact Int.ofNat.inj this
    cases m with
    | zero => simp at h1
    | succ m =>
      have : 2 ≤ (m + 1) * (m + 2) := Nat.mul_le_mul (by omega : 1 ≤ m + 1) (by omega : 2 ≤ m + 2)
      have h1' : (m + 1) * (m + 2) = 1 := h1
      omega
  · apply not_sq_of_val (v := 5) (by decide)
    intro s
    have hle : 0 ≤ s * s := by nlinarith
    constructor
    · intro h
      have h2 : s.natAbs ^ 2 = 5 := by
        have : ((s.natAbs ^ 2 : Nat) : Int) = 5 := by rw [Nat.cast_pow, Int.natAbs_sq]; linarith
        exact Int.ofNat.inj this
      have hlt : s.natAbs < 3 := by
        by_contra hge
        have : 3 ^ 2 ≤ s.natAbs ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      interval_cases s.natAbs <;> simp at h2
    · omega
  · rw [part2_iff]; rintro ⟨m, hm⟩
    have : (0 : Int) ≤ (m : Int) * ((m : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
    omega
  · rw [part2_iff]; exact ⟨1, by norm_num⟩
  · apply not_sq_of_val (v := -11) (by decide)
    intro s
    have hle : 0 ≤ s * s := by nlinarith
    constructor
    · omega
    · intro h
      have h2 : s.natAbs ^ 2 = 11 := by
        have : ((s.natAbs ^ 2 : Nat) : Int) = 11 := by rw [Nat.cast_pow, Int.natAbs_sq]; linarith
        exact Int.ofNat.inj this
      have hlt : s.natAbs < 4 := by
        by_contra hge
        have : 4 ^ 2 ≤ s.natAbs ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      interval_cases s.natAbs <;> simp at h2
  · apply not_sq_of_val (v := 13) (by decide)
    intro s
    have hle : 0 ≤ s * s := by nlinarith
    constructor
    · intro h
      have h2 : s.natAbs ^ 2 = 13 := by
        have : ((s.natAbs ^ 2 : Nat) : Int) = 13 := by rw [Nat.cast_pow, Int.natAbs_sq]; linarith
        exact Int.ofNat.inj this
      have hlt : s.natAbs < 4 := by
        by_contra hge
        have : 4 ^ 2 ≤ s.natAbs ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      interval_cases s.natAbs <;> simp at h2
    · omega

/-! ### Part 4: Quantitative vanishing asymptotic density -/

private lemma countInRange_eq_card (lo : Int) (len : Nat) (P : Int → Bool) :
    countInRange lo len P =
      ((Finset.range len).filter (fun i : Nat => P (lo + (i : Int)) = true)).card := by
  induction len generalizing lo with
  | zero => simp [countInRange]
  | succ len ih =>
    simp only [countInRange, ih (lo + 1)]
    have hcard :
        ((Finset.range (len + 1)).filter (fun i : Nat => P (lo + (i : Int)) = true)).card =
        (if P lo = true then 1 else 0) +
        ((Finset.range len).filter (fun i : Nat => P (lo + 1 + (i : Int)) = true)).card := by
      have hsplit : (Finset.range (len + 1)).filter (fun i : Nat => P (lo + (i : Int)) = true) =
          (if P lo = true then {0} else ∅) ∪
          ((Finset.range len).filter (fun i : Nat => P (lo + 1 + (i : Int)) = true)).image (· + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        cases i with
        | zero =>
          split_ifs with hP
          · simp [hP]
          · simp [hP]
        | succ i =>
          have h0 : i + 1 ∉ (if P lo = true then ({0} : Finset Nat) else ∅) := by
            split_ifs <;> simp
          simp only [h0, false_or, Nat.add_right_cancel_iff, exists_eq_right,
            Nat.add_lt_add_iff_right]
          have hcast : lo + ((i + 1 : Nat) : Int) = lo + 1 + (i : Int) := by push_cast; ring
          rw [hcast]
      rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx2
        rcases hx2 with ⟨y, _, rfl⟩
        split_ifs at hx1 <;> simp at hx1
    rw [hcard]

private lemma part4a (N B : Nat) (hNB : N < B * (B + 1)) : countFMTwist N ≤ B := by
  rw [countFMTwist, countInRange_eq_card]
  let S : Finset Nat := (Finset.range (2 * N + 1)).filter (fun i : Nat => isNegPronic (-(N : Int) + (i : Int)) = true)
  let f : Nat → Nat := fun i => (-(-(N : Int) + (i : Int))).toNat
  have hsub : S.image f ⊆
      (Finset.range B).image (fun m => m * (m + 1)) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hi
    rcases (isNegPronic_iff _).mp hi.2 with ⟨m, hm⟩
    have hm_eq : f i = m * (m + 1) := by
      dsimp only [f]
      rw [hm]
      have : -(-((m : Int) * ((m : Int) + 1))) = ((m * (m + 1) : Nat) : Int) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    have hm_lt : m < B := by
      by_contra hge
      have hB : B * (B + 1) ≤ m * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
      have hle : m * (m + 1) ≤ N := by
        have : ((m * (m + 1) : Nat) : Int) ≤ (N : Int) := by
          have : ((m * (m + 1) : Nat) : Int) = -(-(N : Int) + (i : Int)) := by
            rw [hm]; push_cast; ring
          omega
        exact Int.ofNat_le.mp this
      omega
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm_lt, hm_eq.symm⟩
  have hinj : Set.InjOn f S := by
    intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    rcases (isNegPronic_iff _).mp hi₁.2 with ⟨m₁, hm₁⟩
    rcases (isNegPronic_iff _).mp hi₂.2 with ⟨m₂, hm₂⟩
    have hneg1 : -(N : Int) + (i₁ : Int) ≤ 0 := by
      rw [hm₁]; have : (0 : Int) ≤ (m₁ : Int) * ((m₁ : Int) + 1) := Int.mul_nonneg (by omega) (by omega); omega
    have hneg2 : -(N : Int) + (i₂ : Int) ≤ 0 := by
      rw [hm₂]; have : (0 : Int) ≤ (m₂ : Int) * ((m₂ : Int) + 1) := Int.mul_nonneg (by omega) (by omega); omega
    dsimp only [f] at heq
    omega
  calc
    S.card = (S.image f).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range B).image (fun m => m * (m + 1))).card := Finset.card_le_card hsub
    _ ≤ (Finset.range B).card := Finset.card_image_le
    _ = B := Finset.card_range B

private lemma part4b (D : Nat) (hD : 0 < D) (N : Nat) (hN : D * D ≤ N) :
    D * countFMTwist N < 2 * N + 1 := by
  let B := Nat.sqrt N + 1
  have hNB : N < B * (B + 1) := by
    have h1 : N < B * B := Nat.lt_succ_sqrt N
    have h2 : B * B ≤ B * (B + 1) := Nat.mul_le_mul_left B (Nat.le_succ B)
    omega
  have hcnt : countFMTwist N ≤ B := part4a N B hNB
  have hDle : D ≤ Nat.sqrt N := Nat.le_sqrt.mpr hN
  have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  have hrt : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
  have h1 : D * B ≤ Nat.sqrt N * (Nat.sqrt N + 1) := Nat.mul_le_mul_right B hDle
  have h2 : Nat.sqrt N * (Nat.sqrt N + 1) = Nat.sqrt N * Nat.sqrt N + Nat.sqrt N := by ring
  have h3 : D * countFMTwist N ≤ D * B := Nat.mul_le_mul_left D hcnt
  omega

end OMA.S_mo_187277_Proof

theorem OMA.solution : type_of% @OMA.S_mo_187277.main :=
  ⟨⟨OMA.S_mo_187277_Proof.part1a, OMA.S_mo_187277_Proof.part1b⟩,
   fun a => ⟨OMA.S_mo_187277_Proof.part2_iff a,
     (OMA.S_mo_187277_Proof.isNegPronic_iff a).trans (OMA.S_mo_187277_Proof.part2_iff a).symm⟩,
   OMA.S_mo_187277_Proof.part3,
   ⟨OMA.S_mo_187277_Proof.part4a, OMA.S_mo_187277_Proof.part4b⟩⟩
