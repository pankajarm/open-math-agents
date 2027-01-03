import OMAStatements.S_oeis_a151483_c2
import Mathlib

/-!
# Proof of `oeis-a151483-c2` (First-quadrant lattice walks, van Hoeij's g.f., and Mathar's recurrence)

- Conjunct (i) (`part1`): Parent g.f.-to-recurrence theorem, preserved from the current proof of
  `oeis-a151483` on `main` by `@Ixionnyu` (PR 402734, extending `@ivillar` PR 27716 / PR 31334,
  `@kristianstoyl` PR 58661, `@jacksundaynature` PR 131626, `@vavo` PR 211166, and `@dreadloop`
  PR 278475).
- Conjunct (ii) (`part2`): Van Hoeij's algebraic generating function proved directly for the
  6-step first-quadrant lattice walk count `walkCount n`:
  1. `S_3` reflection principle across the three Weyl walls `{x = -1, y = -1, x + y = -2}` via
     a sign-reversing involution reflecting the prefix before the last wall hit.
  2. Summing over `y ≥ 0` and cancelling all isolated endpoint terms by `S_3` symmetries of
     unrestricted walks yields `2 * walkCount n = 2 * T n 0 - 2 * T n 2 + T n 3 - T n 1`,
     where `T n k` counts unrestricted `n`-step walks ending at `x = k`.
  3. The trinomial recurrence `T (n + 1) k = 2 * (T n (k - 1) + T n k + T n (k + 1))` and
     the inductive identity `k * T (n + 1) k = 2 * (n + 1) * (T n (k - 1) - T n (k + 1))`
     give the ODE `F0' * (1 - 4*X - 12*X^2) = F0 * (2 + 12*X)`, hence
     `F0^2 * (1 - 4*X - 12*X^2) = 1`, and eliminating `F1, F2, F3` gives
     `32 * X^3 * G = (1 - 6*X) * S - 4*X^2 + 8*X - 1` with `S = (1 - 4*X - 12*X^2) * F0`.
- Conjunct (iii) (`part3`): Mathar's recurrence directly for `walkCount`, immediate from
  conjuncts (i) and (ii).

Credit: `@pankajarm`; extending `oeis-a151483` by `@ivillar` (PR 27716, PR 31334),
`@kristianstoyl` (PR 58661), `@jacksundaynature` (PR 131626), `@vavo` (PR 211166),
`@dreadloop` (PR 278475), and `@Ixionnyu` (PR 402734, current proof on `main`).
-/

namespace A151483Proof

open PowerSeries Finset OMA.S_oeis_a151483_c2

/-! ### Part 1: Parent g.f.-to-recurrence theorem -/

theorem part1 :
    ∀ S G : PowerSeries ℚ, S ^ 2 = 1 - 4 * X - 12 * X ^ 2 →
      coeff 0 S = 1 →
      32 * X ^ 3 * G = (1 - 6 * X) * S - 4 * X ^ 2 + 8 * X - 1 →
      ∀ n : ℕ, 2 ≤ n →
        (3 + (n : ℚ)) * coeff n G + (-4 * (n : ℚ)) * coeff (n - 1) G +
          (12 - 12 * (n : ℚ)) * coeff (n - 2) G = 0 := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e1 := congrArg (PowerSeries.derivative ℚ) h1
  have e2 := congrArg (PowerSeries.derivative ℚ) h2
  simp [← map_ofNat C] at e1 e2
  simp only [map_ofNat] at e1 e2
  have h : PowerSeries.derivative ℚ G * (X - 4 * X ^ 2 - 12 * X ^ 3) +
      G * (3 - 4 * X - 12 * X ^ 2) = 3 := by
    apply mul_left_cancel₀ (a := (64 * X ^ 2 : PowerSeries ℚ))
    · exact mul_ne_zero (by simp [← map_ofNat C]) (pow_ne_zero _ X_ne_zero)
    · linear_combination 2 * (1 - 4 * X - 12 * X ^ 2) * e2 + 2 * (8 + 24 * X) * h2 +
        (1 - 6 * X) * (S * e1 - 2 * PowerSeries.derivative ℚ S * h1)
  have h := congrArg (coeff (m + 2)) h
  rcases m with _ | m <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_derivative,
    ← map_ofNat C] at h ⊢ <;>
  linarith

/-! ### Part 2: `S_3` reflection principle for first-quadrant walks -/

private lemma walkPos_zero {n : ℕ} (w : Fin n → Fin 6) : walkPos w 0 = (0, 0) := by
  unfold walkPos
  have : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < 0) = ∅ := by
    ext i; simp
  rw [this, Finset.sum_empty]; rfl

private lemma walkPos_succ {n : ℕ} (w : Fin n → Fin 6) {k : ℕ} (hk : k < n) :
    walkPos w (k + 1) = walkPos w k + stepVec (w ⟨k, hk⟩) := by
  unfold walkPos
  have hsplit : ((Finset.univ : Finset (Fin n)).filter fun i => i.val < k + 1) =
      insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin n)).filter fun i => i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, hk⟩ : Fin n) ∉
      ((Finset.univ : Finset (Fin n)).filter fun i => i.val < k) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem, add_comm]

private lemma walkPos_full {n : ℕ} (w : Fin n → Fin 6) :
    walkPos w n = ∑ i : Fin n, stepVec (w i) := by
  unfold walkPos
  congr 1
  ext i
  simp

private lemma stepVec_bounds (s : Fin 6) :
    -1 ≤ (stepVec s).1 ∧ (stepVec s).1 ≤ 1 ∧
    -1 ≤ (stepVec s).2 ∧ (stepVec s).2 ≤ 1 ∧
    -1 ≤ (stepVec s).1 + (stepVec s).2 ∧ (stepVec s).1 + (stepVec s).2 ≤ 1 := by
  fin_cases s <;> decide

private lemma walkPos_bounds {n : ℕ} (w : Fin n → Fin 6) :
    ∀ k : ℕ, k ≤ n →
      -(k : ℤ) ≤ (walkPos w k).1 ∧ (walkPos w k).1 ≤ (k : ℤ) ∧
      -(k : ℤ) ≤ (walkPos w k).2 ∧ (walkPos w k).2 ≤ (k : ℤ) := by
  intro k hk
  induction k with
  | zero =>
    rw [walkPos_zero]
    norm_num
  | succ k ih =>
    have ih' := ih (by omega)
    rw [walkPos_succ w (by omega)]
    have hb := stepVec_bounds (w ⟨k, by omega⟩)
    simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one]
    omega

private def orbitStart : Fin 6 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (-2, 1)
  | 2 => (1, -2)
  | 3 => (-3, 0)
  | 4 => (0, -3)
  | 5 => (-2, -2)

private def orbitSign : Fin 6 → Bool
  | 0 => true
  | 1 => false
  | 2 => false
  | 3 => true
  | 4 => true
  | 5 => false

private def refl1Idx : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4

private def refl2Idx : Fin 6 → Fin 6
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 5
  | 4 => 1
  | 5 => 3

private def refl1Pt (p : ℤ × ℤ) : ℤ × ℤ := (-p.1 - 2, p.1 + p.2 + 1)

private def refl2Pt (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2 + 1, -p.2 - 2)

private def refl1Step : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 5
  | 2 => 2
  | 3 => 3
  | 4 => 0
  | 5 => 1

private def refl2Step : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 3
  | 5 => 5

private lemma refl1Idx_invol (i : Fin 6) : refl1Idx (refl1Idx i) = i := by
  fin_cases i <;> rfl

private lemma refl2Idx_invol (i : Fin 6) : refl2Idx (refl2Idx i) = i := by
  fin_cases i <;> rfl

private lemma refl1Idx_sign (i : Fin 6) : orbitSign (refl1Idx i) = !orbitSign i := by
  fin_cases i <;> rfl

private lemma refl2Idx_sign (i : Fin 6) : orbitSign (refl2Idx i) = !orbitSign i := by
  fin_cases i <;> rfl

private lemma refl1Idx_start (i : Fin 6) : orbitStart (refl1Idx i) = refl1Pt (orbitStart i) := by
  fin_cases i <;> decide

private lemma refl2Idx_start (i : Fin 6) : orbitStart (refl2Idx i) = refl2Pt (orbitStart i) := by
  fin_cases i <;> decide

private lemma refl1Step_invol (s : Fin 6) : refl1Step (refl1Step s) = s := by
  fin_cases s <;> rfl

private lemma refl2Step_invol (s : Fin 6) : refl2Step (refl2Step s) = s := by
  fin_cases s <;> rfl

private lemma refl1Pt_add (p : ℤ × ℤ) (s : Fin 6) :
    refl1Pt (p + stepVec s) = refl1Pt p + stepVec (refl1Step s) := by
  rcases p with ⟨x, y⟩
  fin_cases s <;> (simp only [refl1Pt, refl1Step, stepVec, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring)

private lemma refl2Pt_add (p : ℤ × ℤ) (s : Fin 6) :
    refl2Pt (p + stepVec s) = refl2Pt p + stepVec (refl2Step s) := by
  rcases p with ⟨x, y⟩
  fin_cases s <;> (simp only [refl2Pt, refl2Step, stepVec, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring)

private def posOf {n : ℕ} (idx : Fin 6) (w : Fin n → Fin 6) (k : ℕ) : ℤ × ℤ :=
  orbitStart idx + walkPos w k

private lemma posOf_zero {n : ℕ} (idx : Fin 6) (w : Fin n → Fin 6) :
    posOf idx w 0 = orbitStart idx := by
  simp [posOf, walkPos_zero]

private lemma posOf_succ {n : ℕ} (idx : Fin 6) (w : Fin n → Fin 6) {k : ℕ} (hk : k < n) :
    posOf idx w (k + 1) = posOf idx w k + stepVec (w ⟨k, hk⟩) := by
  simp [posOf, walkPos_succ w hk, add_assoc]

private def onWall (p : ℤ × ℤ) : Prop :=
  p.1 = -1 ∨ p.2 = -1 ∨ p.1 + p.2 = -2

private instance : DecidablePred onWall := fun p => by
  unfold onWall; infer_instance

private lemma posOf_refl1_prefix {n : ℕ} (idx : Fin 6) (w : Fin n → Fin 6) (t : ℕ) (ht : t ≤ n) :
    let w' : Fin n → Fin 6 := fun i => if i.val < t then refl1Step (w i) else w i
    ∀ k ≤ t, posOf (refl1Idx idx) w' k = refl1Pt (posOf idx w k) := by
  intro w' k hk
  induction k with
  | zero =>
    rw [posOf_zero, posOf_zero, refl1Idx_start]
  | succ k ih =>
    have hk_lt : k < n := by omega
    rw [posOf_succ _ _ hk_lt, posOf_succ _ _ hk_lt, ih (by omega), refl1Pt_add]
    have hkt : k < t := by omega
    simp [w', hkt]

private lemma posOf_refl2_prefix {n : ℕ} (idx : Fin 6) (w : Fin n → Fin 6) (t : ℕ) (ht : t ≤ n) :
    let w' : Fin n → Fin 6 := fun i => if i.val < t then refl2Step (w i) else w i
    ∀ k ≤ t, posOf (refl2Idx idx) w' k = refl2Pt (posOf idx w k) := by
  intro w' k hk
  induction k with
  | zero =>
    rw [posOf_zero, posOf_zero, refl2Idx_start]
  | succ k ih =>
    have hk_lt : k < n := by omega
    rw [posOf_succ _ _ hk_lt, posOf_succ _ _ hk_lt, ih (by omega), refl2Pt_add]
    have hkt : k < t := by omega
    simp [w', hkt]

private lemma posOf_refl1_suffix {n : ℕ} (idx : Fin 6) (w : Fin n → Fin 6) (t : ℕ) (ht : t ≤ n)
    (hw : (posOf idx w t).1 = -1) :
    let w' : Fin n → Fin 6 := fun i => if i.val < t then refl1Step (w i) else w i
    ∀ k, t ≤ k → k ≤ n → posOf (refl1Idx idx) w' k = posOf idx w k := by
  intro w' k htk hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
  induction d with
  | zero =>
    rw [add_zero, posOf_refl1_prefix idx w t ht t le_rfl]
    rcases hp : posOf idx w t with ⟨x, y⟩
    rw [hp] at hw
    dsimp at hw
    simp [refl1Pt]; omega
  | succ d ih =>
    have hlt : t + d < n := by omega
    rw [← add_assoc, posOf_succ _ _ hlt, posOf_succ _ _ hlt, ih (by omega) (by omega)]
    have hnot : ¬ (t + d < t) := by omega
    simp [w', hnot]

private lemma posOf_refl2_suffix {n : ℕ} (idx : Fin 6) (w : Fin n → Fin 6) (t : ℕ) (ht : t ≤ n)
    (hw : (posOf idx w t).2 = -1) :
    let w' : Fin n → Fin 6 := fun i => if i.val < t then refl2Step (w i) else w i
    ∀ k, t ≤ k → k ≤ n → posOf (refl2Idx idx) w' k = posOf idx w k := by
  intro w' k htk hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
  induction d with
  | zero =>
    rw [add_zero, posOf_refl2_prefix idx w t ht t le_rfl]
    rcases hp : posOf idx w t with ⟨x, y⟩
    rw [hp] at hw
    dsimp at hw
    simp [refl2Pt]; omega
  | succ d ih =>
    have hlt : t + d < n := by omega
    rw [← add_assoc, posOf_succ _ _ hlt, posOf_succ _ _ hlt, ih (by omega) (by omega)]
    have hnot : ¬ (t + d < t) := by omega
    simp [w', hnot]

/-- Any pair `(idx, w)` ending at `(0, y)` (`y ≥ 0`) that is not a valid first-quadrant walk from
`(0, 0)` must hit `onWall` at some time `k ≤ n`. -/
private lemma bad_hits_wall {n : ℕ} {y : ℕ} (idx : Fin 6) (w : Fin n → Fin 6)
    (hend : posOf idx w n = (0, (y : ℤ)))
    (hbad : ¬ (idx = 0 ∧ ∀ k : Fin (n + 1), 0 ≤ (walkPos w k.val).1 ∧ 0 ≤ (walkPos w k.val).2)) :
    ∃ k ∈ Finset.range (n + 1), onWall (posOf idx w k) := by
  have hex_neg : ∃ k ≤ n, (posOf idx w k).1 < 0 ∨ (posOf idx w k).2 < 0 := by
    by_cases h0 : idx = 0
    · subst h0
      have hnot : ¬ ∀ k : Fin (n + 1), 0 ≤ (walkPos w k.val).1 ∧ 0 ≤ (walkPos w k.val).2 :=
        fun h => hbad ⟨rfl, h⟩
      push Not at hnot
      obtain ⟨k, hk⟩ := hnot
      refine ⟨k.val, by omega, ?_⟩
      simp only [posOf, orbitStart]
      have h00 : (0, 0) + walkPos w k.val = walkPos w k.val := zero_add _
      rw [h00]
      by_cases h1 : 0 ≤ (walkPos w k.val).1
      · right; exact hk h1
      · left; omega
    · refine ⟨0, Nat.zero_le n, ?_⟩
      rw [posOf_zero]
      fin_cases idx <;> simp_all [orbitStart]
  let S := (Finset.range (n + 1)).filter fun k => (posOf idx w k).1 < 0 ∨ (posOf idx w k).2 < 0
  have hSne : S.Nonempty := by
    obtain ⟨k, hkn, hk⟩ := hex_neg
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩⟩
  let k := S.max' hSne
  have hk_mem : k ∈ S := Finset.max'_mem S hSne
  have hk_le : k ≤ n := by
    have := (Finset.mem_filter.mp hk_mem).1
    rw [Finset.mem_range] at this; omega
  have hk_neg : (posOf idx w k).1 < 0 ∨ (posOf idx w k).2 < 0 := (Finset.mem_filter.mp hk_mem).2
  have hk_lt : k < n := by
    by_contra hge
    have hkn : k = n := by omega
    rw [hkn, hend] at hk_neg
    omega
  have hnext_not : k + 1 ∉ S := fun h => by
    have := Finset.le_max' S (k + 1) h
    omega
  have hnext_nonneg : 0 ≤ (posOf idx w (k + 1)).1 ∧ 0 ≤ (posOf idx w (k + 1)).2 := by
    by_contra h
    apply hnext_not
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    by_cases h1 : 0 ≤ (posOf idx w (k + 1)).1
    · right; omega
    · left; omega
  have hstep := stepVec_bounds (w ⟨k, hk_lt⟩)
  rw [posOf_succ idx w hk_lt] at hnext_nonneg
  simp only [Prod.fst_add, Prod.snd_add] at hnext_nonneg
  refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
  unfold onWall
  omega

/-- At the last wall hit `t` of a walk ending at `(0, y)` (`y ≥ 0`), `t < n` and either
`x = -1` (with `y ≥ 0`) or `y = -1` (with `x ≥ 0`), never `x + y = -2`. -/
private lemma last_wall_dichotomy {n : ℕ} {y : ℕ} (idx : Fin 6) (w : Fin n → Fin 6)
    (hend : posOf idx w n = (0, (y : ℤ)))
    (t : ℕ) (ht_le : t ≤ n) (ht_wall : onWall (posOf idx w t))
    (ht_max : ∀ k, t < k → k ≤ n → ¬ onWall (posOf idx w k)) :
    t < n ∧ ((posOf idx w t).1 = -1 ∨ (posOf idx w t).2 = -1) ∧
      ¬ ((posOf idx w t).1 = -1 ∧ (posOf idx w t).2 = -1) := by
  have ht_lt : t < n := by
    by_contra hge
    have htn : t = n := by omega
    rw [htn, hend] at ht_wall
    unfold onWall at ht_wall
    omega
  have hafter : ∀ d : ℕ, d < n - t →
      0 ≤ (posOf idx w (n - d)).1 ∧ 0 ≤ (posOf idx w (n - d)).2 := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, hend]
      omega
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hpos : n - (d + 1) < n := by omega
      have hsucc : n - (d + 1) + 1 = n - d := by omega
      rw [← hsucc, posOf_succ idx w hpos] at ih'
      simp only [Prod.fst_add, Prod.snd_add] at ih'
      have hb := stepVec_bounds (w ⟨n - (d + 1), hpos⟩)
      have hnw : ¬ onWall (posOf idx w (n - (d + 1))) := ht_max _ (by omega) (by omega)
      unfold onWall at hnw
      omega
  have ht1 : 0 ≤ (posOf idx w (t + 1)).1 ∧ 0 ≤ (posOf idx w (t + 1)).2 := by
    have := hafter (n - t - 1) (by omega)
    rwa [show n - (n - t - 1) = t + 1 by omega] at this
  rw [posOf_succ idx w ht_lt] at ht1
  simp only [Prod.fst_add, Prod.snd_add] at ht1
  have hb := stepVec_bounds (w ⟨t, ht_lt⟩)
  unfold onWall at ht_wall
  refine ⟨ht_lt, ?_, ?_⟩ <;> omega

private def W0 (n : ℕ) (p : ℤ × ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin 6)).filter fun w => walkPos w n = p).card

private def Q0 (n y : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin 6)).filter fun w =>
    IsValidWalk n w ∧ (walkPos w n).2 = (y : ℤ)).card

/-- The `S_3` reflection formula for first-quadrant walks ending at `(0, y)`. -/
private lemma Q0_eq_alt_sum (n y : ℕ) :
    (Q0 n y : ℤ) =
      (W0 n (0, (y : ℤ)) : ℤ) - (W0 n (2, (y : ℤ) - 1) : ℤ) -
      (W0 n (-1, (y : ℤ) + 2) : ℤ) + (W0 n (3, (y : ℤ)) : ℤ) +
      (W0 n (0, (y : ℤ) + 3) : ℤ) - (W0 n (2, (y : ℤ) + 2) : ℤ) := by
  let All := (Finset.univ : Finset (Fin 6 × (Fin n → Fin 6))).filter fun p =>
    posOf p.1 p.2 n = (0, (y : ℤ))
  let Good := All.filter fun p =>
    p.1 = 0 ∧ ∀ k : Fin (n + 1), 0 ≤ (walkPos p.2 k.val).1 ∧ 0 ≤ (walkPos p.2 k.val).2
  let Bad := All.filter fun p =>
    ¬ (p.1 = 0 ∧ ∀ k : Fin (n + 1), 0 ≤ (walkPos p.2 k.val).1 ∧ 0 ≤ (walkPos p.2 k.val).2)
  let BadPos := Bad.filter fun p => orbitSign p.1 = true
  let BadNeg := Bad.filter fun p => orbitSign p.1 = false
  -- `BadPos.card = BadNeg.card` via the prefix reflection involution.
  have hbad_eq : BadPos.card = BadNeg.card := by
    let wallSet : Fin 6 × (Fin n → Fin 6) → Finset ℕ := fun p =>
      (Finset.range (n + 1)).filter fun k => onWall (posOf p.1 p.2 k)
    have hwall_ne : ∀ p ∈ Bad, (wallSet p).Nonempty := by
      intro p hp
      simp only [Bad, All, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨k, hkr, hkw⟩ := bad_hits_wall p.1 p.2 hp.1 hp.2
      exact ⟨k, Finset.mem_filter.mpr ⟨hkr, hkw⟩⟩
    let lastHit : ∀ p ∈ Bad, ℕ := fun p hp => (wallSet p).max' (hwall_ne p hp)
    let phi : ∀ p ∈ Bad, Fin 6 × (Fin n → Fin 6) := fun p hp =>
      let t := lastHit p hp
      if (posOf p.1 p.2 t).1 = -1 then
        (refl1Idx p.1, fun i => if i.val < t then refl1Step (p.2 i) else p.2 i)
      else
        (refl2Idx p.1, fun i => if i.val < t then refl2Step (p.2 i) else p.2 i)
    have hphi_props : ∀ p (hp : p ∈ Bad),
        phi p hp ∈ Bad ∧
        orbitSign (phi p hp).1 = !orbitSign p.1 ∧
        (∀ hp' : phi p hp ∈ Bad, lastHit (phi p hp) hp' = lastHit p hp) ∧
        (∀ hp' : phi p hp ∈ Bad, phi (phi p hp) hp' = p) := by
      intro p hp
      have hp_all : posOf p.1 p.2 n = (0, (y : ℤ)) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have ht_mem : lastHit p hp ∈ wallSet p := Finset.max'_mem _ (hwall_ne p hp)
      have ht_le : lastHit p hp ≤ n := by
        have := (Finset.mem_filter.mp ht_mem).1
        rw [Finset.mem_range] at this; omega
      have ht_wall : onWall (posOf p.1 p.2 (lastHit p hp)) := (Finset.mem_filter.mp ht_mem).2
      have ht_max : ∀ k, lastHit p hp < k → k ≤ n → ¬ onWall (posOf p.1 p.2 k) := by
        intro k htk hkn hkw
        have hmem : k ∈ wallSet p := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkw⟩
        have := Finset.le_max' (wallSet p) k hmem
        change k ≤ lastHit p hp at this
        omega
      obtain ⟨ht_lt, ht_or, _⟩ := last_wall_dichotomy p.1 p.2 hp_all (lastHit p hp) ht_le ht_wall ht_max
      by_cases hx : (posOf p.1 p.2 (lastHit p hp)).1 = -1
      · have hphi_def : phi p hp =
            (refl1Idx p.1, fun i => if i.val < lastHit p hp then refl1Step (p.2 i) else p.2 i) := by
          simp only [phi, if_pos hx]
        have hsuf : ∀ k, lastHit p hp ≤ k → k ≤ n →
            posOf (phi p hp).1 (phi p hp).2 k = posOf p.1 p.2 k := by
          intro k htk hkn
          rw [hphi_def]
          exact posOf_refl1_suffix p.1 p.2 (lastHit p hp) ht_le hx k htk hkn
        have hmem_all : phi p hp ∈ All := by
          simp only [All, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsuf n ht_le le_rfl, hp_all]
        have hmem_bad : phi p hp ∈ Bad := by
          simp only [Bad, Finset.mem_filter]
          refine ⟨hmem_all, ?_⟩
          rintro ⟨h0, hvalid⟩
          have hpos_t := hsuf (lastHit p hp) le_rfl ht_le
          rw [h0] at hpos_t
          have hge := hvalid ⟨lastHit p hp, by omega⟩
          have h00 : posOf 0 (phi p hp).2 (lastHit p hp) = walkPos (phi p hp).2 (lastHit p hp) := by
            simp only [posOf, orbitStart]; exact zero_add _
          rw [h00] at hpos_t
          dsimp at hge
          rw [hpos_t] at hge
          omega
        have hsign : orbitSign (phi p hp).1 = !orbitSign p.1 := by
          rw [hphi_def]; exact refl1Idx_sign p.1
        have hlast : ∀ hp' : phi p hp ∈ Bad, lastHit (phi p hp) hp' = lastHit p hp := by
          intro hp'
          apply le_antisymm
          · apply Finset.max'_le
            intro k hk
            rw [Finset.mem_filter, Finset.mem_range] at hk
            by_contra hgt
            have hlt : lastHit p hp < k := by omega
            have := hsuf k (by omega) (by omega)
            rw [this] at hk
            exact ht_max k hlt (by omega) hk.2
          · apply Finset.le_max'
            rw [Finset.mem_filter, Finset.mem_range, hsuf (lastHit p hp) le_rfl ht_le]
            exact ⟨by omega, ht_wall⟩
        refine ⟨hmem_bad, hsign, hlast, ?_⟩
        intro hp'
        have hx' : (posOf (phi p hp).1 (phi p hp).2 (lastHit (phi p hp) hp')).1 = -1 := by
          rw [hlast hp', hsuf (lastHit p hp) le_rfl ht_le]; exact hx
        have houter : phi (phi p hp) hp' =
            (refl1Idx (phi p hp).1, fun i => if i.val < lastHit p hp then refl1Step ((phi p hp).2 i) else (phi p hp).2 i) := by
          dsimp only [phi]
          rw [if_pos hx', hlast hp']
        rw [houter, hphi_def]
        apply Prod.ext
        · exact refl1Idx_invol p.1
        · funext i
          by_cases hi : i.val < lastHit p hp
          · simp [hi, refl1Step_invol]
          · simp [hi]
      · have hy : (posOf p.1 p.2 (lastHit p hp)).2 = -1 := by
          rcases ht_or with h | h
          · exact absurd h hx
          · exact h
        have hphi_def : phi p hp =
            (refl2Idx p.1, fun i => if i.val < lastHit p hp then refl2Step (p.2 i) else p.2 i) := by
          simp only [phi, if_neg hx]
        have hsuf : ∀ k, lastHit p hp ≤ k → k ≤ n →
            posOf (phi p hp).1 (phi p hp).2 k = posOf p.1 p.2 k := by
          intro k htk hkn
          rw [hphi_def]
          exact posOf_refl2_suffix p.1 p.2 (lastHit p hp) ht_le hy k htk hkn
        have hmem_all : phi p hp ∈ All := by
          simp only [All, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsuf n ht_le le_rfl, hp_all]
        have hmem_bad : phi p hp ∈ Bad := by
          simp only [Bad, Finset.mem_filter]
          refine ⟨hmem_all, ?_⟩
          rintro ⟨h0, hvalid⟩
          have hpos_t := hsuf (lastHit p hp) le_rfl ht_le
          rw [h0] at hpos_t
          have hge := hvalid ⟨lastHit p hp, by omega⟩
          have h00 : posOf 0 (phi p hp).2 (lastHit p hp) = walkPos (phi p hp).2 (lastHit p hp) := by
            simp only [posOf, orbitStart]; exact zero_add _
          rw [h00] at hpos_t
          dsimp at hge
          rw [hpos_t] at hge
          omega
        have hsign : orbitSign (phi p hp).1 = !orbitSign p.1 := by
          rw [hphi_def]; exact refl2Idx_sign p.1
        have hlast : ∀ hp' : phi p hp ∈ Bad, lastHit (phi p hp) hp' = lastHit p hp := by
          intro hp'
          apply le_antisymm
          · apply Finset.max'_le
            intro k hk
            rw [Finset.mem_filter, Finset.mem_range] at hk
            by_contra hgt
            have hlt : lastHit p hp < k := by omega
            have := hsuf k (by omega) (by omega)
            rw [this] at hk
            exact ht_max k hlt (by omega) hk.2
          · apply Finset.le_max'
            rw [Finset.mem_filter, Finset.mem_range, hsuf (lastHit p hp) le_rfl ht_le]
            exact ⟨by omega, ht_wall⟩
        refine ⟨hmem_bad, hsign, hlast, ?_⟩
        intro hp'
        have hx' : (posOf (phi p hp).1 (phi p hp).2 (lastHit (phi p hp) hp')).1 ≠ -1 := by
          rw [hlast hp', hsuf (lastHit p hp) le_rfl ht_le]; exact hx
        have houter : phi (phi p hp) hp' =
            (refl2Idx (phi p hp).1, fun i => if i.val < lastHit p hp then refl2Step ((phi p hp).2 i) else (phi p hp).2 i) := by
          dsimp only [phi]
          rw [if_neg hx', hlast hp']
        rw [houter, hphi_def]
        apply Prod.ext
        · exact refl2Idx_invol p.1
        · funext i
          by_cases hi : i.val < lastHit p hp
          · simp [hi, refl2Step_invol]
          · simp [hi]
    apply Finset.card_bij (fun p hp => phi p (Finset.mem_filter.mp hp).1)
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      have hp' := hphi_props p h1.1
      rw [Finset.mem_filter]
      exact ⟨hp'.1, by rw [hp'.2.1, h1.2]; rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).1
      have h2 := (Finset.mem_filter.mp hp₂).1
      have hp₁' := hphi_props p₁ h1
      have hp₂' := hphi_props p₂ h2
      have hinv1 := hp₁'.2.2.2 hp₁'.1
      have hinv2 := hp₂'.2.2.2 hp₂'.1
      have hsame : phi (phi p₁ h1) hp₁'.1 = phi (phi p₂ h2) hp₂'.1 := by
        simp only [heq]
      rw [hinv1, hinv2] at hsame
      exact hsame
    · intro q hq
      have h1 := Finset.mem_filter.mp hq
      have hq' := hphi_props q h1.1
      refine ⟨phi q h1.1, ?_, hq'.2.2.2 hq'.1⟩
      rw [Finset.mem_filter]
      exact ⟨hq'.1, by rw [hq'.2.1, h1.2]; rfl⟩
  -- Connect `Good.card` to `Q0 n y` and `All.filter (orbitSign = true/false)` to `W0`.
  have hgood : Good.card = Q0 n y := by
    unfold Q0
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      simp only [Good, All, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hend, h0, hvalid⟩
      rw [h0] at hend
      simp only [posOf, orbitStart] at hend
      have h00 : (0, 0) + walkPos p.2 n = walkPos p.2 n := zero_add _
      rw [h00] at hend
      exact ⟨⟨hvalid, (Prod.mk.inj hend).1⟩, (Prod.mk.inj hend).2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Good, All, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) heq
    · intro w hw
      rw [Finset.mem_filter] at hw
      rcases hw with ⟨_, ⟨hvalid, hx0⟩, hy⟩
      refine ⟨(0, w), ?_, rfl⟩
      simp only [Good, All, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hvalid⟩
      simp only [posOf, orbitStart]
      have h00 : (0, 0) + walkPos w n = walkPos w n := zero_add _
      rw [h00]
      exact Prod.ext hx0 hy
  have hall_pos : (All.filter fun p => orbitSign p.1 = true).card = Good.card + BadPos.card := by
    have hdisj : Disjoint Good BadPos := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2 (Finset.mem_filter.mp hp1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext p
    simp only [Finset.mem_union, Good, BadPos, Bad, Finset.mem_filter]
    constructor
    · rintro ⟨hpA, hs⟩
      by_cases hg : p.1 = 0 ∧ ∀ k : Fin (n + 1), 0 ≤ (walkPos p.2 k.val).1 ∧ 0 ≤ (walkPos p.2 k.val).2
      · left; exact ⟨hpA, hg⟩
      · right; exact ⟨⟨hpA, hg⟩, hs⟩
    · rintro (⟨hpA, hg⟩ | ⟨⟨hpA, _⟩, hs⟩)
      · exact ⟨hpA, by rw [hg.1]; rfl⟩
      · exact ⟨hpA, hs⟩
  have hall_neg : (All.filter fun p => orbitSign p.1 = false).card = BadNeg.card := by
    congr 1
    ext p
    simp only [BadNeg, Bad, Finset.mem_filter]
    constructor
    · rintro ⟨hpA, hs⟩
      refine ⟨⟨hpA, ?_⟩, hs⟩
      rintro ⟨h0, _⟩
      rw [h0] at hs
      exact absurd hs (by decide)
    · rintro ⟨⟨hpA, _⟩, hs⟩
      exact ⟨hpA, hs⟩
  have hfiber : ∀ idx : Fin 6,
      (All.filter fun p => p.1 = idx).card = W0 n ((0, (y : ℤ)) - orbitStart idx) := by
    intro idx
    unfold W0
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      simp only [All, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hend, rfl⟩
      unfold posOf at hend
      exact eq_sub_of_add_eq' hend
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨(idx, w), ?_, rfl⟩
      simp only [All, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by unfold posOf; rw [hw, add_sub_cancel], trivial⟩
  have hpos_sum : (All.filter fun p => orbitSign p.1 = true).card =
      W0 n (0, (y : ℤ)) + W0 n (3, (y : ℤ)) + W0 n (0, (y : ℤ) + 3) := by
    have hsplit : All.filter (fun p => orbitSign p.1 = true) =
        ((All.filter fun p => p.1 = 0) ∪ (All.filter fun p => p.1 = 3)) ∪
          (All.filter fun p => p.1 = 4) := by
      ext ⟨i, w⟩
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, hs⟩
        have hcases : i = 0 ∨ i = 3 ∨ i = 4 := by
          fin_cases i <;> simp_all [orbitSign]
        rcases hcases with h | h | h
        · left; left; exact ⟨hp, h⟩
        · left; right; exact ⟨hp, h⟩
        · right; exact ⟨hp, h⟩
      · rintro ((⟨hp, h⟩ | ⟨hp, h⟩) | ⟨hp, h⟩) <;> exact ⟨hp, by rw [h]; rfl⟩
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      hfiber 0, hfiber 3, hfiber 4]
    · simp only [orbitStart, Prod.mk_sub_mk, sub_zero, sub_neg_eq_add, zero_add]
    · rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
    · rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
  have hneg_sum : (All.filter fun p => orbitSign p.1 = false).card =
      W0 n (2, (y : ℤ) - 1) + W0 n (-1, (y : ℤ) + 2) + W0 n (2, (y : ℤ) + 2) := by
    have hsplit : All.filter (fun p => orbitSign p.1 = false) =
        ((All.filter fun p => p.1 = 1) ∪ (All.filter fun p => p.1 = 2)) ∪
          (All.filter fun p => p.1 = 5) := by
      ext ⟨i, w⟩
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, hs⟩
        have hcases : i = 1 ∨ i = 2 ∨ i = 5 := by
          fin_cases i <;> simp_all [orbitSign]
        rcases hcases with h | h | h
        · left; left; exact ⟨hp, h⟩
        · left; right; exact ⟨hp, h⟩
        · right; exact ⟨hp, h⟩
      · rintro ((⟨hp, h⟩ | ⟨hp, h⟩) | ⟨hp, h⟩) <;> exact ⟨hp, by rw [h]; rfl⟩
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      hfiber 1, hfiber 2, hfiber 5]
    · simp only [orbitStart, Prod.mk_sub_mk, sub_neg_eq_add, zero_add, zero_sub]
    · rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
    · rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
  omega

/-! ### Part 3: Symmetries of `W0` and reduction to trinomial counts `T n k` -/

private def swapStep : Fin 6 → Fin 6
  | 0 => 2
  | 1 => 4
  | 2 => 0
  | 3 => 5
  | 4 => 1
  | 5 => 3

private def negStep : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 4
  | 2 => 3
  | 3 => 2
  | 4 => 1
  | 5 => 0

private lemma W0_perm {n : ℕ} (σ : Fin 6 → Fin 6) (hσ : Function.Involutive σ)
    (L : ℤ × ℤ → ℤ × ℤ) (hL_add : ∀ a b, L (a + b) = L a + L b) (hL0 : L (0, 0) = (0, 0))
    (hL_invol : Function.Involutive L) (hL_step : ∀ s, stepVec (σ s) = L (stepVec s))
    (p : ℤ × ℤ) : W0 n (L p) = W0 n p := by
  have hsum : ∀ w : Fin n → Fin 6, walkPos (fun i => σ (w i)) n = L (walkPos w n) := by
    intro w
    rw [walkPos_full, walkPos_full]
    have : ∀ s : Finset (Fin n), ∑ i ∈ s, stepVec (σ (w i)) = L (∑ i ∈ s, stepVec (w i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        change (0, 0) = L (0, 0)
        exact hL0.symm
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hL_add, hL_step, ih]
    exact this Finset.univ
  unfold W0
  apply Finset.card_bij (fun w _ => fun i => σ (w i))
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [hsum, hw, hL_invol]
  · intro w₁ _ w₂ _ heq
    funext i
    have := congrFun heq i
    have := congrArg σ this
    rwa [hσ, hσ] at this
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨fun i => σ (w i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsum, hw]
    · funext i; exact hσ (w i)

private lemma W0_swap (n : ℕ) (x y : ℤ) : W0 n (y, x) = W0 n (x, y) := by
  exact W0_perm swapStep (fun s => by fin_cases s <;> rfl)
    (fun p => (p.2, p.1)) (fun _ _ => rfl) rfl (fun _ => rfl)
    (fun s => by fin_cases s <;> rfl) (x, y)

private lemma W0_neg (n : ℕ) (x y : ℤ) : W0 n (-x, -y) = W0 n (x, y) := by
  exact W0_perm negStep (fun s => by fin_cases s <;> rfl)
    (fun p => (-p.1, -p.2)) (fun ⟨_, _⟩ ⟨_, _⟩ => by simp [Prod.ext_iff]; omega)
    (by simp) (fun ⟨_, _⟩ => by simp)
    (fun s => by fin_cases s <;> rfl) (x, y)

private lemma W0_s1 (n : ℕ) (x y : ℤ) : W0 n (-x, x + y) = W0 n (x, y) := by
  exact W0_perm refl1Step refl1Step_invol
    (fun p => (-p.1, p.1 + p.2))
    (fun ⟨_, _⟩ ⟨_, _⟩ => by simp [Prod.ext_iff]; omega)
    (by simp) (fun ⟨_, _⟩ => by simp)
    (fun s => by fin_cases s <;> rfl) (x, y)

private lemma W0_s2 (n : ℕ) (x y : ℤ) : W0 n (x + y, -y) = W0 n (x, y) := by
  exact W0_perm refl2Step refl2Step_invol
    (fun p => (p.1 + p.2, -p.2))
    (fun ⟨_, _⟩ ⟨_, _⟩ => by simp [Prod.ext_iff]; omega)
    (by simp) (fun ⟨_, _⟩ => by simp)
    (fun s => by fin_cases s <;> rfl) (x, y)

private lemma W0_y_sym (n : ℕ) (x y : ℤ) : W0 n (x, -x - y) = W0 n (x, y) := by
  have h1 := W0_s1 n x y
  have h2 := W0_neg n (-x) (x + y)
  rw [neg_neg, neg_add, ← sub_eq_add_neg] at h2
  exact h2.trans h1

private def T (n : ℕ) (k : ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin 6)).filter fun w => (walkPos w n).1 = k).card

private lemma W0_eq_zero_of_lt {n : ℕ} {x y : ℤ} (h : y < -(n : ℤ) ∨ (n : ℤ) < y) :
    W0 n (x, y) = 0 := by
  unfold W0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ heq
  have hb := walkPos_bounds w n le_rfl
  rw [heq] at hb
  omega

private lemma T_eq_sum_Icc (n : ℕ) (x : ℤ) (a b : ℤ) (ha : a ≤ -(n : ℤ)) (hb : (n : ℤ) ≤ b) :
    T n x = ∑ y ∈ Finset.Icc a b, W0 n (x, y) := by
  unfold T W0
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin n → Fin 6 => (walkPos w n).2)
    (t := Finset.Icc a b)]
  · apply Finset.sum_congr rfl
    intro y _
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hbnd := walkPos_bounds w n le_rfl
    omega

private lemma walkCount_eq_sum_Q0 (n : ℕ) :
    walkCount n = ∑ y ∈ Finset.range (n + 1), Q0 n y := by
  unfold walkCount Q0
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin n → Fin 6 => (walkPos w n).2.toNat)
    (t := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro y _
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, hy⟩
      refine ⟨hv, ?_⟩
      have hge := (hv.1 ⟨n, Nat.lt_succ_self n⟩).2
      dsimp at hge
      omega
    · rintro ⟨hv, hy⟩
      exact ⟨hv, by rw [hy]; simp⟩
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [Finset.mem_coe, Finset.mem_range]
    have hbnd := walkPos_bounds w n le_rfl
    have hge := (hw.1 ⟨n, Nat.lt_succ_self n⟩).2
    omega

private lemma half_sum_sym (f : ℤ → ℤ) (N c : ℤ) (hN : 0 ≤ N)
    (hsym : ∀ y, f (c - y) = f y) (hzero : ∀ y, y < -N ∨ N < y → f y = 0)
    (M : ℤ) (hM : N + |c| + 5 ≤ M) :
    ∑ y ∈ Finset.Icc (-M) M, f y =
      ∑ y ∈ Finset.Icc 0 M, f y + ∑ y ∈ Finset.Icc 0 M, f (y + c + 1) := by
  have hsplit : Finset.Icc (-M) M = Finset.Icc (-M) (-1) ∪ Finset.Icc 0 M := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (-M) (-1)) (Finset.Icc 0 M) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, add_comm]
  congr 1
  have hbij : ∑ y ∈ Finset.Icc (-M) (-1), f y = ∑ z ∈ Finset.Icc (c + 1) (c + M), f z := by
    apply Finset.sum_nbij (fun y => c - y)
    · intro y hy
      simp only [Finset.mem_Icc] at hy ⊢; omega
    · intro y₁ _ y₂ _ h; dsimp at h; omega
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_Icc] at hz
      refine ⟨c - z, ?_, by ring⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro y _; exact (hsym y).symm
  rw [hbij]
  have hshift : ∑ y ∈ Finset.Icc 0 M, f (y + c + 1) =
      ∑ z ∈ Finset.Icc (c + 1) (c + M + 1), f z := by
    apply Finset.sum_nbij (fun y => y + c + 1)
    · intro y hy
      simp only [Finset.mem_Icc] at hy ⊢; omega
    · intro y₁ _ y₂ _ h; dsimp at h; omega
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_Icc] at hz
      refine ⟨z - c - 1, ?_, by ring⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    · intro y _; rfl
  rw [hshift]
  have hins : Finset.Icc (c + 1) (c + M + 1) =
      insert (c + M + 1) (Finset.Icc (c + 1) (c + M)) := by
    have := abs_nonneg c
    ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : c + M + 1 ∉ Finset.Icc (c + 1) (c + M) := by
    simp only [Finset.mem_Icc]; omega
  rw [hins, Finset.sum_insert hnotmem]
  have hz : f (c + M + 1) = 0 := hzero _ (by right; have := le_abs_self c; have := neg_le_abs c; omega)
  rw [hz, zero_add]

/-- The key combinatorial identity: `2 * walkCount n = 2 * T n 0 - 2 * T n 2 + T n 3 - T n 1`. -/
private lemma two_walkCount_eq_T (n : ℕ) :
    2 * (walkCount n : ℤ) =
      2 * (T n 0 : ℤ) - 2 * (T n 2 : ℤ) + (T n 3 : ℤ) - (T n 1 : ℤ) := by
  let M : ℤ := (n : ℤ) + 10
  have hwc : (walkCount n : ℤ) = ∑ y ∈ Finset.Icc (0 : ℤ) M,
      ((W0 n (0, y) : ℤ) - (W0 n (2, y - 1) : ℤ) - (W0 n (-1, y + 2) : ℤ) +
        (W0 n (3, y) : ℤ) + (W0 n (0, y + 3) : ℤ) - (W0 n (2, y + 2) : ℤ)) := by
    rw [walkCount_eq_sum_Q0, Nat.cast_sum]
    have hsum1 : ∑ y ∈ Finset.range (n + 1), (Q0 n y : ℤ) =
        ∑ y ∈ Finset.range (n + 1),
          ((W0 n (0, (y : ℤ)) : ℤ) - (W0 n (2, (y : ℤ) - 1) : ℤ) -
            (W0 n (-1, (y : ℤ) + 2) : ℤ) + (W0 n (3, (y : ℤ)) : ℤ) +
            (W0 n (0, (y : ℤ) + 3) : ℤ) - (W0 n (2, (y : ℤ) + 2) : ℤ)) := by
      exact Finset.sum_congr rfl fun y _ => Q0_eq_alt_sum n y
    rw [hsum1]
    have hsplit : Finset.Icc (0 : ℤ) M =
        Finset.Icc (0 : ℤ) (n : ℤ) ∪ Finset.Icc ((n : ℤ) + 1) M := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (0 : ℤ) (n : ℤ)) (Finset.Icc ((n : ℤ) + 1) M) := by
      rw [Finset.disjoint_left]; intro y h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ y ∈ Finset.Icc ((n : ℤ) + 1) M,
        ((W0 n (0, y) : ℤ) - (W0 n (2, y - 1) : ℤ) - (W0 n (-1, y + 2) : ℤ) +
          (W0 n (3, y) : ℤ) + (W0 n (0, y + 3) : ℤ) - (W0 n (2, y + 2) : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro y hy
      simp only [Finset.mem_Icc] at hy
      have h0 : W0 n (0, y) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
      have h1 : W0 n (-1, y + 2) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
      have h3 : W0 n (3, y) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
      have h4 : W0 n (0, y + 3) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
      have h5 : W0 n (2, y + 2) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
      have h2 : W0 n (2, y - 1) = 0 := by
        rw [← W0_s2 n 2 (y - 1)]
        have : W0 n (2 + (y - 1), -(y - 1)) = 0 := by
          unfold W0
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ heq
          have hb := walkPos_bounds w n le_rfl
          rw [heq] at hb
          omega
        exact this
      simp [h0, h1, h2, h3, h4, h5]
    rw [htail, add_zero]
    apply Finset.sum_nbij (fun y : ℕ => (y : ℤ))
    · intro y hy; simp only [Finset.mem_range, Finset.mem_Icc] at hy ⊢; omega
    · intro y₁ _ y₂ _ h; dsimp at h; omega
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_Icc] at hy
      refine ⟨y.toNat, ?_, by dsimp; omega⟩
      simp only [Finset.mem_coe, Finset.mem_range]; omega
    · intro y _; rfl
  -- Split into the 6 sums over `Icc 0 M`.
  rw [hwc]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Evaluate each pair using `half_sum_sym`.
  have hT0 : (T n 0 : ℤ) =
      ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (0, y) : ℤ) +
      ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (0, y + 1) : ℤ) := by
    rw [T_eq_sum_Icc n 0 (-M) M (by omega) (by omega), Nat.cast_sum]
    have := half_sum_sym (fun y => (W0 n (0, y) : ℤ)) n 0 (by omega)
      (fun y => by simpa using congrArg (Nat.cast (R := ℤ)) (W0_y_sym n 0 y))
      (fun y hy => by exact_mod_cast W0_eq_zero_of_lt hy) M (by simp [M])
    simpa only [add_zero] using this
  have h0_shift : ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (0, y + 1) : ℤ) =
      (W0 n (0, 1) : ℤ) + (W0 n (0, 2) : ℤ) +
        ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (0, y + 3) : ℤ) := by
    have h1 : ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (0, y + 1) : ℤ) =
        ∑ z ∈ Finset.Icc (1 : ℤ) (M + 1), (W0 n (0, z) : ℤ) := by
      apply Finset.sum_nbij (· + 1)
      · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro _ _ _ _ h; linarith
      · intro z hz; simp only [Finset.mem_coe, Finset.mem_Icc] at hz
        exact ⟨z - 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by ring⟩
      · intro _ _; rfl
    have h3 : ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (0, y + 3) : ℤ) =
        ∑ z ∈ Finset.Icc (3 : ℤ) (M + 3), (W0 n (0, z) : ℤ) := by
      apply Finset.sum_nbij (· + 3)
      · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro _ _ _ _ h; linarith
      · intro z hz; simp only [Finset.mem_coe, Finset.mem_Icc] at hz
        exact ⟨z - 3, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by ring⟩
      · intro _ _; rfl
    rw [h1, h3]
    have hA : Finset.Icc (1 : ℤ) (M + 1) =
        insert 1 (insert 2 (Finset.Icc (3 : ℤ) (M + 1))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hB : Finset.Icc (3 : ℤ) (M + 3) =
        insert (M + 3) (insert (M + 2) (Finset.Icc (3 : ℤ) (M + 1))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hA, hB, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hz1 : W0 n (0, M + 3) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
    have hz2 : W0 n (0, M + 2) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
    simp [hz1, hz2]; ring
  have hT2 : (T n 2 : ℤ) =
      ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (2, y) : ℤ) +
      ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (2, y - 1) : ℤ) := by
    rw [T_eq_sum_Icc n 2 (-M) M (by omega) (by omega), Nat.cast_sum]
    have := half_sum_sym (fun y => (W0 n (2, y) : ℤ)) n (-2) (by omega)
      (fun y => by exact_mod_cast W0_y_sym n 2 y)
      (fun y hy => by exact_mod_cast W0_eq_zero_of_lt hy) M (by simp [M]; omega)
    simpa only [show ∀ y : ℤ, y + -2 + 1 = y - 1 by intro y; ring] using this
  have h2_shift : ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (2, y) : ℤ) =
      (W0 n (2, 0) : ℤ) + (W0 n (2, 1) : ℤ) +
        ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (2, y + 2) : ℤ) := by
    have h2 : ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (2, y + 2) : ℤ) =
        ∑ z ∈ Finset.Icc (2 : ℤ) (M + 2), (W0 n (2, z) : ℤ) := by
      apply Finset.sum_nbij (· + 2)
      · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro _ _ _ _ h; linarith
      · intro z hz; simp only [Finset.mem_coe, Finset.mem_Icc] at hz
        exact ⟨z - 2, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by ring⟩
      · intro _ _; rfl
    rw [h2]
    have hA : Finset.Icc (0 : ℤ) M = insert 0 (insert 1 (Finset.Icc (2 : ℤ) M)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hB : Finset.Icc (2 : ℤ) (M + 2) =
        insert (M + 2) (insert (M + 1) (Finset.Icc (2 : ℤ) M)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hA, hB, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hz1 : W0 n (2, M + 2) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
    have hz2 : W0 n (2, M + 1) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
    simp [hz1, hz2]; ring
  have hT1 : (T n 1 : ℤ) = 2 * ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (1, y) : ℤ) := by
    rw [T_eq_sum_Icc n 1 (-M) M (by omega) (by omega), Nat.cast_sum]
    have := half_sum_sym (fun y => (W0 n (1, y) : ℤ)) n (-1) (by omega)
      (fun y => by exact_mod_cast W0_y_sym n 1 y)
      (fun y hy => by exact_mod_cast W0_eq_zero_of_lt hy) M (by simp [M]; omega)
    simpa only [show ∀ y : ℤ, y + -1 + 1 = y by intro y; ring, two_mul] using this
  have h1_shift : ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (1, y) : ℤ) =
      (W0 n (1, 0) : ℤ) + ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (-1, y + 2) : ℤ) := by
    have heq : ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (-1, y + 2) : ℤ) =
        ∑ z ∈ Finset.Icc (1 : ℤ) (M + 1), (W0 n (1, z) : ℤ) := by
      apply Finset.sum_nbij (· + 1)
      · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
      · intro _ _ _ _ h; linarith
      · intro z hz; simp only [Finset.mem_coe, Finset.mem_Icc] at hz
        exact ⟨z - 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by ring⟩
      · intro y _
        have := W0_s1 n 1 (y + 1)
        simpa [show 1 + (y + 1) = y + 2 by ring] using congrArg (Nat.cast (R := ℤ)) this
    rw [heq]
    have hA : Finset.Icc (0 : ℤ) M = insert 0 (Finset.Icc (1 : ℤ) M) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hB : Finset.Icc (1 : ℤ) (M + 1) = insert (M + 1) (Finset.Icc (1 : ℤ) M) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hA, hB, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hz1 : W0 n (1, M + 1) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
    simp [hz1]
  have hT3 : (T n 3 : ℤ) =
      2 * (W0 n (3, -1) : ℤ) + 2 * ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (3, y) : ℤ) := by
    rw [T_eq_sum_Icc n 3 (-M) M (by omega) (by omega), Nat.cast_sum]
    have := half_sum_sym (fun y => (W0 n (3, y) : ℤ)) n (-3) (by omega)
      (fun y => by exact_mod_cast W0_y_sym n 3 y)
      (fun y hy => by exact_mod_cast W0_eq_zero_of_lt hy) M (by simp [M]; omega)
    have h3s : ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (3, y + -3 + 1) : ℤ) =
        (W0 n (3, -2) : ℤ) + (W0 n (3, -1) : ℤ) +
          ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (3, y) : ℤ) := by
      have hsh : ∑ y ∈ Finset.Icc (0 : ℤ) M, (W0 n (3, y + -3 + 1) : ℤ) =
          ∑ z ∈ Finset.Icc (-2 : ℤ) (M - 2), (W0 n (3, z) : ℤ) := by
        apply Finset.sum_nbij (· - 2)
        · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
        · intro _ _ _ _ h; linarith
        · intro z hz; simp only [Finset.mem_coe, Finset.mem_Icc] at hz
          exact ⟨z + 2, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by ring⟩
        · intro y _; congr 2; ring
      rw [hsh]
      have hA : Finset.Icc (-2 : ℤ) (M - 2) =
          insert (-2) (insert (-1) (Finset.Icc (0 : ℤ) (M - 2))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hB : Finset.Icc (0 : ℤ) M =
          insert M (insert (M - 1) (Finset.Icc (0 : ℤ) (M - 2))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hA, hB, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
      have hz1 : W0 n (3, M) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
      have hz2 : W0 n (3, M - 1) = 0 := W0_eq_zero_of_lt (Or.inr (by omega))
      simp [hz1, hz2]; ring
    have h3eq : W0 n (3, -2) = W0 n (3, -1) := by
      simpa using W0_y_sym n 3 (-1)
    rw [this, h3s, h3eq]
    ring
  -- Single-point cancellations by `S_3` symmetries.
  have hc1 : W0 n (0, 1) = W0 n (1, 0) := (W0_swap n 0 1).symm
  have hc2 : W0 n (0, 2) = W0 n (2, 0) := (W0_swap n 0 2).symm
  have hc3 : W0 n (3, -1) = W0 n (2, 1) := by
    have := W0_s2 n 2 1
    simpa using this
  linarith

/-! ### Part 4: Trinomial recurrence, ODE for `F0`, and van Hoeij's g.f. -/

private lemma T_zero (k : ℤ) : T 0 k = if k = 0 then 1 else 0 := by
  unfold T
  by_cases hk : k = 0
  · subst hk
    have : ((Finset.univ : Finset (Fin 0 → Fin 6)).filter fun w => (walkPos w 0).1 = 0) =
        Finset.univ := by
      ext w; simp [walkPos_zero]
    rw [if_pos rfl, this, Finset.card_univ]
    simp
  · rw [if_neg hk, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _
    simp [walkPos_zero, Ne.symm hk]

private lemma T_neg (n : ℕ) (k : ℤ) : T n (-k) = T n k := by
  unfold T
  apply Finset.card_bij (fun w _ => fun i => negStep (w i))
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hsum : ∀ s : Finset (Fin n),
        (∑ i ∈ s, stepVec (negStep (w i))).1 = -(∑ i ∈ s, stepVec (w i)).1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.fst_add, Prod.fst_add, ih]
        have h1 : (stepVec (negStep (w a))).1 = -(stepVec (w a)).1 := by
          generalize w a = t; fin_cases t <;> rfl
        rw [h1]; ring
    rw [walkPos_full] at hw
    rw [walkPos_full, hsum, hw, neg_neg]
  · intro w₁ _ w₂ _ heq
    funext i
    have := congrArg negStep (congrFun heq i)
    have hinv : ∀ s : Fin 6, negStep (negStep s) = s := fun s => by fin_cases s <;> rfl
    rwa [hinv, hinv] at this
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hinv : ∀ s : Fin 6, negStep (negStep s) = s := fun s => by fin_cases s <;> rfl
    refine ⟨fun i => negStep (w i), ?_, funext fun i => hinv (w i)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum : ∀ s : Finset (Fin n),
        (∑ i ∈ s, stepVec (negStep (w i))).1 = -(∑ i ∈ s, stepVec (w i)).1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Prod.fst_add, Prod.fst_add, ih]
        have h1 : (stepVec (negStep (w a))).1 = -(stepVec (w a)).1 := by
          generalize w a = t; fin_cases t <;> rfl
        rw [h1]; ring
    rw [walkPos_full] at hw
    rw [walkPos_full, hsum, hw]

private lemma T_succ (n : ℕ) (k : ℤ) :
    T (n + 1) k = 2 * T n (k - 1) + 2 * T n k + 2 * T n (k + 1) := by
  unfold T
  rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (n + 1) → Fin 6 => w (Fin.last n))
    (t := (Finset.univ : Finset (Fin 6)))]
  · have hfib : ∀ s : Fin 6,
        (((Finset.univ : Finset (Fin (n + 1) → Fin 6)).filter fun w => (walkPos w (n + 1)).1 = k).filter
          fun w => w (Fin.last n) = s).card =
        ((Finset.univ : Finset (Fin n → Fin 6)).filter fun w =>
          (walkPos w n).1 = k - (stepVec s).1).card := by
      intro s
      apply Finset.card_bij (fun w _ => fun i : Fin n => w i.castSucc)
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rcases hw with ⟨hpos, hlast⟩
        rw [walkPos_succ w (Nat.lt_succ_self n)] at hpos
        have heq_prev : walkPos w n = walkPos (fun i : Fin n => w i.castSucc) n := by
          rw [walkPos_full]
          unfold walkPos
          symm
          apply Finset.sum_nbij (fun i : Fin n => i.castSucc)
          · intro i _; simp [Finset.mem_filter]
          · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective n h
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, by simp, Fin.ext rfl⟩
          · intro i _; rfl
        have hfl : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
        rw [heq_prev, hfl, hlast, Prod.fst_add] at hpos
        omega
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun heq j) i
        exact hw₁.2.trans hw₂.2.symm
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        let w' : Fin (n + 1) → Fin 6 := Fin.snoc w s
        refine ⟨w', ?_, by funext i; simp [w']⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, by simp [w']⟩
        rw [walkPos_succ w' (Nat.lt_succ_self n)]
        have heq_prev : walkPos w' n = walkPos w n := by
          rw [walkPos_full]
          unfold walkPos
          symm
          apply Finset.sum_nbij (fun i : Fin n => i.castSucc)
          · intro i _; simp [Finset.mem_filter]
          · intro i₁ _ i₂ _ h; exact Fin.castSucc_injective n h
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, hj⟩, by simp, Fin.ext rfl⟩
          · intro i _; simp [w']
        have hfl : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
        rw [heq_prev, hfl, show w' (Fin.last n) = s by simp [w'], Prod.fst_add, hw]
        ring
    rw [Finset.sum_congr rfl fun s _ => hfib s]
    rw [Fin.sum_univ_six]
    simp only [stepVec, sub_neg_eq_add, sub_zero]
    ring
  · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)

/-- Elementary 5-line inductive identity `k * T (n + 1) k = 2 * (n + 1) * (T n (k - 1) - T n (k + 1))`. -/
private lemma T_deriv_id (n : ℕ) : ∀ k : ℤ,
    (k : ℚ) * (T (n + 1) k : ℚ) =
      2 * ((n : ℚ) + 1) * ((T n (k - 1) : ℚ) - (T n (k + 1) : ℚ)) := by
  induction n with
  | zero =>
    intro k
    rw [T_succ 0 k]
    simp only [T_zero, Nat.cast_zero, zero_add]
    by_cases h1 : k = 1
    · subst h1; norm_num
    · by_cases h2 : k = -1
      · subst h2; norm_num
      · by_cases h0 : k = 0
        · subst h0; norm_num
        · have hm : k - 1 ≠ 0 := by omega
          have hp : k + 1 ≠ 0 := by omega
          simp [h0, hm, hp]
  | succ n ih =>
    intro k
    have hrec := congrArg (Nat.cast (R := ℚ)) (T_succ (n + 1) k)
    have hrec_m := congrArg (Nat.cast (R := ℚ)) (T_succ n (k - 1))
    have hrec_p := congrArg (Nat.cast (R := ℚ)) (T_succ n (k + 1))
    have ihm := ih (k - 1)
    have ih0 := ih k
    have ihp := ih (k + 1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hrec hrec_m hrec_p
    push_cast at ihm ih0 ihp ⊢
    have e1 : k - 1 - 1 = k - 2 := by ring
    have e2 : k - 1 + 1 = k := by ring
    have e3 : k + 1 - 1 = k := by ring
    have e4 : k + 1 + 1 = k + 2 := by ring
    rw [e1, e2] at hrec_m ihm
    rw [e3, e4] at hrec_p ihp
    linear_combination (k : ℚ) * hrec + 2 * ihm + 2 * ih0 + 2 * ihp -
      2 * ((n : ℚ) + 1) * hrec_m + 2 * ((n : ℚ) + 1) * hrec_p

private lemma T0_rec (n : ℕ) :
    ((n : ℚ) + 2) * (T (n + 2) 0 : ℚ) =
      (4 * (n : ℚ) + 6) * (T (n + 1) 0 : ℚ) + 12 * ((n : ℚ) + 1) * (T n 0 : ℚ) := by
  have h0a := congrArg (Nat.cast (R := ℚ)) (T_succ (n + 1) 0)
  have h0b := congrArg (Nat.cast (R := ℚ)) (T_succ n 0)
  have h1a := congrArg (Nat.cast (R := ℚ)) (T_succ n 1)
  have hd := T_deriv_id n 1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, zero_sub, zero_add,
    show (1 : ℤ) - 1 = 0 by rfl, show (1 : ℤ) + 1 = 2 by rfl, T_neg] at h0a h0b h1a hd
  push_cast at hd
  linear_combination ((n : ℚ) + 2) * h0a - 2 * ((n : ℚ) + 1) * h0b +
    4 * ((n : ℚ) + 1) * h1a + 4 * hd

private lemma coeff_X_mul (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * F) = if n = 0 then 0 else coeff (n - 1) F := by
  cases n with
  | zero => simp
  | succ k => simp [coeff_succ_X_mul]

private lemma coeff_X_sq_mul (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (X ^ 2 * F) = if n < 2 then 0 else coeff (n - 2) F := by
  rw [pow_two, mul_assoc]
  cases n with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [coeff_succ_X_mul]
    | succ m => simp [coeff_succ_X_mul]

private lemma coeff_X_cube_mul (F : PowerSeries ℚ) (n : ℕ) :
    coeff n (X ^ 3 * F) = if n < 3 then 0 else coeff (n - 3) F := by
  rw [show X ^ 3 * F = X * (X ^ 2 * F) by ring]
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_X_sq_mul]
    by_cases hk : k < 2
    · rw [if_pos hk, if_pos (by omega)]
    · rw [if_neg hk, if_neg (by omega)]
      congr 1

private lemma ps_eq_of_deriv_eq_zero {H : PowerSeries ℚ}
    (hd : PowerSeries.derivative ℚ H = 0) (h0 : coeff 0 H = 1) : H = 1 := by
  ext n
  cases n with
  | zero => simpa using h0
  | succ k =>
    have hk := congrArg (coeff k) hd
    rw [coeff_derivative, map_zero] at hk
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have : coeff (k + 1) H = 0 := by
      have : ((k + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact (mul_eq_zero.mp (by simpa [mul_comm] using hk)).resolve_left this
    simp [this]

theorem part2 :
    ∃ S : PowerSeries ℚ,
      S ^ 2 = 1 - 4 * X - 12 * X ^ 2 ∧
      coeff 0 S = 1 ∧
      32 * X ^ 3 * PowerSeries.mk (fun n => (walkCount n : ℚ)) =
        (1 - 6 * X) * S - 4 * X ^ 2 + 8 * X - 1 := by
  let F : ℤ → PowerSeries ℚ := fun k => PowerSeries.mk (fun n => (T n k : ℚ))
  let G : PowerSeries ℚ := PowerSeries.mk (fun n => (walkCount n : ℚ))
  have hF0_0 : T 0 0 = 1 := by simp [T_zero]
  have hF0_1 : T 1 0 = 2 := by
    rw [T_succ 0 0]; simp [T_zero]
  -- Relations between `F 0, F 1, F 2, F 3`.
  have hrel0 : 4 * X * F 1 = (1 - 2 * X) * F 0 - 1 := by
    have h2 : (2 : PowerSeries ℚ) = C 2 := (map_ofNat C 2).symm
    have h4 : (4 : PowerSeries ℚ) = C 4 := (map_ofNat C 4).symm
    rw [show 4 * X * F 1 = C 4 * (X * F 1) by rw [← h4]; ring,
      show (1 - 2 * X) * F 0 - 1 = F 0 - C 2 * (X * F 0) - 1 by rw [← h2]; ring]
    ext n
    simp only [map_sub, coeff_C_mul, coeff_X_mul, coeff_one, F, coeff_mk]
    cases n with
    | zero => simp [hF0_0]
    | succ m =>
      have hrec := congrArg (Nat.cast (R := ℚ)) (T_succ m 0)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, zero_sub, zero_add, T_neg] at hrec
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      linarith
  have hrel1 : 2 * X * F 2 = (1 - 2 * X) * F 1 - 2 * X * F 0 := by
    have h2 : (2 : PowerSeries ℚ) = C 2 := (map_ofNat C 2).symm
    rw [show 2 * X * F 2 = C 2 * (X * F 2) by rw [← h2]; ring,
      show (1 - 2 * X) * F 1 - 2 * X * F 0 =
        F 1 - C 2 * (X * F 1) - C 2 * (X * F 0) by rw [← h2]; ring]
    ext n
    simp only [map_sub, coeff_C_mul, coeff_X_mul, F, coeff_mk]
    cases n with
    | zero => simp [T_zero]
    | succ m =>
      have hrec := congrArg (Nat.cast (R := ℚ)) (T_succ m 1)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        show (1 : ℤ) - 1 = 0 by rfl, show (1 : ℤ) + 1 = 2 by rfl] at hrec
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      linarith
  have hrel2 : 2 * X * F 3 = (1 - 2 * X) * F 2 - 2 * X * F 1 := by
    have h2 : (2 : PowerSeries ℚ) = C 2 := (map_ofNat C 2).symm
    rw [show 2 * X * F 3 = C 2 * (X * F 3) by rw [← h2]; ring,
      show (1 - 2 * X) * F 2 - 2 * X * F 1 =
        F 2 - C 2 * (X * F 2) - C 2 * (X * F 1) by rw [← h2]; ring]
    ext n
    simp only [map_sub, coeff_C_mul, coeff_X_mul, F, coeff_mk]
    cases n with
    | zero => simp [T_zero]
    | succ m =>
      have hrec := congrArg (Nat.cast (R := ℚ)) (T_succ m 2)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ℤ) - 1 = 1 by rfl, show (2 : ℤ) + 1 = 3 by rfl] at hrec
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      linarith
  have hG_rel : 2 * G = 2 * F 0 - 2 * F 2 + F 3 - F 1 := by
    have h2 : (2 : PowerSeries ℚ) = C 2 := (map_ofNat C 2).symm
    rw [show 2 * G = C 2 * G by rw [← h2],
      show 2 * F 0 - 2 * F 2 + F 3 - F 1 = C 2 * F 0 - C 2 * F 2 + F 3 - F 1 by rw [← h2]]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, F, G, coeff_mk]
    have := congrArg (Int.cast (R := ℚ)) (two_walkCount_eq_T n)
    push_cast at this
    exact this
  -- ODE for `F 0` and `(F 0)^2 * (1 - 4*X - 12*X^2) = 1`.
  have hODE : PowerSeries.derivative ℚ (F 0) * (1 - 4 * X - 12 * X ^ 2) =
      F 0 * (2 + 12 * X) := by
    set dF := PowerSeries.derivative ℚ (F 0)
    have h2 : (2 : PowerSeries ℚ) = C 2 := (map_ofNat C 2).symm
    have h4 : (4 : PowerSeries ℚ) = C 4 := (map_ofNat C 4).symm
    have h12 : (12 : PowerSeries ℚ) = C 12 := (map_ofNat C 12).symm
    rw [show dF * (1 - 4 * X - 12 * X ^ 2) =
        dF - C 4 * (X * dF) - C 12 * (X ^ 2 * dF) by rw [← h4, ← h12]; ring,
      show F 0 * (2 + 12 * X) = C 2 * F 0 + C 12 * (X * F 0) by rw [← h2, ← h12]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_mul, coeff_X_sq_mul, dF, coeff_derivative,
      F, coeff_mk]
    cases n with
    | zero => simp [hF0_0, hF0_1]
    | succ m =>
      have hrec := T0_rec m
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      cases m with
      | zero =>
        have hF0_2 : T 2 0 = 12 := by
          rw [T_succ 1 0]
          simp only [zero_sub, zero_add, T_neg]
          rw [T_succ 0 1, T_succ 0 0]
          simp [T_zero]
        simp [hF0_0, hF0_1, hF0_2]
        norm_num
      | succ k =>
        simp only [show ¬ k + 1 + 1 < 2 by omega, ↓reduceIte,
          show k + 1 + 1 - 2 = k by omega]
        push_cast at hrec ⊢
        linarith
  have hF0_sq : (F 0) ^ 2 * (1 - 4 * X - 12 * X ^ 2) = 1 := by
    apply ps_eq_of_deriv_eq_zero
    · simp [← map_ofNat C]
      simp only [map_ofNat]
      linear_combination 2 * F 0 * hODE
    · simp [F, hF0_0]
  -- Set `S = (1 - 4*X - 12*X^2) * F 0` and eliminate `F 1, F 2, F 3`.
  refine ⟨(1 - 4 * X - 12 * X ^ 2) * F 0, ?_, ?_, ?_⟩
  · linear_combination (1 - 4 * X - 12 * X ^ 2) * hF0_sq
  · simp [F, hF0_0]
  · linear_combination 16 * X ^ 3 * hG_rel + 8 * X ^ 2 * hrel2 +
      4 * X * (1 - 6 * X) * hrel1 + (1 - 8 * X + 4 * X ^ 2) * hrel0

theorem part3 :
    ∀ n : ℕ, 2 ≤ n →
      (3 + (n : ℚ)) * (walkCount n : ℚ) + (-4 * (n : ℚ)) * (walkCount (n - 1) : ℚ) +
        (12 - 12 * (n : ℚ)) * (walkCount (n - 2) : ℚ) = 0 := by
  obtain ⟨S, hS1, hS0, hG⟩ := part2
  intro n hn
  have h := part1 S (PowerSeries.mk fun k => (walkCount k : ℚ)) hS1 hS0 hG n hn
  simpa only [coeff_mk] using h

end A151483Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a151483_c2.main :=
  ⟨A151483Proof.part1, A151483Proof.part2, A151483Proof.part3⟩
