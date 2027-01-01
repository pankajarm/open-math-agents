import OMAStatements.S_mo_332540_c2
import Mathlib

open Asymptotics Filter Finset OMA.S_mo_332540_c2

namespace GapAux


lemma mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma gap_ge (n : ℕ) : 1 ≤ gap n := by
  have h : Nat.nth Nat.Prime n + 1 ≤ Nat.nth Nat.Prime (n + 1) := mono (Nat.lt_succ_self n)
  have : ((Nat.nth Nat.Prime n : ℝ)) + 1 ≤ Nat.nth Nat.Prime (n + 1) := by exact_mod_cast h
  unfold gap; linarith

lemma idx (n : ℕ) : n ≤ Nat.nth Nat.Prime (n + 1) := (Nat.le_succ n).trans (mono.id_le (n + 1))

lemma tendsP : Tendsto (fun n => (Nat.nth Nat.Prime (n + 1) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))

lemma tendsL : Tendsto (fun n => Real.log (Nat.nth Nat.Prime (n + 1))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsP

lemma small {α : ℝ} (hα : 1 < α) : ∀ᶠ x in atTop, gapCount (· ≤ ·) 1 (1 - α) x = 0 := by
  have h1 : Tendsto (fun x => Real.log x ^ (-(α - 1))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp Real.tendsto_log_atTop
  filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with x hx
  unfold gapCount
  rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
  rintro n - ⟨-, h⟩
  have := gap_ge n
  rw [neg_sub] at hx
  linarith

lemma large {a : ℝ} (ha : 0 < a) : (∀ᶠ x in atTop, gapCount (· ≥ ·) 1 a x = 0) ↔
    ∀ᶠ n in atTop, gap n < Real.log (Nat.nth Nat.Prime (n + 1)) ^ a := by
  constructor
  · intro h
    filter_upwards [tendsP.eventually h] with n hn
    unfold gapCount at hn
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff] at hn
    have h2 := hn (x := n) (by
      rw [mem_range, Nat.floor_natCast]
      exact Nat.lt_succ_of_le (idx n))
    by_contra h3
    exact h2 ⟨le_rfl, by simpa using h3⟩
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have h1 : Tendsto (fun x => Real.log x ^ a) atTop atTop :=
      (tendsto_rpow_atTop ha).comp Real.tendsto_log_atTop
    have h2 : ∀ᶠ x in atTop, ∀ n ∈ range N, gap n < Real.log x ^ a :=
      (eventually_all_finset _).2 fun n _ => h1.eventually_gt_atTop _
    filter_upwards [h2] with x hx
    unfold gapCount
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro n - ⟨hnx, h⟩
    rw [one_mul] at h
    refine absurd h (not_le.2 ?_)
    by_cases hn : n < N
    · exact hx n (mem_range.2 hn)
    · refine (hN n (not_lt.1 hn)).trans_le ?_
      have h3 : (1 : ℝ) ≤ Nat.nth Nat.Prime (n + 1) := by
        exact_mod_cast (Nat.prime_nth_prime (n + 1)).one_lt.le
      exact Real.rpow_le_rpow (Real.log_nonneg h3) (Real.log_le_log (by linarith) hnx) ha.le

lemma symm_iff {α : ℝ} (hα : 1 < α) : GapSymmetry α ↔
    ∀ᶠ n in atTop, gap n < Real.log (Nat.nth Nat.Prime (n + 1)) ^ (1 + α) := by
  rw [← large (by linarith : 0 < 1 + α)]
  have h0 : (fun x => gapCount (· ≤ ·) 1 (1 - α) x) =ᶠ[atTop] 0 := small hα
  unfold GapSymmetry
  constructor
  · intro h
    exact (isEquivalent_zero_iff_eventually_zero.1 (h.symm.congr_right h0))
  · intro h
    exact (isEquivalent_zero_iff_eventually_zero.2 h0).trans
      (isEquivalent_zero_iff_eventually_zero.2 h).symm

lemma rpow_little {a b : ℝ} (h : a < b) :
    (fun x : ℝ => x ^ a) =o[atTop] fun x : ℝ => x ^ b := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx h0
    exact absurd h0 (Real.rpow_pos_of_pos hx b).ne'
  · refine (tendsto_rpow_neg_atTop (by linarith : 0 < b - a)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_sub hx, neg_sub]

lemma all_iff : (∀ α : ℝ, 1 < α → GapSymmetry α) ↔
      ∀ ε : ℝ, 0 < ε → gap =O[atTop] fun n => Real.log (Nat.nth Nat.Prime (n + 1)) ^ (2 + ε) := by
  constructor
  · intro h ε hε
    have h1 := (symm_iff (by linarith : 1 < 1 + ε)).1 (h _ (by linarith))
    refine IsBigO.of_bound 1 ?_
    filter_upwards [h1] with n hn
    have h2 := gap_ge n
    rw [show 1 + (1 + ε) = 2 + ε by ring] at hn
    rw [one_mul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    exact hn.le
  · intro h α hα
    rw [symm_iff hα]
    have h1 := h ((α - 1) / 2) (by linarith)
    have h2 : (fun n => Real.log (Nat.nth Nat.Prime (n + 1)) ^ (2 + (α - 1) / 2)) =o[atTop]
        fun n => Real.log (Nat.nth Nat.Prime (n + 1)) ^ (1 + α) :=
      (rpow_little (by linarith : 2 + (α - 1) / 2 < 1 + α)).comp_tendsto tendsL
    filter_upwards [(h1.trans_isLittleO h2).bound (by norm_num : (0 : ℝ) < 1 / 2),
      tendsL.eventually_gt_atTop 0] with n hn hl
    have h3 := gap_ge n
    have h4 := Real.rpow_pos_of_pos hl (1 + α)
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h4.le] at hn
    linarith

end GapAux

open GapAux in
theorem OMA.solution : type_of% @OMA.S_mo_332540_c2.main := by
  refine ⟨fun α hα => small hα, fun α hα => symm_iff hα, all_iff, fun h => all_iff.2 fun ε hε => ?_⟩
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [tendsL.eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ Nat.nth Nat.Prime n := by exact_mod_cast (Nat.prime_nth_prime n).one_lt.le
  have h2 : Real.log (Nat.nth Nat.Prime n) ≤ Real.log (Nat.nth Nat.Prime (n + 1)) :=
    Real.log_le_log (by linarith) (by exact_mod_cast (mono (Nat.lt_succ_self n)).le)
  have h0 := Real.log_nonneg h1
  rw [one_mul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  calc Real.log (Nat.nth Nat.Prime n) ^ 2 ≤ Real.log (Nat.nth Nat.Prime (n + 1)) ^ 2 :=
        pow_le_pow_left₀ h0 h2 2
    _ = Real.log (Nat.nth Nat.Prime (n + 1)) ^ (2 : ℝ) := by norm_cast
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
