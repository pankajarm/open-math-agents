import OMAStatements.S_mo_160050_c2
import Mathlib

/-!
Counting proof. The keys on which the strategy succeeds lie in the union, over the histories `ℓ` of length `n < k`, of the
sets of keys agreeing with `g ℓ` in at least `91` places. There are at most `101^n` histories of length `n` and each set
has at most `C(100,91) 6^9` elements, which is too few to cover all `6^100` keys.
-/

namespace TestLowerBound

open Finset OMA.S_mo_160050_c2

/-- Lists of length `n` with entries below `101`. -/
def H : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => ((H n) ×ˢ range 101).image fun p => p.1 ++ [p.2]

lemma card_H (n : ℕ) : (H n).card ≤ 101 ^ n := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    simp only [H]
    refine card_image_le.trans ?_
    rw [card_product, card_range, pow_succ]
    exact Nat.mul_le_mul_right _ ih

lemma score_le (key s : Sheet) : score key s < 101 := by
  unfold score
  have := card_filter_le (univ : Finset (Fin 100)) (fun i => s i = key i)
  simp only [card_univ, Fintype.card_fin] at this
  omega

lemma run_mem (g : List ℕ → Sheet) (key : Sheet) (n : ℕ) : run g key n ∈ H n := by
  induction n with
  | zero => simp [run, H]
  | succ n ih =>
    simp only [run, H, mem_image, mem_product, mem_range]
    exact ⟨(run g key n, score key (g (run g key n))), ⟨ih, score_le _ _⟩, rfl⟩

/-- Keys agreeing with `s` in more than `90` places. -/
def good (s : Sheet) : Finset Sheet := univ.filter fun key => 90 < score key s

lemma card_agree {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] (s : ι → α) (m : ℕ) :
    (univ.filter fun key : ι → α => m ≤ (univ.filter fun i => s i = key i).card).card ≤
      (Fintype.card ι).choose m * Fintype.card α ^ (Fintype.card ι - m) := by
  have hsub : (univ.filter fun key : ι → α => m ≤ (univ.filter fun i => s i = key i).card) ⊆
      (powersetCard m (univ : Finset ι)).biUnion
      (fun S => univ.filter fun key : ι → α => ∀ i ∈ S, key i = s i) := by
    intro key hk
    rw [mem_filter] at hk
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq hk.2
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    refine ⟨S, ⟨subset_univ _, hc⟩, fun i hi => ?_⟩
    have := hS hi
    simp only [mem_filter] at this
    exact this.2.symm
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hS : ∀ S ∈ powersetCard m (univ : Finset ι),
      (univ.filter fun key : ι → α => ∀ i ∈ S, key i = s i).card ≤
        Fintype.card α ^ (Fintype.card ι - m) := by
    intro S hS
    rw [mem_powersetCard] at hS
    have hinj : Set.InjOn (fun key : ι → α => fun i : {i // i ∉ S} => key i)
        (univ.filter fun key : ι → α => ∀ i ∈ S, key i = s i : Finset (ι → α)) := by
      intro a ha b hb hab
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      funext i
      by_cases hi : i ∈ S
      · rw [ha i hi, hb i hi]
      · exact congrFun hab ⟨i, hi⟩
    have := card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj
    refine this.trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe, hS.2]
  refine (sum_le_sum hS).trans (le_of_eq ?_)
  rw [sum_const, card_powersetCard, card_univ, smul_eq_mul]

lemma card_good (s : Sheet) : (good s).card ≤ Nat.choose 100 91 * 6 ^ 9 := by
  have := card_agree s 91
  simp only [Fintype.card_fin] at this
  exact this

lemma numeric (k : ℕ) (hk : k ≤ 29) :
    (∑ n ∈ range k, 101 ^ n) * (Nat.choose 100 91 * 6 ^ 9) < 6 ^ 100 := by
  have h1 : ∑ n ∈ range k, 101 ^ n ≤ ∑ n ∈ range 29, 101 ^ n :=
    sum_le_sum_of_subset (fun x hx => by simp only [mem_range] at hx ⊢; omega)
  have h2 : Nat.choose 100 91 = 1902231808400 := by
    rw [Nat.choose_symm_of_eq_add (by norm_num : 100 = 91 + 9), Nat.choose_eq_descFactorial_div_factorial]
    norm_num [Nat.descFactorial, Nat.factorial]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) ?_
  rw [h2]
  simp only [sum_range_succ, sum_range_zero]
  norm_num

end TestLowerBound

open Finset OMA.S_mo_160050_c2 TestLowerBound in
theorem OMA.solution : type_of% @OMA.S_mo_160050_c2.main := by
  intro k hk g
  by_contra hcon
  push Not at hcon
  have hsub : (univ : Finset Sheet) ⊆ (range k).biUnion fun n => (H n).biUnion fun l => good (g l) := by
    intro key _
    obtain ⟨n, hn, hs⟩ := hcon key
    simp only [mem_biUnion, mem_range]
    exact ⟨n, hn, run g key n, run_mem g key n, by simp [good, hs]⟩
  have hc := card_le_card hsub
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hc
  have hb : ((range k).biUnion fun n => (H n).biUnion fun l => good (g l)).card ≤
      (∑ n ∈ range k, 101 ^ n) * (Nat.choose 100 91 * 6 ^ 9) := by
    refine card_biUnion_le.trans ?_
    rw [sum_mul]
    refine sum_le_sum fun n _ => card_biUnion_le.trans ?_
    refine (sum_le_sum fun l _ => card_good (g l)).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_H n)
  have := numeric k hk
  omega
