import OMAStatements.S_arxiv_1909_06707_c2
import Mathlib

namespace W04

open OMA.S_arxiv_1909_06707_c2

lemma prod_zero_iff (d : ℕ) (y z : ℝ) :
    (∏ k ∈ Finset.range d, (y - ((k : ℝ) + 1) * z)) = 0 ↔
      ∃ k ∈ Finset.range d, y = ((k : ℝ) + 1) * z := by
  rw [Finset.prod_eq_zero_iff]
  simp only [sub_eq_zero]

end W04

open OMA.S_arxiv_1909_06707_c2 W04 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_06707_c2.main := by
  intro n d
  refine ⟨fun t x => ?_, fun x => ?_, fun x => ⟨fun h => ?_, fun h => ?_⟩, fun a b t h => ?_⟩
  · unfold F
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have : ∀ k ∈ Finset.range d, t * x i.succ - ((k : ℝ) + 1) * (t * x 0) =
        t * (x i.succ - ((k : ℝ) + 1) * x 0) := fun k _ => by ring
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, mul_pow, ← pow_mul, mul_comm d 2]
  · unfold F
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · unfold F at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp h
    have hk : ∀ i : Fin n, ∃ k ∈ Finset.range d, x i.succ = ((k : ℝ) + 1) * x 0 := by
      intro i
      exact (prod_zero_iff d _ _).mp (pow_eq_zero_iff (by norm_num) |>.mp (hz i (Finset.mem_univ i)))
    choose k hkr hkx using hk
    refine ⟨x 0, fun i => k i + 1, fun i => ⟨Nat.le_add_left 1 (k i), by
      have := Finset.mem_range.mp (hkr i); show k i + 1 ≤ d; omega⟩, ?_⟩
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [pt]
    · simp only [Pi.smul_apply, smul_eq_mul, pt, Fin.cons_succ]
      rw [hkx i]; push_cast; ring
  · obtain ⟨t, a, ha, rfl⟩ := h
    unfold F
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [pow_eq_zero_iff (by norm_num), prod_zero_iff]
    refine ⟨a i - 1, Finset.mem_range.mpr (by have := ha i; omega), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, pt, Fin.cons_succ, Fin.cons_zero]
    have h1 : ((a i - 1 : ℕ) : ℝ) + 1 = a i := by
      have := (ha i).1
      rw [Nat.cast_sub this]; push_cast; ring
    rw [h1]; ring
  · have h0 := congrFun h 0
    simp [pt] at h0
    subst h0
    funext i
    have := congrFun h i.succ
    simp [pt] at this
    exact_mod_cast this
