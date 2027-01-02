import OMAStatements.S_wp_zarankiewicz_problem_c2
import Mathlib

namespace P4Z
open OMA.S_wp_zarankiewicz_problem_c2

theorem upper (m n t : ℕ) (ht : 1 ≤ t) (E : Finset (Fin m × Fin n)) (hE : ¬ HasKST m n 2 t E) :
    E.card ^ 2 ≤ n * E.card + (t - 1) * n * (m * (m - 1)) := by
  classical
  let x : Fin m → Fin n → ℕ := fun a b => if (a, b) ∈ E then 1 else 0
  have hcard : E.card = ∑ b, ∑ a, x a b := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type' (f := x)]
    simp [x]
  have hco : ∀ a a', a ≠ a' → ∑ b, x a b * x a' b ≤ t - 1 := by
    intro a a' h
    by_contra hc
    push Not at hc
    have h1 : ∑ b, x a b * x a' b = (Finset.univ.filter (fun b => (a, b) ∈ E ∧ (a', b) ∈ E)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : (a, b) ∈ E <;> by_cases h2 : (a', b) ∈ E <;> simp [x, h1, h2]
    rw [h1] at hc
    obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (show t ≤ (Finset.univ.filter (fun b => (a, b) ∈ E ∧ (a', b) ∈ E)).card by omega)
    refine hE ⟨{a, a'}, B, Finset.card_pair h, hBc, ?_⟩
    intro c hc b hb
    have := hB hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact this.1
    · exact this.2
  have hsq : ∑ b, (∑ a, x a b) ^ 2 ≤ E.card + m * (m - 1) * (t - 1) := by
    have e1 : ∑ b, (∑ a, x a b) ^ 2 = ∑ a, ∑ a', ∑ b, x a b * x a' b := by
      simp_rw [sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    have e2 : ∀ a, ∑ a', ∑ b, x a b * x a' b ≤ ∑ b, x a b + (m - 1) * (t - 1) := by
      intro a
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      refine Nat.add_le_add (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) ?_
      · by_cases h1 : (a, b) ∈ E <;> simp [x, h1]
      · refine (Finset.sum_le_card_nsmul _ _ (t - 1) fun a' ha' => hco a a' (Finset.ne_of_mem_erase ha').symm).trans ?_
        simp
    rw [e1]
    refine (Finset.sum_le_sum fun a _ => e2 a).trans ?_
    rw [Finset.sum_add_distrib, hcard, Finset.sum_comm]
    simp [mul_assoc]
  have hcs : (∑ b : Fin n, ∑ a, x a b) ^ 2 ≤ n * ∑ b, (∑ a, x a b) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun b => ∑ a, x a b)
  rw [← hcard] at hcs
  refine hcs.trans ((Nat.mul_le_mul_left n hsq).trans (le_of_eq ?_))
  ring

open Configuration in
theorem plane (P L : Type) [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] (q N : ℕ)
    (hN : N = q ^ 2 + q + 1) (hP : Fintype.card P = N) :
    ∃ E : Finset (Fin N × Fin N), ¬ HasKST N N 2 2 E ∧ E.card = (q + 1) * N := by
  classical
  have hL : Fintype.card L = N := by rw [← ProjectivePlane.card_points_eq_card_lines P L, hP]
  have ho : ProjectivePlane.order P L = q := by
    have := ProjectivePlane.card_points P L
    rw [hP, hN] at this
    nlinarith [lt_trichotomy q (ProjectivePlane.order P L), this]
  let f : Fin N ≃ P := (Fintype.equivFinOfCardEq hP).symm
  let g : Fin N ≃ L := (Fintype.equivFinOfCardEq hL).symm
  refine ⟨Finset.univ.filter (fun x => f x.1 ∈ g x.2), ?_, ?_⟩
  · rintro ⟨A, B, hA, hB, h⟩
    obtain ⟨a, a', haa, rfl⟩ := Finset.card_eq_two.1 hA
    obtain ⟨b, b', hbb, rfl⟩ := Finset.card_eq_two.1 hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq] at h
    rcases Nondegenerate.eq_or_eq h.1.1 h.2.1 h.1.2 h.2.2 with h | h
    · exact haa (f.injective h)
    · exact hbb (g.injective h)
  · rw [Finset.card_filter, Fintype.sum_prod_type]
    have : ∀ a, (∑ b, if f a ∈ g b then 1 else 0) = q + 1 := by
      intro a
      rw [← ho, ← ProjectivePlane.lineCount_eq (L := L) (f a), ← Finset.card_filter, lineCount,
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun b _ => g b) (by simp) (fun b _ c _ h => g.injective h) ?_
      intro l hl
      exact ⟨g.symm l, by simpa using hl, by simp⟩
    simp only [this]
    simp [mul_comm]

open scoped LinearAlgebra.Projectivization in
theorem exact (q : ℕ) (hq : IsPrimePow q) :
    z (q ^ 2 + q + 1) (q ^ 2 + q + 1) 2 2 = (q + 1) * (q ^ 2 + q + 1) := by
  classical
  obtain ⟨p, k, hp, hk, hpk⟩ := hq
  haveI : Fact p.Prime := ⟨hp.nat_prime⟩
  let K := GaloisField p k
  haveI : Fintype K := Fintype.ofFinite K
  have hK : Nat.card K = q := by rw [GaloisField.card p k hk.ne', hpk]
  haveI : Finite (ℙ K (Fin 3 → K)) := inferInstance
  haveI : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite _
  have hc : Fintype.card (ℙ K (Fin 3 → K)) = q ^ 2 + q + 1 := by
    rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp), hK]
    simp [Finset.sum_range_succ]; ring
  obtain ⟨E, hE, hEc⟩ := plane (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) q _ rfl hc
  refine IsGreatest.csSup_eq ⟨⟨E, hE, hEc⟩, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  have h := upper _ _ 2 (by norm_num) F hF
  simp only [Nat.add_sub_cancel, Nat.reduceSub, one_mul] at h
  generalize F.card = e at h
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos (show 0 < q ^ 2 + q + 1 by positivity) (show 0 < q ^ 2 + q + 1 by positivity), sq_nonneg q,
    Nat.mul_le_mul hlt.le hlt.le]

end P4Z

theorem OMA.solution : type_of% @OMA.S_wp_zarankiewicz_problem_c2.main :=
  ⟨P4Z.upper, P4Z.exact⟩
