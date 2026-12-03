import OMAStatements.S_mo_452206
import Mathlib

namespace OMA.W200

open OMA.S_mo_452206

theorem part1 : ∀ (n : ℕ), 0 < n → ∀ (p : Nat.Partition n)
      (f : (Σ m : ℕ, Nat.Partition m) → ℕ),
      ∃ g : (Σ m : ℕ, Nat.Partition m) → ℕ,
        (∀ q, q ≠ ⟨n, p⟩ → g q = f q) ∧ generalCoeff f n < generalCoeff g n := by
  classical
  intro n _ p f
  refine ⟨Function.update f ⟨n, p⟩ (f ⟨n, p⟩ + 1), fun q hq => Function.update_of_ne hq _ _, ?_⟩
  unfold generalCoeff
  apply Finset.sum_lt_sum
  · intro q _
    apply Nat.mul_le_mul_right
    by_cases h : (⟨n, q⟩ : Σ m : ℕ, Nat.Partition m) = ⟨n, p⟩
    · rw [h, Function.update_self]; omega
    · rw [Function.update_of_ne h]
  · refine ⟨p, Finset.mem_univ _, ?_⟩
    rw [Function.update_self]
    have hpos : 0 < (p.parts.map Nat.factorial).prod := by
      apply Multiset.prod_pos
      intro x hx
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx
      exact Nat.factorial_pos y
    nlinarith

variable {R : Type} [CommSemiring R]

theorem b0 (a : ℕ → ℕ → R) (M : ℕ) : bounded a 0 M = 1 := by
  unfold bounded
  have : (Finset.univ : Finset (Fin 0 → Fin (M + 1))).filter (fun u => Antitone u) = Finset.univ :=
    Finset.filter_true_of_mem (fun u _ i j _ => i.elim0)
  rw [this, Finset.univ_unique, Finset.sum_singleton]
  simp

theorem bL (a : ℕ → ℕ → R) (L : ℕ) : bounded a L 0 = 1 := by
  unfold bounded
  haveI : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  have : (Finset.univ : Finset (Fin L → Fin (0 + 1))).filter (fun u => Antitone u) = Finset.univ :=
    Finset.filter_true_of_mem (fun u _ i j _ => le_of_eq (Subsingleton.elim _ _))
  rw [this, Finset.univ_unique, Finset.sum_singleton]
  simp [partWeight]

theorem rec (a : ℕ → ℕ → R) (L M : ℕ) : bounded a (L + 1) (M + 1) =
        bounded a (L + 1) M +
          Polynomial.monomial (M + 1) (partWeight a 0 (M + 1)) *
            bounded (fun i v => a (i + 1) v) L (M + 1) := by
  unfold bounded
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun u => u 0 = Fin.last (M + 1)), add_comm]
  congr 1
  · rw [Finset.filter_filter]
    refine Finset.sum_nbij' (fun u k => ⟨min (u k).val M, by omega⟩) (fun v k => Fin.castSucc (v k))
      ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro i j hij
      have := hu.1 hij
      simp only [Fin.le_def] at this ⊢
      omega
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨fun i j hij => Fin.castSucc_le_castSucc_iff.2 (hv hij), ?_⟩
      exact Fin.castSucc_ne_last _
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      funext k
      apply Fin.ext
      have h1 := hu.1 (Fin.zero_le k)
      have h2 : (u 0).val ≠ M + 1 := fun h => hu.2 (Fin.ext h)
      have h3 := (u 0).isLt
      simp only [Fin.le_def] at h1
      simp only [Fin.val_castSucc]
      omega
    · intro v _
      funext k
      apply Fin.ext
      have := (v k).isLt
      simp only [Fin.val_castSucc]
      omega
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hk : ∀ k, min (u k).val M = (u k).val := by
        intro k
        have h1 := hu.1 (Fin.zero_le k)
        have h2 : (u 0).val ≠ M + 1 := fun h => hu.2 (Fin.ext h)
        have h3 := (u 0).isLt
        simp only [Fin.le_def] at h1
        omega
      simp only [hk]
  · rw [Finset.filter_filter, Finset.mul_sum]
    refine Finset.sum_nbij' (fun u => Fin.tail u) (fun v => Fin.cons (Fin.last (M + 1)) v)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      intro i j hij
      exact hu.1 (Fin.succ_le_succ_iff.2 hij)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨?_, by simp⟩
      intro i j hij
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact Fin.le_last _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact absurd hij (by simp)
        | succ j =>
          simp only [Fin.cons_succ]
          exact hv (Fin.succ_le_succ_iff.1 hij)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [← hu.2]
      exact Fin.cons_self_tail u
    · intro v _
      exact Fin.tail_cons _ _
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [Polynomial.monomial_mul_monomial, Fin.sum_univ_succ, Fin.prod_univ_succ, hu.2]
      simp [Fin.tail, partWeight]

end OMA.W200

theorem OMA.solution : type_of% @OMA.S_mo_452206.main :=
  ⟨OMA.W200.part1, fun _ _ a => ⟨OMA.W200.b0 a, OMA.W200.bL a, OMA.W200.rec a⟩⟩
