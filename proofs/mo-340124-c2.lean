import OMAStatements.S_mo_340124_c2
import Mathlib

namespace P1Ham
open OMA.S_mo_340124_c2

theorem top_iff {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    IsDirHam ⊤ σ ↔ σ.cycleType = {n} := by
  constructor
  · rintro ⟨h1, h2⟩
    have hne : ∀ v, σ v ≠ v := fun v h => h2 v h.symm
    have hc : σ.IsCycle := ⟨⟨0, by omega⟩, hne _, fun y _ => h1 _ y⟩
    have hs : σ.support = Finset.univ := by
      ext v; simp [hne v]
    rw [hc.cycleType, hs, Finset.card_univ, Fintype.card_fin]
  · intro h
    have hc : σ.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, h]; rfl
    have hs : σ.support = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := hc.cycleType
      rw [h] at this
      rw [Fintype.card_fin]
      exact (Multiset.singleton_inj.mp this).symm
    have hne : ∀ v, σ v ≠ v := fun v => by
      rw [← Equiv.Perm.mem_support, hs]; exact Finset.mem_univ v
    exact ⟨fun x y => hc.sameCycle (hne x) (hne y), fun v h => hne v h.symm⟩

theorem top_count {n : ℕ} (hn : 3 ≤ n) : numHam (⊤ : SimpleGraph (Fin n)) = (n - 1).factorial := by
  classical
  have h := Equiv.Perm.card_of_cycleType_singleton (α := Fin n) (n := n) (by omega) (by simp)
  rw [Fintype.card_fin, Nat.choose_self, mul_one] at h
  rw [← h, numHam, Nat.card_congr (Equiv.subtypeEquivRight (top_iff hn)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem count_le {n : ℕ} (G : SimpleGraph (Fin n)) : numHam G ≤ numHam (⊤ : SimpleGraph (Fin n)) := by
  refine Nat.card_le_card_of_injective
    (fun σ : {σ // IsDirHam G σ} => (⟨σ.1, σ.2.1, fun v => (σ.2.2 v).ne⟩ : {σ // IsDirHam ⊤ σ})) ?_
  intro a b h
  exact Subtype.ext (congrArg (fun x => x.1) h)

theorem prod_bound {n : ℕ} (G : SimpleGraph (Fin n)) : numHam G ≤ ∏ v, (G.neighborSet v).ncard := by
  have h := Nat.card_le_card_of_injective
    (fun (σ : {σ // IsDirHam G σ}) (v : Fin n) => (⟨σ.1 v, σ.2.2 v⟩ : G.neighborSet v)) (by
      intro a b h
      apply Subtype.ext
      ext v
      exact congrArg (fun f => ((f v : Fin n) : ℕ)) h)
  rw [Nat.card_pi] at h
  exact h

theorem exp_bound {n : ℕ} (G : SimpleGraph (Fin n)) (hE : G.edgeSet.ncard + 6 ≤ 3 * n) :
    numHam G < 6 ^ n := by
  classical
  have hdeg : ∀ v, (G.neighborSet v).ncard = G.degree v := fun v => by
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]; rfl
  have hsum : ∑ v, (G.degree v : ℝ) ≤ 6 * n - 12 := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    have h3 : ∑ v, G.degree v + 12 ≤ 6 * n := by omega
    have : ((∑ v, G.degree v + 12 : ℕ) : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this
    linarith
  have hprod : (∏ v, (G.degree v : ℝ)) ≤ ∏ v : Fin n, (6 * Real.exp ((G.degree v : ℝ) / 6 - 1)) := by
    refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun v _ => ?_
    have := Real.add_one_le_exp ((G.degree v : ℝ) / 6 - 1)
    linarith
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_div] at hprod
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hprod
  have hexp : Real.exp ((∑ v, (G.degree v : ℝ)) / 6 - n) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h6 : (0 : ℝ) < 6 ^ n := by positivity
  have hlt : (∏ v, (G.degree v : ℝ)) < 6 ^ n := hprod.trans_lt (by nlinarith)
  have hlt' : ∏ v, G.degree v < 6 ^ n := by exact_mod_cast hlt
  refine (prod_bound G).trans_lt ?_
  rwa [Finset.prod_congr rfl fun v _ => hdeg v]

end P1Ham

open P1Ham OMA.S_mo_340124_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_340124_c2.main := by
  intro n hn
  refine ⟨top_count hn, fun G => ?_⟩
  have h1 : numHam G ≤ (n - 1).factorial := (count_le G).trans (top_count hn).le
  refine ⟨h1, fun lam hl => ?_, prod_bound G, exp_bound G⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2 : (n.factorial : ℝ) = n * (n - 1).factorial := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
  have h3 : (0 : ℝ) < (n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h4 : 1 < lam * n := (div_lt_iff₀ hn0).mp hl
  have h5 : (numHam G : ℝ) ≤ (n - 1).factorial := by exact_mod_cast h1
  rw [h2]
  nlinarith
